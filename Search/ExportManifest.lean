import Lean
import Search.ExportManifest.Types
import Search.ExportManifest.Sha256
import Search.ExportManifest.AxiomAudit
import Search.ExportManifest.BoundVerifier
import Search.ExportManifest.BoundCatalog
import Search.ExportManifest.LiteralAudit
import Search.ExportManifest.ManifestJson

/-!
# MetaM Manifest Exporter (`lake exe export-manifest`)

Thin CLI orchestrator that:
1. Fails closed if any required library, certificate, or standalone executable
   `.olean` file is missing.
2. Imports each standalone executable in `standaloneSearchExecutables` once
   into an isolated `Environment` (avoiding `_root_.main` collisions) and
   reuses it for axiom, TCB, classification, layering, and literal audits.
3. Verifies all published bounds and certificate milestones directly from
   compiled Lean 4 `Expr` types via `BoundVerifier`.
4. Emits a schema `2.0` `manifest.json`.
-/

namespace Search.ExportManifest

open Lean

private def discoverLeanModulesAux (dir : System.FilePath) (modPrefix : Name) :
    Nat → IO (Array Name)
  | 0 => return #[]
  | fuel + 1 => do
    if !(← dir.isDir) then
      return #[]
    let entries ← dir.readDir
    let mut found : Array Name := #[]
    for entry in entries do
      let path := entry.path
      if ← path.isDir then
        let sub ← discoverLeanModulesAux path (modPrefix.str entry.fileName) fuel
        found := found ++ sub
      else if entry.fileName.endsWith ".lean" then
        if let some stem := path.fileStem then
          found := found.push (modPrefix.str stem)
    return found

private def discoverLeanFilesAux (dir : System.FilePath) (relPrefix : String) :
    Nat → IO (Array String)
  | 0 => return #[]
  | fuel + 1 => do
    if !(← dir.isDir) then
      return #[]
    let entries ← dir.readDir
    let mut found : Array String := #[]
    for entry in entries do
      let path := entry.path
      let rel := if relPrefix.isEmpty then entry.fileName else s!"{relPrefix}/{entry.fileName}"
      if ← path.isDir then
        let sub ← discoverLeanFilesAux path rel fuel
        found := found ++ sub
      else if entry.fileName.endsWith ".lean" then
        found := found.push rel
    return found

private def discoverCertModules : IO (Array Name) := do
  let mods ← discoverLeanModulesAux ("QuasiperfectCerts" : System.FilePath) `QuasiperfectCerts 64
  return mods.qsort (fun a b => a.toString < b.toString)

def moduleOleanExists (modName : Name) : IO Bool := do
  try
    let p ← findOLean modName
    p.pathExists
  catch _ =>
    return false

def findMissingOleans (mods : Array Name) : IO (Array Name) := do
  let mut missing : Array Name := #[]
  for modName in mods do
    if !(← moduleOleanExists modName) then
      missing := missing.push modName
  return missing

private def parseOutputPath (args : List String) : Except String (Option System.FilePath) :=
  match args with
  | [] => .ok none
  | ["--output", p] => .ok (some p)
  | ["-o", p] => .ok (some p)
  | _ => .error "Usage: export-manifest [--output <path>]"

private def checkModuleLayerImports (modName : Name) (target : String)
    (imports : Array Import) : Array LayerViolation := Id.run do
  let mut viols : Array LayerViolation := #[]
  if let some srcRank := targetLayerRank target then
    for imp in imports do
      if let some dstTarget := moduleRootTarget imp.module then
        if let some dstRank := targetLayerRank dstTarget then
          if dstRank > srcRank then
            viols := viols.push {
              module := modName.toString
              sourceTarget := target
              importedModule := imp.module.toString
              importedTarget := dstTarget
            }
  return viols

def run (args : List String) : IO UInt32 := do
  let outPath ← match parseOutputPath args with
    | .ok p => pure p
    | .error msg =>
      IO.eprintln msg
      return 2

  initSearchPath (← findSysroot)

  let certModules ← discoverCertModules
  if certModules.isEmpty then
    IO.eprintln "ERROR: No Lean certificate modules discovered under QuasiperfectCerts/."
    return 1

  let mut requiredModules : Array Name := coreTargets.map Name.mkSimple
  for certMod in certModules do
    if !requiredModules.contains certMod then
      requiredModules := requiredModules.push certMod

  let missingLibOleans ← findMissingOleans requiredModules
  let missingExecOleans ← findMissingOleans standaloneSearchExecutables
  if !missingLibOleans.isEmpty || !missingExecOleans.isEmpty then
    if !missingLibOleans.isEmpty then
      IO.eprintln s!"ERROR: Missing {missingLibOleans.size} compiled library .olean module(s); run `lake build NumberTheory Quasiperfect QuasiperfectCerts Search`:"
      for m in missingLibOleans do
        IO.eprintln s!"  - {m}"
    if !missingExecOleans.isEmpty then
      IO.eprintln s!"ERROR: Missing {missingExecOleans.size} compiled standalone executable .olean module(s); run `lake build export-manifest zsqrt2-hunter cert-emitter`:"
      for m in missingExecOleans do
        IO.eprintln s!"  - {m}"
    return 1

  let imports : Array Import := requiredModules.map fun m => { module := m }
  let env ← importModules imports {}
  let csimpState := Compiler.CSimp.ext.getState env

  let modNames := env.header.moduleNames
  let mut auditedModuleSet : Std.HashSet Name := {}
  let mut targetModules : Std.HashMap String (Array String) := {}
  let mut targetAuditedCounts : Std.HashMap String Nat := {}
  for t in libraryTargets do
    targetModules := targetModules.insert t #[]
    targetAuditedCounts := targetAuditedCounts.insert t 0
  for modName in modNames do
    if let some t := moduleRootTarget modName then
      auditedModuleSet := auditedModuleSet.insert modName
      let prev := targetModules.getD t #[]
      targetModules := targetModules.insert t (prev.push modName.toString)

  let modData := env.header.moduleData
  let mut layerViolations : Array LayerViolation := #[]
  let mut moduleTasks : Array (String × Task (Except IO.Error ModuleAuditResult)) := #[]
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if let some target := moduleRootTarget modName then
      if h : idx < modData.size then
        layerViolations := layerViolations ++ checkModuleLayerImports modName target modData[idx].imports
        let constNames := modData[idx].constNames
        let task ← IO.asTask (prio := .default) do
          let (res, _) ← (auditSingleModule modName target constNames csimpState true).toIO
            { fileName := "<export-manifest>", fileMap := default, maxHeartbeats := 0 } { env := env }
          return res
        moduleTasks := moduleTasks.push (target, task)

  let mut records : Array TheoremRecord := #[]
  let mut opaqueRecords : Array OpaqueRecord := #[]
  let mut axiomViolations : Array AxiomViolation := #[]
  let mut tcbViolations : Array TcbViolation := #[]
  let mut classificationConflicts : Array ClassificationConflict := #[]
  let mut totalAuditedDecls : Nat := 0
  for (target, task) in moduleTasks do
    let res ← IO.ofExcept task.get
    records := records ++ res.records
    opaqueRecords := opaqueRecords ++ res.opaqueRecords
    axiomViolations := axiomViolations ++ res.axiomViolations
    tcbViolations := tcbViolations ++ res.tcbViolations
    classificationConflicts := classificationConflicts ++ res.classificationConflicts
    totalAuditedDecls := totalAuditedDecls + res.auditedCount
    targetAuditedCounts := targetAuditedCounts.insert target
      (targetAuditedCounts.getD target 0 + res.auditedCount)

  -- Import each standalone Search executable ONCE into an isolated environment
  -- (avoiding `_root_.main` collisions) and reuse for axiom, TCB, layer, and literal audits.
  let mut execEnvs : Array (Name × Environment × Array (Name × Array Name)) := #[]
  for execMod in standaloneSearchExecutables do
    let execEnv ← importModules #[{ module := execMod }] {}
    let execCsimp := Compiler.CSimp.ext.getState execEnv
    let execModNames := execEnv.header.moduleNames
    let execModData := execEnv.header.moduleData
    let mut execOwnedMods : Array (Name × Array Name) := #[]
    for idx in [:execModNames.size] do
      let m := execModNames[idx]!
      if moduleRootTarget m == some "Search" && !auditedModuleSet.contains m then
        if h : idx < execModData.size then
          auditedModuleSet := auditedModuleSet.insert m
          layerViolations := layerViolations ++ checkModuleLayerImports m "Search" execModData[idx].imports
          execOwnedMods := execOwnedMods.push (m, execModData[idx].constNames)
    let execAuditAction : CoreM (Array AxiomViolation × Array TcbViolation ×
        Array ClassificationConflict × Nat) := do
      let mut axViols : Array AxiomViolation := #[]
      let mut tcbViols : Array TcbViolation := #[]
      let mut conflicts : Array ClassificationConflict := #[]
      let mut audited : Nat := 0
      for (m, constNames) in execOwnedMods do
        let res ← auditSingleModule m "Search" constNames execCsimp false
        axViols := axViols ++ res.axiomViolations
        tcbViols := tcbViols ++ res.tcbViolations
        conflicts := conflicts ++ res.classificationConflicts
        audited := audited + res.auditedCount
      return (axViols, tcbViols, conflicts, audited)
    let ((modAxViols, modTcbViols, modConflicts, modAudited), _) ←
      execAuditAction.toIO { fileName := "<export-manifest>", fileMap := default, maxHeartbeats := 0 } { env := execEnv }
    axiomViolations := axiomViolations ++ modAxViols
    tcbViolations := tcbViolations ++ modTcbViols
    classificationConflicts := classificationConflicts ++ modConflicts
    totalAuditedDecls := totalAuditedDecls + modAudited
    targetAuditedCounts := targetAuditedCounts.insert "Search"
      (targetAuditedCounts.getD "Search" 0 + modAudited)
    execEnvs := execEnvs.push (execMod, execEnv, execOwnedMods)

  records := records.qsort (fun a b => a.name < b.name)
  opaqueRecords := opaqueRecords.qsort (fun a b => a.name < b.name)
  tcbViolations := tcbViolations.qsort (fun a b =>
    if a.name != b.name then a.name < b.name else a.category < b.category)
  layerViolations := layerViolations.qsort (fun a b =>
    if a.module != b.module then a.module < b.module else a.importedModule < b.importedModule)

  if !axiomViolations.isEmpty || !tcbViolations.isEmpty || !classificationConflicts.isEmpty ||
      !layerViolations.isEmpty then
    if !axiomViolations.isEmpty then
      IO.eprintln s!"ERROR: Axiom gate failed with {axiomViolations.size} violation(s) across gated libraries:"
      for v in axiomViolations do
        IO.eprintln s!"  - {v.name} [{v.declKind}] ({v.module}): axioms={v.axioms.toList}"
    if !tcbViolations.isEmpty then
      IO.eprintln s!"ERROR: MetaM TCB gate failed with {tcbViolations.size} escape(s) across gated libraries:"
      for v in tcbViolations do
        IO.eprintln s!"  - {v.name} [{v.declKind}] ({v.module}): [{v.category}] {v.details}"
    if !classificationConflicts.isEmpty then
      IO.eprintln s!"ERROR: Theorem classification conflict: {classificationConflicts.size} declaration(s) failed MetaM classification guard:"
      for c in classificationConflicts do
        IO.eprintln s!"  - {c.name} ({c.module}, {c.file}): {c.reason}"
    if !layerViolations.isEmpty then
      IO.eprintln s!"ERROR: Four-layer import gate failed with {layerViolations.size} violation(s) (required Search -> QuasiperfectCerts -> Quasiperfect -> NumberTheory):"
      for v in layerViolations do
        IO.eprintln s!"  - {v.module} [{v.sourceTarget}] imports {v.importedModule} [{v.importedTarget}]"
    return 1

  -- Compute FIPS 180-4 SHA-256 digests for all Lean source files across all targets.
  let mut fileChecksums : Std.HashMap String String := {}
  for t in libraryTargets do
    let files ← discoverLeanFilesAux (t : System.FilePath) t 64
    for rel in files do
      if !fileChecksums.contains rel then
        let digest ← sha256File (rel : System.FilePath)
        fileChecksums := fileChecksums.insert rel digest
  for r in records do
    if !fileChecksums.contains r.file then
      let digest ← sha256File (r.file : System.FilePath)
      fileChecksums := fileChecksums.insert r.file digest

  records := records.map fun r => { r with checksum := fileChecksums.getD r.file "" }
  let sortedProofFiles := (fileChecksums.toArray.qsort (fun a b => a.1 < b.1)).map fun (rel, csum) =>
    Json.mkObj [("file", Json.str rel), ("checksum", Json.str csum)]

  let mut auditedRecords : Std.HashMap String TheoremRecord := {}
  for r in records do
    auditedRecords := auditedRecords.insert r.name r

  let verifiedBoundsRes : Except String VerifiedBoundsBundle ←
    try
      let (vb, _) ← ((verifyAllBounds auditedRecords records).run').toIO
        { fileName := "<export-manifest>", fileMap := default, maxHeartbeats := 0 } { env := env }
      pure (Except.ok vb)
    catch e =>
      pure (Except.error (toString e))
  let verifiedBounds ← match verifiedBoundsRes with
    | Except.ok vb => pure vb
    | Except.error msg =>
      IO.eprintln s!"ERROR: {msg}"
      return 1

  let boundsVal := boundsJson modNames fileChecksums verifiedBounds
  let boundsHash := sha256Hex (boundsVal.pretty ++ "\n").toUTF8

  -- Audit elaborated expressions across all non-exempt user declarations for forbidden manifest literals.
  let forbiddenLiterals := collectForbiddenLiterals boundsVal
  let mut literalTasks : Array (Task (Except IO.Error (Array LiteralViolation))) := #[]
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if let some target := moduleRootTarget modName then
      if !isLiteralAuditExemptModule modName then
        if h : idx < modData.size then
          let constNames := modData[idx].constNames
          let task ← IO.asTask (prio := .default) do
            let (viols, _) ← (auditModuleLiterals env modName target constNames forbiddenLiterals).toIO
              { fileName := "<export-manifest>", fileMap := default, maxHeartbeats := 0 } { env := env }
            return viols
          literalTasks := literalTasks.push task

  let mut literalViolations : Array LiteralViolation := #[]
  for task in literalTasks do
    let viols ← IO.ofExcept task.get
    literalViolations := literalViolations ++ viols

  -- Reuse the already-loaded standalone executable environments for literal auditing (single-pass).
  for (_, execEnv, execOwnedMods) in execEnvs do
    for (m, constNames) in execOwnedMods do
      if !isLiteralAuditExemptModule m then
        let (modLitViols, _) ←
          (auditModuleLiterals execEnv m "Search" constNames forbiddenLiterals).toIO
            { fileName := "<export-manifest>", fileMap := default, maxHeartbeats := 0 } { env := execEnv }
        literalViolations := literalViolations ++ modLitViols

  literalViolations := literalViolations.qsort fun a b =>
    if a.module != b.module then a.module < b.module
    else if a.name != b.name then a.name < b.name
    else a.literal < b.literal

  if !literalViolations.isEmpty then
    IO.eprintln s!"ERROR: MetaM literal gate failed with {literalViolations.size} violation(s) across gated libraries:"
    for v in literalViolations do
      IO.eprintln s!"  - {v.name} [{v.declKind}] ({v.module}, {v.file}): forbidden manifest literal {v.literal}"
    return 1

  let toolchain ← do
    try
      let raw ← IO.FS.readFile "lean-toolchain"
      pure raw.trimAscii.toString
    catch _ =>
      pure "leanprover/lean4:v4.30.0"

  let manifest := buildManifestJson toolchain targetModules targetAuditedCounts
    records opaqueRecords axiomViolations tcbViolations layerViolations
    totalAuditedDecls sortedProofFiles boundsHash boundsVal

  let rendered := manifest.pretty
  let pureCount := (records.filter (·.pureKernel)).size
  let provenCount := (records.filter (·.status == "proven")).size
  let conjecturalCount := (records.filter (·.status == "conjectural")).size
  match outPath with
  | some p =>
    IO.FS.writeFile p (rendered ++ "\n")
    IO.eprintln s!"Wrote manifest ({records.size} theorems, {provenCount} proven, {conjecturalCount} conjectural, {pureCount} pure-kernel, {totalAuditedDecls} audited declarations, 0 TCB escapes, 0 forbidden literals, 0 layering violations) to {p}"
  | none =>
    IO.println rendered
  return 0

end Search.ExportManifest

def main (args : List String) : IO UInt32 :=
  Search.ExportManifest.run args
