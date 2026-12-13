import Lean
import Lean.Util.CollectAxioms
import Std.Data.HashSet
import Std.Data.HashMap
import Validator.Sha256
import Validator.ManifestTheorems
import Validator.JsonDecode

open Lean

namespace Validator

-- Dynamic Runtime Manifest Verification & Compiled `.olean` Kernel Axiom Auditing

/-- Infrastructure `.lean` files excluded from `proof_files` parity (matching `lean_util.py`). -/
def excludedLeanProofFiles : List String :=
  ["lakefile.lean", "find_axioms.lean", "Validator.lean"]

/-- Top-level infrastructure directories excluded from `proof_files` parity (matching `lean_util.py`). -/
def excludedLeanProofDirs : List String :=
  [".lake", "Validator"]

/-- Resolve the `lean4-proofs` root directory relative to `manifestPath` (matching `verifier_lib/manifest.py`). -/
def resolveProofDir (manifestPath : String) (proofFiles : List ProofFileEntry) : IO (Except String System.FilePath) := do
  let mPath : System.FilePath := manifestPath
  let manifestDir : System.FilePath := mPath.parent.getD (System.FilePath.mk ".")
  let candidateNested := manifestDir / "lean4-proofs"
  if (← candidateNested.pathExists) && (← candidateNested.isDir) then
    return Except.ok candidateNested
  for pf in proofFiles do
    if ← (manifestDir / pf.file).pathExists then
      return Except.ok manifestDir
  let fallbacks : List System.FilePath := [
    System.FilePath.mk "lean4-proofs",
    System.FilePath.mk "../lean4-proofs",
    System.FilePath.mk "../../lean4-proofs",
    System.FilePath.mk "."
  ]
  for fb in fallbacks do
    if (← (fb / "UALBF").pathExists) && (← (fb / "UALBF").isDir) then
      return Except.ok fb
  return Except.error s!"ERROR: Could not locate 'lean4-proofs' directory relative to manifest '{manifestPath}'."

/-- Recursively collect all `.lean` proof files under `proofDir`, skipping `.lake`,
    the root `Validator/` tooling directory, and excluded infrastructure files. -/
partial def collectDiskLeanProofFilesAux (dir : System.FilePath) (relPrefix : String)
    (acc : Array String) : IO (Array String) := do
  let entries ← dir.readDir
  let mut out := acc
  for entry in entries do
    let fname := entry.fileName
    if fname == ".lake" || (relPrefix.isEmpty && excludedLeanProofDirs.contains fname) then
      continue
    let fullPath := entry.path
    let relPath := if relPrefix.isEmpty then fname else s!"{relPrefix}/{fname}"
    if ← fullPath.isDir then
      out ← collectDiskLeanProofFilesAux fullPath relPath out
    else if fname.endsWith ".lean" && !(excludedLeanProofFiles.contains fname) then
      out := out.push relPath
  return out

def collectDiskLeanProofFiles (proofDir : System.FilePath) : IO (Except String (Array String)) := do
  try
    let files ← collectDiskLeanProofFilesAux proofDir "" #[]
    return Except.ok (files.qsort (· < ·))
  catch e =>
    return Except.error s!"ERROR: Failed to walk Lean proof directory '{proofDir}': {e}"

/-- Verify all `proof_files` entries (streaming SHA-256, comment-aware tactic scan, and unmanifested disk file detection). -/
def verifyProofFilesIO (proofDir : System.FilePath) (proofFiles : List ProofFileEntry) :
    IO (Except String (Std.HashMap String String)) := do
  if proofFiles.isEmpty then
    return Except.error "ERROR: Manifest contains an empty 'proof_files' list."
  let ualbfDir := proofDir / "UALBF"
  if !(← ualbfDir.pathExists) || !(← ualbfDir.isDir) then
    return Except.error s!"ERROR: Proof directory '{ualbfDir}' not found."
  let mut registered : Std.HashSet String := {}
  for pf in proofFiles do
    if pf.file.isEmpty then
      return Except.error "ERROR: Manifest 'proof_files' contains an entry with an empty file path."
    if registered.contains pf.file then
      return Except.error s!"ERROR: Duplicate entry '{pf.file}' in manifest 'proof_files'."
    registered := registered.insert pf.file
  match ← collectDiskLeanProofFiles proofDir with
  | Except.error err => return Except.error err
  | Except.ok diskFiles =>
    for df in diskFiles do
      if !registered.contains df then
        return Except.error s!"ERROR: Unmanifested proof source file found on disk: {df}"
  let mut fileHashes : Std.HashMap String String := {}
  for pf in proofFiles do
    let filePath := proofDir / pf.file
    if !(← filePath.pathExists) then
      return Except.error s!"ERROR: Manifested proof file not found on disk: {pf.file}"
    let contentStr ←
      try
        IO.FS.readFile filePath
      catch e =>
        return Except.error s!"ERROR: Failed to read proof file '{pf.file}': {e}"
    match findUnverifiedTactic contentStr with
    | some tok =>
      return Except.error s!"ERROR: Unverified tactic ('{tok}') detected in proof file: {pf.file}"
    | none => pure ()
    match ← streamFileSha256 filePath with
    | Except.error err => return Except.error err
    | Except.ok computed =>
      if !(isProofFileValid pf computed) then
        return Except.error s!"ERROR: Checksum mismatch for proof file '{pf.file}'. Expected: {pf.checksum}, Computed: {computed}"
      fileHashes := fileHashes.insert pf.file computed
  return Except.ok fileHashes

def checkTheoremRuntime (t : TheoremEntry) (proofDirOpt : Option System.FilePath := none)
    (fileHashesOpt : Option (Std.HashMap String String) := none) : IO Bool := do
  let mut foundPath : Option System.FilePath := none
  match proofDirOpt with
  | some pDir =>
    let candidate := pDir / t.file
    if ← candidate.pathExists then
      foundPath := some candidate
  | none =>
    let pathsToTry : List System.FilePath := [
      System.FilePath.mk t.file,
      System.FilePath.mk ("lean4-proofs/" ++ t.file),
      System.FilePath.mk ("../lean4-proofs/" ++ t.file),
      System.FilePath.mk ("../../lean4-proofs/" ++ t.file)
    ]
    for p in pathsToTry do
      if ← p.pathExists then
        foundPath := some p
        break
  let some path := foundPath | do
    IO.eprintln s!"ERROR: Theorem file not found: {t.file}"
    return false

  let computedOpt : Option String ←
    match fileHashesOpt with
    | some cache =>
      match cache[t.file]? with
      | some h => pure (some h)
      | none => pure none
    | none => pure none

  let computed : String ←
    match computedOpt with
    | some h => pure h
    | none =>
      let contentStr ← IO.FS.readFile path
      match findUnverifiedTactic contentStr with
      | some tok =>
        IO.eprintln s!"ERROR: Unverified tactic ('{tok}') detected in theorem file: {t.file}"
        return false
      | none => pure ()
      match ← streamFileSha256 path with
      | Except.error err =>
        IO.eprintln err
        return false
      | Except.ok h => pure h

  if computed != t.checksum then
    IO.eprintln s!"ERROR: Checksum mismatch for theorem '{t.name}' in {t.file}. Expected: {t.checksum}, Computed: {computed}"
    return false

  if t.status == "proven" then
    return true
  else if t.status == "conjectural" then
    let hasHyp := match t.hypothesis_dependency with
      | some dep => !dep.trimAscii.toString.isEmpty
      | none => false
    if !hasHyp then
      IO.eprintln s!"ERROR: Conjectural theorem '{t.name}' in {t.file} is missing required 'hypothesis_dependency'."
      return false
    return true
  else
    IO.eprintln s!"ERROR: Theorem '{t.name}' in {t.file} has disallowed status '{t.status}'."
    return false

/-- Verify all manifested theorems, separating unconditional `proven` entries from `conjectural` entries. -/
def verifyAllTheoremsIO (theorems : List TheoremEntry) (proofDir : System.FilePath)
    (fileHashes : Std.HashMap String String) : IO (Except String (Nat × Nat)) := do
  let mut provenCount : Nat := 0
  let mut conjecturalCount : Nat := 0
  for t in theorems do
    if !(← checkTheoremRuntime t (some proofDir) (some fileHashes)) then
      return Except.error s!"ERROR: Manifest theorem verification failed for '{t.name}' ({t.file})."
    if t.status == "proven" then
      provenCount := provenCount + 1
    else if t.status == "conjectural" then
      conjecturalCount := conjecturalCount + 1
    else
      return Except.error s!"ERROR: Unexpected theorem status '{t.status}' for '{t.name}'."
  return Except.ok (provenCount, conjecturalCount)

def areAllTheoremsValidIO (theorems : List TheoremEntry) : IO Bool := do
  let mut allValid := true
  for t in theorems do
    if not (← checkTheoremRuntime t) then
      allValid := false
  return allValid

-- Compiled Lean 4 `.olean` Kernel Axiom Auditing

/-- Standard Lean 4 axioms permitted for all proven and conjectural theorems. -/
def allowedStandardAxioms : Std.HashSet Lean.Name :=
  Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]

private structure EnvReader (α : Type) where
  run : Lean.Environment → α

private instance : Monad EnvReader where
  pure a := ⟨fun _ => a⟩
  bind ma f := ⟨fun env => (f (ma.run env)).run env⟩

private instance : Lean.MonadEnv EnvReader where
  getEnv := ⟨fun env => env⟩
  modifyEnv _ := ⟨fun _ => ()⟩

/-- Collect all transitive axioms of `declName` from a loaded `Lean.Environment` via `Lean.collectAxioms`. -/
def collectAxiomsInEnv (env : Lean.Environment) (declName : Lean.Name) : Array Lean.Name :=
  (Lean.collectAxioms (m := EnvReader) declName).run env

/-- Fast shared-visited transitive axiom check over a loaded `Lean.Environment`.
    Because Lean's constant environment is acyclic and we abort immediately on the first
    forbidden axiom, any constant remaining in `visited` upon `Except.ok` is guaranteed
    to depend only on `allowedStandardAxioms`. -/
partial def auditConstantAxiomsAux (env : Lean.Environment) (c : Lean.Name)
    (visited : Std.HashSet Lean.Name) : Except Lean.Name (Std.HashSet Lean.Name) := do
  if visited.contains c then
    return visited
  let mut vis := visited.insert c
  let visitNames (names : Array Lean.Name) (v : Std.HashSet Lean.Name) :
      Except Lean.Name (Std.HashSet Lean.Name) := do
    let mut cur := v
    for dep in names do
      cur ← auditConstantAxiomsAux env dep cur
    return cur
  match env.find? c with
  | some (Lean.ConstantInfo.axiomInfo _) =>
    if allowedStandardAxioms.contains c then
      return vis
    else
      throw c
  | some (Lean.ConstantInfo.defnInfo v) =>
    vis ← visitNames v.type.getUsedConstants vis
    visitNames v.value.getUsedConstants vis
  | some (Lean.ConstantInfo.thmInfo v) =>
    vis ← visitNames v.type.getUsedConstants vis
    visitNames v.value.getUsedConstants vis
  | some (Lean.ConstantInfo.opaqueInfo v) =>
    vis ← visitNames v.type.getUsedConstants vis
    visitNames v.value.getUsedConstants vis
  | some (Lean.ConstantInfo.quotInfo _) =>
    return vis
  | some (Lean.ConstantInfo.ctorInfo v) =>
    visitNames v.type.getUsedConstants vis
  | some (Lean.ConstantInfo.recInfo v) =>
    visitNames v.type.getUsedConstants vis
  | some (Lean.ConstantInfo.inductInfo v) =>
    visitNames v.type.getUsedConstants vis
  | none =>
    return vis

/-- Verify that `declName` depends only on `allowedStandardAxioms`, using shared `visited`
    and confirming any detected violation via `Lean.collectAxioms`. -/
def checkDeclAxioms (env : Lean.Environment) (privateEnv : Lean.Environment)
    (declName : Lean.Name) (visited : Std.HashSet Lean.Name) :
    Except Lean.Name (Std.HashSet Lean.Name) :=
  match auditConstantAxiomsAux privateEnv declName visited with
  | Except.ok vis => Except.ok vis
  | Except.error badAx =>
    let collected := collectAxiomsInEnv env declName
    match collected.find? (fun ax => !allowedStandardAxioms.contains ax) with
    | some confirmedAx => Except.error confirmedAx
    | none => Except.error badAx

/-- Check whether the compiled `.olean` artifact for `relFile` exists under `proofDir/.lake/build/lib/lean`. -/
def moduleOleanExists (proofDir : System.FilePath) (relFile : String) : IO Bool := do
  if !relFile.endsWith ".lean" then
    return false
  let stem := (relFile.dropEnd 5).toString
  let oleanPath := proofDir / ".lake" / "build" / "lib" / "lean" / (stem ++ ".olean")
  oleanPath.pathExists

/-- Parse a dot-separated Lean name string (e.g. `"UALBF.Basic.sigma"`) into a `Lean.Name`. -/
def parseLeanName (s : String) : Lean.Name :=
  (s.splitOn ".").foldl (fun acc part => Lean.Name.str acc part) Lean.Name.anonymous

/-- Convert a relative `.lean` file path (e.g. `"UALBF/Certificate/Bound10Cert.lean"`) to its Lean module name. -/
def leanFileToModuleName (relFile : String) : Option Lean.Name :=
  if relFile.endsWith ".lean" then
    let stem := (relFile.dropEnd 5).toString
    if stem.isEmpty then
      none
    else
      some ((stem.splitOn "/").foldl (fun acc part => Lean.Name.str acc part) Lean.Name.anonymous)
  else
    none

/-- Resolve Lean sysroot and `.lake` build search paths for loading compiled `.olean` modules. -/
def initValidatorLeanSearchPath (proofDir : System.FilePath) : IO (Except String Unit) := do
  let sysroot : System.FilePath ← do
    match ← IO.getEnv "LEAN_SYSROOT" with
    | some s =>
      if !s.isEmpty && s != "DUMMY" then
        pure (System.FilePath.mk s)
      else
        Lean.findSysroot
    | none =>
      try
        let out ← IO.Process.output { cmd := "lean", args := #["--print-prefix"] }
        let trimmed := out.stdout.trimAscii.toString
        if out.exitCode == 0 && !trimmed.isEmpty then
          pure (System.FilePath.mk trimmed)
        else
          Lean.findSysroot
      catch _ =>
        Lean.findSysroot

  let mut extraPaths : List System.FilePath := []
  let mainLib := proofDir / ".lake" / "build" / "lib" / "lean"
  if (← mainLib.pathExists) && (← mainLib.isDir) then
    extraPaths := extraPaths ++ [mainLib]
  let pkgsDir := proofDir / ".lake" / "packages"
  if (← pkgsDir.pathExists) && (← pkgsDir.isDir) then
    let entries ← pkgsDir.readDir
    for entry in entries do
      let pkgLib := entry.path / ".lake" / "build" / "lib" / "lean"
      if (← pkgLib.pathExists) && (← pkgLib.isDir) then
        extraPaths := extraPaths ++ [pkgLib]

  try
    Lean.initSearchPath sysroot extraPaths
    return Except.ok ()
  catch e =>
    return Except.error s!"ERROR: Failed to initialize Lean search path: {e}"

/-- Split an array into fixed-size batches to bound peak memory across `Lean.importModules` calls. -/
def chunkArray {α : Type} [Inhabited α] (xs : Array α) (batchSize : Nat) : Array (Array α) := Id.run do
  let sz := if batchSize == 0 then 1 else batchSize
  let mut batches : Array (Array α) := #[]
  let mut i : Nat := 0
  while i < xs.size do
    let stop := Nat.min (i + sz) xs.size
    let mut batch : Array α := Array.emptyWithCapacity (stop - i)
    for j in [i:stop] do
      batch := batch.push xs[j]!
    batches := batches.push batch
    i := stop
  return batches

/-- Returns `true` if `modName` is a large generated certificate shard module that should be loaded in smaller batches. -/
def isShardModuleName (modName : Lean.Name) : Bool :=
  let s := modName.toString
  s.contains "CertShard" || s.contains "HagisCohenCert"

/-- Audit compiled `.olean` environments for all manifested `proof_files` and `theorems`,
    rejecting any axiom outside `{propext, Classical.choice, Quot.sound}` (including `sorryAx`,
    `Lean.ofReduceBool`, and custom `axiom` declarations). -/
def auditCompiledAxiomsIO (proofDir : System.FilePath) (manifest : Manifest) :
    IO (Except String (Nat × Nat)) := do
  match ← initValidatorLeanSearchPath proofDir with
  | Except.error err => return Except.error err
  | Except.ok () => pure ()

  let requireAllOleans : Bool ← do
    match ← IO.getEnv "UALBF_REQUIRE_ALL_OLEANS" with
    | some v => pure (v == "1" || v == "true")
    | none => pure false

  let mut theoremsByModule : Std.HashMap Lean.Name (Array TheoremEntry) := {}
  let mut provenModSet : Std.HashSet Lean.Name := {}
  for t in manifest.theorems do
    match leanFileToModuleName t.file with
    | none =>
      return Except.error s!"ERROR: Manifest theorem '{t.name}' has non-Lean file path '{t.file}'."
    | some modName =>
      let prev := theoremsByModule.getD modName #[]
      theoremsByModule := theoremsByModule.insert modName (prev.push t)
      if t.status == "proven" then
        provenModSet := provenModSet.insert modName

  let mut shardMods : Array Lean.Name := #[]
  let mut coreMods : Array Lean.Name := #[]
  let mut allModSet : Std.HashSet Lean.Name := {}
  let mut unbuiltOptionalMods : Nat := 0
  for pf in manifest.proof_files do
    match leanFileToModuleName pf.file with
    | none =>
      return Except.error s!"ERROR: Manifest proof file '{pf.file}' is not a valid Lean module path."
    | some modName =>
      allModSet := allModSet.insert modName
      -- Skip the root umbrella aggregator `UALBF` when it has no direct theorems, since all
      -- its submodules are individually audited in memory-bounded batches.
      if modName == `UALBF && !(theoremsByModule.contains `UALBF) then
        continue
      let hasOlean ← moduleOleanExists proofDir pf.file
      if !hasOlean then
        let isRequired :=
          requireAllOleans ||
          provenModSet.contains modName ||
          pf.file.startsWith "UALBF/Certificate/"
        if isRequired then
          return Except.error s!"ERROR: Missing compiled .olean artifact for required module '{modName}' ({pf.file}). Run 'lake build' first."
        else
          unbuiltOptionalMods := unbuiltOptionalMods + 1
          continue
      if isShardModuleName modName then
        shardMods := shardMods.push modName
      else
        coreMods := coreMods.push modName

  for (modName, _) in theoremsByModule.toList do
    if !allModSet.contains modName then
      return Except.error s!"ERROR: Manifest theorem references unmanifested module '{modName}'."

  let batches : Array (Array Lean.Name) :=
    chunkArray coreMods 80 ++ chunkArray shardMods 20

  let mut auditedTheorems : Nat := 0
  for batch in batches do
    let imports : Array Lean.Import := batch.map fun m => { module := m }
    let env ←
      try
        Lean.importModules imports {}
      catch e =>
        let modList := String.intercalate ", " (batch.toList.map Lean.Name.toString)
        return Except.error s!"ERROR: Failed to load compiled .olean module(s) [{modList}]: {e}"
    let privateEnv := env.setExporting false
    let mut visited : Std.HashSet Lean.Name := {}
    for modName in batch do
      let some modIdx := env.getModuleIdx? modName |
        return Except.error s!"ERROR: Loaded environment is missing module index for '{modName}'."
      let modData := env.header.moduleData[modIdx.toNat]!
      let mut checkedInMod : Std.HashSet Lean.Name := {}
      for declName in modData.constNames do
        match privateEnv.find? declName with
        | some (Lean.ConstantInfo.axiomInfo _) =>
          if !allowedStandardAxioms.contains declName then
            return Except.error s!"ERROR: Forbidden custom axiom '{declName}' declared in module '{modName}'."
        | some (Lean.ConstantInfo.thmInfo _) =>
          match checkDeclAxioms env privateEnv declName visited with
          | Except.ok vis =>
            visited := vis
            checkedInMod := checkedInMod.insert declName
            auditedTheorems := auditedTheorems + 1
          | Except.error badAx =>
            return Except.error s!"ERROR: Forbidden axiom '{badAx}' detected in theorem '{declName}' (module '{modName}')."
        | _ => pure ()
      let manifestedInMod := theoremsByModule.getD modName #[]
      for t in manifestedInMod do
        let thmName := parseLeanName t.name
        match privateEnv.find? thmName with
        | none =>
          return Except.error s!"ERROR: Manifested theorem '{t.name}' not found in compiled module '{modName}'."
        | some _ =>
          if !checkedInMod.contains thmName then
            match checkDeclAxioms env privateEnv thmName visited with
            | Except.ok vis =>
              visited := vis
              auditedTheorems := auditedTheorems + 1
            | Except.error badAx =>
              return Except.error s!"ERROR: Forbidden axiom '{badAx}' detected in manifested theorem '{t.name}' (module '{modName}')."

  return Except.ok (auditedTheorems, unbuiltOptionalMods)

/-- Full manifest integrity gate: `proof_files` SHA-256 + unmanifested disk walk + comment-aware
    tactic scan + separated `proven`/`conjectural` theorem verification + compiled `.olean` axiom audit. -/
def verifyManifestIntegrityIO (manifest : Manifest) (manifestPath : String) : IO (Except String String) := do
  match ← resolveProofDir manifestPath manifest.proof_files with
  | Except.error err => return Except.error err
  | Except.ok proofDir =>
    match ← verifyProofFilesIO proofDir manifest.proof_files with
    | Except.error err => return Except.error err
    | Except.ok fileHashes =>
      match ← verifyAllTheoremsIO manifest.theorems proofDir fileHashes with
      | Except.error err => return Except.error err
      | Except.ok (provenCount, conjecturalCount) =>
        match ← auditCompiledAxiomsIO proofDir manifest with
        | Except.error err => return Except.error err
        | Except.ok (auditedCount, unbuiltOptional) =>
          let optNote :=
            if unbuiltOptional == 0 then ""
            else s!" ({unbuiltOptional} optional unbuilt shard/conjectural module(s) hash- and tactic-verified)"
          return Except.ok s!"✓ Verified {manifest.proof_files.length} proof files, {provenCount} proven theorems, {conjecturalCount} conjectural theorems, and {auditedCount} compiled Lean 4 theorems (standard axioms only){optNote}."

def findAndLoadManifest (paths : List String) : IO (Except String (String × Manifest)) := do
  match paths with
  | [] => return Except.error "Manifest file not found in any standard locations."
  | p :: ps =>
    if ← System.FilePath.pathExists p then
      let content ← IO.FS.readFile p
      match Json.parse content with
      | Except.error err => return Except.error s!"Failed to parse manifest JSON in {p}: {err}"
      | Except.ok json =>
        match fromJson? json with
        | Except.error err => return Except.error s!"Failed to decode manifest in {p}: {err}"
        | Except.ok manifest => return Except.ok (p, manifest)
    else
      findAndLoadManifest ps

def runManifestVerification (manifestPathOpt : Option String) : IO UInt32 := do
  IO.println "--- Formally Verified Lean 4 Manifest & Axiom Auditor ---"
  let pathsToTry ← match manifestPathOpt with
    | some p => pure [p]
    | none =>
      let envPath ← match ← IO.getEnv "UALBF_PROOF_MANIFEST" with
        | some p => pure p
        | none => pure "proof_manifest.json"
      pure [envPath, "proof_manifest.json", "../proof_manifest.json", "../../proof_manifest.json"]
  match ← findAndLoadManifest pathsToTry with
  | Except.error err =>
    IO.eprintln s!"ERROR: {err}"
    return 1
  | Except.ok (manifestPath, manifest) =>
    match ← verifyManifestIntegrityIO manifest manifestPath with
    | Except.ok msg =>
      IO.println msg
      return 0
    | Except.error err =>
      IO.eprintln err
      return 1

end Validator
