import Lean
import Lean.Util.CollectAxioms
import NumberTheory.Constants

/-!
# MetaM Manifest Exporter (`lake exe export-manifest`)

Inspects the compiled `Lean.Environment` across all library targets
(`NumberTheory`, `Quasiperfect`, `QuasiperfectCerts`, `Search`), collects
axioms for every `thmInfo`, `defnInfo`, `opaqueInfo`, and `axiomInfo`
declaration via `Lean.CollectAxioms`, checks `Lean.Environment` metadata for
TCB escapes (`@[extern]`, `@[implemented_by]`, `@[csimp]`, `unsafe`,
`partial`), enforces the strict pure-kernel and TCB gate across all four
libraries, and emits a single JSON manifest.
-/

namespace Search.ExportManifest

open Lean

private def libraryTargets : Array String :=
  #["NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search"]

private def gatedTargets : Array String :=
  #["NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search"]

private def standardAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

private def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def isSorryAxiom (ax : Name) : Bool :=
  ax == ``sorryAx

private def isOfReduceBoolAxiom (ax : Name) : Bool :=
  ax == ``Lean.ofReduceBool ||
  ax == ``Lean.trustCompiler ||
  containsSubstr ax.toString "native_decide"

private def isStandardAxiom (ax : Name) : Bool :=
  standardAxioms.contains ax

private def isInternalDecl (n : Name) : Bool :=
  n.isInternal ||
  n.isInternalDetail ||
  let s := n.toString
  containsSubstr s "._proof_" ||
  containsSubstr s "._match_" ||
  containsSubstr s "._cstage" ||
  containsSubstr s "._sunfold" ||
  containsSubstr s "._eq_" ||
  s.endsWith ".eq_def" ||
  containsSubstr s ".eq_"

private def moduleRootTarget (modName : Name) : Option String :=
  let root := modName.getRoot.toString
  if libraryTargets.contains root then some root else none

private def moduleToFile (modName : Name) : String :=
  "/".intercalate (modName.components.map Name.toString) ++ ".lean"

private structure TheoremRecord where
  name : String
  module : String
  target : String
  file : String
  status : String
  axioms : Array String
  pureKernel : Bool
  usesSorry : Bool
  usesOfReduceBool : Bool
  customAxioms : Array String
  deriving Inhabited

private def TheoremRecord.toJson (r : TheoremRecord) : Json :=
  Json.mkObj [
    ("name", Json.str r.name),
    ("module", Json.str r.module),
    ("target", Json.str r.target),
    ("file", Json.str r.file),
    ("status", Json.str r.status),
    ("pure_kernel", Json.bool r.pureKernel),
    ("axioms", Json.arr (r.axioms.map Json.str)),
    ("uses_sorry", Json.bool r.usesSorry),
    ("uses_of_reduce_bool", Json.bool r.usesOfReduceBool),
    ("custom_axioms", Json.arr (r.customAxioms.map Json.str))
  ]

private structure TcbViolation where
  name : String
  module : String
  target : String
  file : String
  declKind : String
  category : String
  details : String
  deriving Inhabited

private def TcbViolation.toJson (v : TcbViolation) : Json :=
  Json.mkObj [
    ("name", Json.str v.name),
    ("module", Json.str v.module),
    ("target", Json.str v.target),
    ("file", Json.str v.file),
    ("decl_kind", Json.str v.declKind),
    ("category", Json.str v.category),
    ("details", Json.str v.details)
  ]

private structure AxiomViolation where
  name : String
  module : String
  target : String
  file : String
  declKind : String
  axioms : Array String
  usesSorry : Bool
  usesOfReduceBool : Bool
  customAxioms : Array String
  deriving Inhabited

private def mergeAxiomArrays (a b : Array Name) : Array Name :=
  b.foldl (init := a) fun acc x => if acc.contains x then acc else acc.push x

private def collectAxiomsMemo (env : Environment)
    (fuel : Nat) (cache : Std.HashMap Name (Array Name)) (c : Name) :
    Array Name × Std.HashMap Name (Array Name) :=
  match fuel with
  | 0 => (#[`Search.ExportManifest.FuelExhausted], cache)
  | fuel' + 1 =>
    match cache.get? c with
    | some axs => (axs, cache)
    | none =>
      -- Insert empty sentinel first to prevent cycles
      let cache := cache.insert c #[]
      match env.find? c with
      | none => (#[], cache)
      | some (.axiomInfo _) =>
        let res := #[c]
        (res, cache.insert c res)
      | some (.defnInfo v) =>
        let used := v.type.getUsedConstants ++ v.value.getUsedConstants
        let (res, cache) := used.foldl (init := (#[], cache)) fun (acc, m) dep =>
          let (dAxs, m') := collectAxiomsMemo env fuel' m dep
          (mergeAxiomArrays acc dAxs, m')
        (res, cache.insert c res)
      | some (.thmInfo v) =>
        let used := v.type.getUsedConstants ++ v.value.getUsedConstants
        let (res, cache) := used.foldl (init := (#[], cache)) fun (acc, m) dep =>
          let (dAxs, m') := collectAxiomsMemo env fuel' m dep
          (mergeAxiomArrays acc dAxs, m')
        (res, cache.insert c res)
      | some (.opaqueInfo v) =>
        let used := v.type.getUsedConstants ++ v.value.getUsedConstants
        let (res, cache) := used.foldl (init := (#[], cache)) fun (acc, m) dep =>
          let (dAxs, m') := collectAxiomsMemo env fuel' m dep
          (mergeAxiomArrays acc dAxs, m')
        (res, cache.insert c res)
      | some (.ctorInfo v) =>
        let (res, cache) := v.type.getUsedConstants.foldl (init := (#[], cache)) fun (acc, m) dep =>
          let (dAxs, m') := collectAxiomsMemo env fuel' m dep
          (mergeAxiomArrays acc dAxs, m')
        (res, cache.insert c res)
      | some (.recInfo v) =>
        let (res, cache) := v.type.getUsedConstants.foldl (init := (#[], cache)) fun (acc, m) dep =>
          let (dAxs, m') := collectAxiomsMemo env fuel' m dep
          (mergeAxiomArrays acc dAxs, m')
        (res, cache.insert c res)
      | some (.inductInfo v) =>
        let (res, cache) := v.type.getUsedConstants.foldl (init := (#[], cache)) fun (acc, m) dep =>
          let (dAxs, m') := collectAxiomsMemo env fuel' m dep
          (mergeAxiomArrays acc dAxs, m')
        (res, cache.insert c res)
      | some (.quotInfo _) => (#[], cache)

private def declKindOf? : ConstantInfo → Option String
  | .thmInfo _ => some "theorem"
  | .defnInfo _ => some "definition"
  | .opaqueInfo _ => some "opaque"
  | .axiomInfo _ => some "axiom"
  | _ => none

private def classifyDeclAxioms (env : Environment) (maxFuel : Nat)
    (cache : Std.HashMap Name (Array Name)) (declName : Name) :
    IO (Array Name × Bool × Bool × Array Name × Std.HashMap Name (Array Name)) := do
  let (rawAxioms, cache') := collectAxiomsMemo env maxFuel cache declName
  -- Cross-verify with Lean.collectAxioms whenever a non-standard axiom is detected
  let hasNonStd := rawAxioms.any fun ax => !isStandardAxiom ax
  let verifiedAxioms ← if hasNonStd then do
    let (exactAxs, _) ← (Lean.collectAxioms declName : CoreM (Array Name)).toIO
      { fileName := "<export-manifest>", fileMap := default }
      { env := env }
    pure exactAxs
  else
    pure rawAxioms
  let axNames := verifiedAxioms.qsort (fun a b => a.toString < b.toString)
  let usesSorry := axNames.any isSorryAxiom
  let usesReduceBool := axNames.any isOfReduceBoolAxiom
  let custom := axNames.filter fun ax =>
    !isStandardAxiom ax && !isSorryAxiom ax && !isOfReduceBoolAxiom ax
  return (axNames, usesSorry, usesReduceBool, custom, cache')

private def isDerivedReprOrBEqHelper (env : Environment) (declName : Name) : Bool :=
  match declName with
  | .str (.str ns instName) field =>
    let isRepr :=
      field == "repr" && instName.startsWith "instRepr" &&
      match env.find? (.str ns (instName.drop 8).toString) with
      | some (.inductInfo _) => true
      | _ => false
    let isBEq :=
      field == "beq" && instName.startsWith "instBEq" &&
      match env.find? (.str ns (instName.drop 7).toString) with
      | some (.inductInfo _) => true
      | _ => false
    isRepr || isBEq
  | _ => false

private def checkTcbEscapes (env : Environment) (csimpState : Compiler.CSimp.State)
    (declName modName : Name) (target declKind : String) (ci : ConstantInfo) :
    Array TcbViolation :=
  let modStr := modName.toString
  let file := moduleToFile modName
  let mk (cat det : String) : TcbViolation := {
    name := declName.toString
    module := modStr
    target := target
    file := file
    declKind := declKind
    category := cat
    details := det
  }
  let acc : Array TcbViolation := #[]
  let acc :=
    if isExtern env declName then
      acc.push (mk "extern" "declaration carries @[extern] FFI binding")
    else acc
  let acc :=
    match Compiler.getImplementedBy? env declName with
    | some impl => acc.push (mk "implemented_by" s!"declaration carries @[implemented_by {impl}]")
    | none => acc
  let acc :=
    if csimpState.map.contains declName || csimpState.thmNames.contains declName then
      acc.push (mk "csimp" "declaration carries @[csimp] compiler rewrite")
    else acc
  let acc :=
    if ci.isUnsafe then
      acc.push (mk "unsafe" "declaration is marked unsafe")
    else acc
  let acc :=
    let isPartialDecl : Bool :=
      !isDerivedReprOrBEqHelper env declName &&
      match ci with
      | .opaqueInfo _ => env.contains (declName ++ `_unsafe_rec)
      | .defnInfo v => v.safety == .partial && !declName.toString.endsWith "._unsafe_rec"
      | _ => false
    if isPartialDecl then
      acc.push (mk "partial" "declaration uses partial recursion")
    else acc
  acc

private def auditSingleModule (env : Environment) (modName : Name) (target : String)
    (constNames : Array Name) (csimpState : Compiler.CSimp.State) (maxFuel : Nat)
    (collectTheorems : Bool) (cache : Std.HashMap Name (Array Name)) :
    IO (Array TheoremRecord × Array AxiomViolation × Array TcbViolation × Nat × Std.HashMap Name (Array Name)) := do
  let mut records : Array TheoremRecord := #[]
  let mut axiomViolations : Array AxiomViolation := #[]
  let mut tcbViolations : Array TcbViolation := #[]
  let mut auditedCount : Nat := 0
  let mut axiomCache := cache
  let modStr := modName.toString
  let file := moduleToFile modName
  let isConjectural :=
    modStr == "NumberTheory.ABCConjecture" || modStr == "Quasiperfect.ABCBridge"
  for declName in constNames do
    if let some ci := env.find? declName then
      if let some declKind := declKindOf? ci then
        auditedCount := auditedCount + 1
        let escapes := checkTcbEscapes env csimpState declName modName target declKind ci
        if !escapes.isEmpty then
          tcbViolations := tcbViolations ++ escapes
        let (axNames, usesSorry, usesReduceBool, custom, nextCache) ←
          classifyDeclAxioms env maxFuel axiomCache declName
        axiomCache := nextCache
        let pureKernel := !usesSorry && !usesReduceBool && custom.isEmpty
        if !pureKernel && gatedTargets.contains target then
          axiomViolations := axiomViolations.push {
            name := declName.toString
            module := modStr
            target := target
            file := file
            declKind := declKind
            axioms := axNames.map Name.toString
            usesSorry := usesSorry
            usesOfReduceBool := usesReduceBool
            customAxioms := custom.map Name.toString
          }
        if collectTheorems && !isInternalDecl declName then
          if let .thmInfo _ := ci then
            records := records.push {
              name := declName.toString
              module := modStr
              target := target
              file := file
              status := if isConjectural then "conjectural" else "proven"
              axioms := axNames.map Name.toString
              pureKernel := pureKernel
              usesSorry := usesSorry
              usesOfReduceBool := usesReduceBool
              customAxioms := custom.map Name.toString
            }
  return (records, axiomViolations, tcbViolations, auditedCount, axiomCache)

private def natArrayJson (xs : Array Nat) : Json :=
  Json.arr (xs.map toJson)

private def boundsJson : Json :=
  let M := UALBF.Manifest.PRIME_SPLIT_THRESHOLD
  let _ := M
  Json.mkObj [
    ("omega_bounds", Json.mkObj [
      ("prasad_sunitha", Json.mkObj [
        ("proof_bound", Json.num UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND),
        ("engine_justified_gap", Json.num 0),
        ("justification", Json.str "Proved in Lean 4 by pure-kernel rfl reduction (UALBF.QPN.HagisCohen.qpn_coprime_15_omega_ge_16 / UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound) using Cert.liftExp: every quasiperfect number coprime to 15 has at least 16 distinct prime factors."),
        ("is_axiomatic", Json.bool false),
        ("citation", Json.mkObj [
          ("author", Json.str "Prasad, V. Siva Rama and Sunitha, C."),
          ("year", Json.str "2017"),
          ("title", Json.str "On quasiperfect numbers"),
          ("identifier", Json.str "Notes on Number Theory and Discrete Mathematics 23(3)")
        ])
      ]),
      ("div_5_coprime_3", Json.mkObj [
        ("proof_bound", Json.num UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND),
        ("engine_justified_gap", Json.num 0),
        ("justification", Json.str "Proved in Lean 4 by pure-kernel rfl reduction (UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9): every quasiperfect number coprime to 3 has at least 9 distinct prime factors."),
        ("is_axiomatic", Json.bool false),
        ("citation", Json.mkObj [
          ("author", Json.str "Hagis & Cohen"),
          ("year", Json.str "1982"),
          ("title", Json.str "Some results concerning quasiperfect numbers"),
          ("identifier", Json.str "10.1017/S1446788700018401")
        ])
      ]),
      ("hagis1982", Json.mkObj [
        ("proof_bound", Json.num UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND),
        ("engine_justified_gap", Json.num 0),
        ("justification", Json.str "Unconditional Hagis & Cohen (1982) 7-factor lower bound proved in Lean 4 for all quasiperfect numbers (UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound)."),
        ("is_axiomatic", Json.bool false),
        ("citation", Json.mkObj [
          ("author", Json.str "Hagis & Cohen"),
          ("year", Json.str "1982"),
          ("title", Json.str "Some results concerning quasiperfect numbers"),
          ("identifier", Json.str "10.1017/S1446788700018401")
        ])
      ])
    ]),
    ("search_bounds", Json.mkObj [
      ("modular_obstructions", Json.mkObj [("is_axiomatic", Json.bool false)]),
      ("target_max_log10", Json.mkObj [("value", Json.num UALBF.Manifest.TARGET_MAX_LOG10), ("is_axiomatic", Json.bool false)]),
      ("sieve_limit", Json.mkObj [("value", Json.num UALBF.Manifest.SIEVE_LIMIT), ("is_axiomatic", Json.bool false)]),
      ("max_exponent", Json.mkObj [("value", Json.num UALBF.Manifest.MAX_EXPONENT), ("is_axiomatic", Json.bool false)]),
      ("prefix_stop_threshold", Json.mkObj [("value", Json.num UALBF.Manifest.PREFIX_STOP_THRESHOLD), ("is_axiomatic", Json.bool false)]),
      ("target_min_log10", Json.mkObj [("value", Json.num UALBF.Manifest.TARGET_MIN_LOG10), ("is_axiomatic", Json.bool false)]),
      ("prime_split_threshold", Json.mkObj [("value", Json.num UALBF.Manifest.PRIME_SPLIT_THRESHOLD), ("is_axiomatic", Json.bool false)]),
      ("trial_division_limit", Json.mkObj [("value", Json.num UALBF.Manifest.TRIAL_DIVISION_LIMIT), ("is_axiomatic", Json.bool false)]),
      ("pollard_rho", Json.mkObj [
        ("iteration_limit", Json.num UALBF.Manifest.POLLARD_RHO_ITERATION_LIMIT),
        ("batch_size", Json.num UALBF.Manifest.POLLARD_RHO_BATCH_SIZE),
        ("is_axiomatic", Json.bool false)
      ]),
      ("raycast", Json.mkObj [("chunk_size", Json.num UALBF.Manifest.RAYCAST_CHUNK_SIZE), ("is_axiomatic", Json.bool false)])
    ]),
    ("euler_ceiling", Json.mkObj [
      ("num", Json.num UALBF.Manifest.EULER_CEILING_NUM),
      ("den", Json.num UALBF.Manifest.EULER_CEILING_DEN),
      ("div_5_coprime_3", Json.mkObj [("num", Json.num UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM), ("den", Json.num UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN)]),
      ("div_3", Json.mkObj [("num", Json.num UALBF.Manifest.EULER_CEILING_DIV_3_NUM), ("den", Json.num UALBF.Manifest.EULER_CEILING_DIV_3_DEN)]),
      ("div_33", Json.mkObj [("num", Json.num UALBF.Manifest.EULER_CEILING_DIV_33_NUM), ("den", Json.num UALBF.Manifest.EULER_CEILING_DIV_33_DEN)]),
      ("coprime_105", Json.mkObj [("num", Json.num UALBF.Manifest.EULER_CEILING_COPRIME_105_NUM), ("den", Json.num UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN)]),
      ("coprime_3_div_19", Json.mkObj [("num", Json.num UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM), ("den", Json.num UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN)]),
      ("is_axiomatic", Json.bool false)
    ]),
    ("overflow_threshold", Json.mkObj [
      ("num", Json.num UALBF.Manifest.OVERFLOW_THRESHOLD_NUM),
      ("den", Json.num UALBF.Manifest.OVERFLOW_THRESHOLD_DEN),
      ("is_axiomatic", Json.bool false)
    ]),
    ("miller_rabin_20_base_sufficiency", Json.mkObj [("is_axiomatic", Json.bool false)]),
    ("prime_factor_list", natArrayJson UALBF.Manifest.PRIME_FACTOR_LIST),
    ("static_suffix_bounds", natArrayJson UALBF.Manifest.STATIC_SUFFIX_BOUNDS),
    ("static_suffix_bounds_offset", Json.arr (UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.map natArrayJson)),
    ("conjectural_bounds", Json.mkObj [
      ("active", Json.bool UALBF.Manifest.CONJECTURAL_ACTIVE),
      ("conjecture_name", Json.str UALBF.Manifest.CONJECTURE_NAME),
      ("target_max_log10_ceiling", Json.num UALBF.Manifest.CONJECTURAL_MAX_LOG10_CEILING)
    ]),
    ("crt_obstruction", Json.mkObj [
      ("moduli", natArrayJson UALBF.Manifest.CRT_MODULI),
      ("modulus_product", Json.num UALBF.Manifest.CRT_MODULUS_PRODUCT),
      ("is_axiomatic", Json.bool false)
    ]),
    ("touchard_mod_24", Json.mkObj [
      ("modulus", Json.num UALBF.Manifest.TOUCHARD_MOD_24_MODULUS),
      ("residues", natArrayJson UALBF.Manifest.TOUCHARD_MOD_24_RESIDUES),
      ("is_axiomatic", Json.bool false),
      ("justification", Json.str "A quasiperfect number N is an odd square, so N is congruent to 1 or 9 modulo 24 and sigma(N) = 2N + 1 is congruent to 3 or 19 modulo 24 (Touchard-style congruence argument)."),
      ("citation", Json.mkObj [
        ("author", Json.str "Touchard, Jacques"),
        ("year", Json.str "1953"),
        ("title", Json.str "On prime numbers and perfect numbers"),
        ("identifier", Json.str "Scripta Mathematica")
      ])
    ]),
    ("lattice_target_penalty_base", Json.num 1000000000),
    ("lattice_precision_tolerance", Json.num (JsonNumber.fromNat 1 |> fun _ => ⟨1, 9⟩)),
    ("verified_bounds", Json.mkObj [
      ("highest_verified_log10", Json.null),
      ("milestones", Json.arr #[
        Json.mkObj [
          ("id", Json.str "hagis_cohen_1982_10e35"),
          ("label", Json.str "Milestone 1: Reproduce Hagis & Cohen (1982)"),
          ("target_log10", Json.num 35),
          ("reference", Json.str "Hagis & Cohen (1982), N > 10^35"),
          ("status", Json.str "pending"),
          ("artifact_url", Json.null),
          ("bundle_sha256", Json.null),
          ("root_sha256", Json.null),
          ("shard_count", Json.null)
        ],
        Json.mkObj [
          ("id", Json.str "alekseyev_2026_10e45"),
          ("label", Json.str "Milestone 2: Reproduce Alekseyev (2026)"),
          ("target_log10", Json.num 45),
          ("reference", Json.str "Alekseyev (2026), N > 10^45"),
          ("status", Json.str "pending"),
          ("artifact_url", Json.null),
          ("bundle_sha256", Json.null),
          ("root_sha256", Json.null),
          ("shard_count", Json.null)
        ]
      ])
    ])
  ]

private def coreTargets : Array String :=
  #["NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search"]

private def standaloneSearchExecutables : Array Name :=
  #[`Search.ExportManifest, `Search.CertEmitterMain, `Search.ZSqrt2HunterMain]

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

private def discoverCertModules : IO (Array Name) := do
  let mods ← discoverLeanModulesAux ("QuasiperfectCerts" : System.FilePath) `QuasiperfectCerts 64
  return mods.qsort (fun a b => a.toString < b.toString)

private def moduleOleanExists (modName : Name) : IO Bool := do
  try
    let p ← findOLean modName
    p.pathExists
  catch _ =>
    return false

private def parseOutputPath (args : List String) : Except String (Option System.FilePath) :=
  match args with
  | [] => .ok none
  | ["--output", p] => .ok (some p)
  | ["-o", p] => .ok (some p)
  | _ => .error "Usage: export-manifest [--output <path>]"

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

  let mut missingOleans : Array Name := #[]
  for modName in requiredModules do
    if !(← moduleOleanExists modName) then
      missingOleans := missingOleans.push modName

  if !missingOleans.isEmpty then
    IO.eprintln s!"ERROR: Missing {missingOleans.size} compiled .olean module(s); run `lake build NumberTheory Quasiperfect QuasiperfectCerts Search`:"
    for m in missingOleans do
      IO.eprintln s!"  - {m}"
    return 1

  let imports : Array Import := requiredModules.map fun m => { module := m }
  let env ← importModules imports {}
  let csimpState := Compiler.CSimp.ext.getState env
  let maxFuel := env.constants.map₁.size + 65536

  let modNames := env.header.moduleNames
  let mut targetModules : Std.HashMap String (Array String) := {}
  let mut targetAuditedCounts : Std.HashMap String Nat := {}
  for t in libraryTargets do
    targetModules := targetModules.insert t #[]
    targetAuditedCounts := targetAuditedCounts.insert t 0
  for modName in modNames do
    if let some t := moduleRootTarget modName then
      let prev := targetModules.getD t #[]
      targetModules := targetModules.insert t (prev.push modName.toString)

  let mut records : Array TheoremRecord := #[]
  let mut axiomViolations : Array AxiomViolation := #[]
  let mut tcbViolations : Array TcbViolation := #[]
  let mut totalAuditedDecls : Nat := 0
  let mut axiomCache : Std.HashMap Name (Array Name) := {}
  let modData := env.header.moduleData
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if let some target := moduleRootTarget modName then
      if h : idx < modData.size then
        let (modRecs, modAxViols, modTcbViols, modAudited, nextCache) ←
          auditSingleModule env modName target modData[idx].constNames csimpState maxFuel true axiomCache
        records := records ++ modRecs
        axiomViolations := axiomViolations ++ modAxViols
        tcbViolations := tcbViolations ++ modTcbViols
        totalAuditedDecls := totalAuditedDecls + modAudited
        targetAuditedCounts := targetAuditedCounts.insert target
          (targetAuditedCounts.getD target 0 + modAudited)
        axiomCache := nextCache

  -- Audit standalone Search executable entrypoints in isolated environments to avoid `_root_.main` collisions.
  for execMod in standaloneSearchExecutables do
    if ← moduleOleanExists execMod then
      let execEnv ← importModules #[{ module := execMod }] {}
      let execCsimp := Compiler.CSimp.ext.getState execEnv
      let execFuel := execEnv.constants.map₁.size + 65536
      let execModNames := execEnv.header.moduleNames
      let execModData := execEnv.header.moduleData
      for idx in [:execModNames.size] do
        if execModNames[idx]! == execMod then
          if h : idx < execModData.size then
            let (_, modAxViols, modTcbViols, modAudited, _) ←
              auditSingleModule execEnv execMod "Search" execModData[idx].constNames execCsimp execFuel false {}
            axiomViolations := axiomViolations ++ modAxViols
            tcbViolations := tcbViolations ++ modTcbViols
            totalAuditedDecls := totalAuditedDecls + modAudited
            targetAuditedCounts := targetAuditedCounts.insert "Search"
              (targetAuditedCounts.getD "Search" 0 + modAudited)

  records := records.qsort (fun a b => a.name < b.name)
  tcbViolations := tcbViolations.qsort (fun a b =>
    if a.name != b.name then a.name < b.name else a.category < b.category)

  let pureRecs := records.filter (·.pureKernel)
  let nonPureRecs := records.filter (!·.pureKernel)
  let sorryCount := (axiomViolations.filter (·.usesSorry)).size
  let reduceBoolCount := (axiomViolations.filter (·.usesOfReduceBool)).size
  let customCount := (axiomViolations.filter (!·.customAxioms.isEmpty)).size

  let externCount := (tcbViolations.filter (·.category == "extern")).size
  let implementedByCount := (tcbViolations.filter (·.category == "implemented_by")).size
  let csimpCount := (tcbViolations.filter (·.category == "csimp")).size
  let unsafeCount := (tcbViolations.filter (·.category == "unsafe")).size
  let partialCount := (tcbViolations.filter (·.category == "partial")).size

  if !axiomViolations.isEmpty || !tcbViolations.isEmpty then
    if !axiomViolations.isEmpty then
      IO.eprintln s!"ERROR: Axiom gate failed with {axiomViolations.size} violation(s) across gated libraries:"
      for v in axiomViolations do
        IO.eprintln s!"  - {v.name} [{v.declKind}] ({v.module}): axioms={v.axioms.toList}"
    if !tcbViolations.isEmpty then
      IO.eprintln s!"ERROR: MetaM TCB gate failed with {tcbViolations.size} escape(s) across gated libraries:"
      for v in tcbViolations do
        IO.eprintln s!"  - {v.name} [{v.declKind}] ({v.module}): [{v.category}] {v.details}"
    return 1

  let mut targetEntries : List (String × Json) := []
  for t in libraryTargets do
    let mods := (targetModules.getD t #[]).qsort (· < ·)
    let tRecs := records.filter (·.target == t)
    let tPure := tRecs.filter (·.pureKernel)
    let tTcb := tcbViolations.filter (·.target == t)
    targetEntries := targetEntries ++ [(t, Json.mkObj [
      ("modules", Json.arr (mods.map Json.str)),
      ("module_count", Json.num mods.size),
      ("theorem_count", Json.num tRecs.size),
      ("pure_kernel_count", Json.num tPure.size),
      ("audited_declaration_count", Json.num (targetAuditedCounts.getD t 0)),
      ("tcb_escape_count", Json.num tTcb.size)
    ])]

  let toolchain ← do
    try
      let raw ← IO.FS.readFile "lean-toolchain"
      pure raw.trimAscii.toString
    catch _ =>
      pure "leanprover/lean4:v4.30.0"

  let tcbViolationsJson := Json.arr (tcbViolations.map TcbViolation.toJson)
  let manifest := Json.mkObj [
    ("schema_version", Json.str "2.0"),
    ("toolchain", Json.str toolchain),
    ("targets", Json.mkObj targetEntries),
    ("summary", Json.mkObj [
      ("total_theorems", Json.num records.size),
      ("pure_kernel_count", Json.num pureRecs.size),
      ("non_pure_count", Json.num nonPureRecs.size),
      ("sorry_count", Json.num sorryCount),
      ("of_reduce_bool_count", Json.num reduceBoolCount),
      ("custom_axiom_count", Json.num customCount),
      ("axiom_gate_passed", Json.bool true),
      ("audited_declarations", Json.num totalAuditedDecls),
      ("extern_count", Json.num externCount),
      ("implemented_by_count", Json.num implementedByCount),
      ("csimp_count", Json.num csimpCount),
      ("unsafe_count", Json.num unsafeCount),
      ("partial_count", Json.num partialCount),
      ("tcb_escape_count", Json.num tcbViolations.size),
      ("tcb_violations", tcbViolationsJson),
      ("tcb_gate_passed", Json.bool true)
    ]),
    ("tcb_violations", tcbViolationsJson),
    ("pure_kernel_theorems", Json.arr (pureRecs.map TheoremRecord.toJson)),
    ("non_pure_theorems", Json.arr (nonPureRecs.map TheoremRecord.toJson)),
    ("theorems", Json.arr (records.map TheoremRecord.toJson)),
    ("bounds", boundsJson)
  ]

  let rendered := manifest.pretty
  match outPath with
  | some p =>
    IO.FS.writeFile p (rendered ++ "\n")
    IO.eprintln s!"Wrote manifest ({records.size} theorems, {pureRecs.size} pure-kernel, {totalAuditedDecls} audited declarations, 0 TCB escapes) to {p}"
  | none =>
    IO.println rendered
  return 0

end Search.ExportManifest

def main (args : List String) : IO UInt32 :=
  Search.ExportManifest.run args
