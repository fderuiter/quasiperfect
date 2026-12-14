import Lean
import Lean.Util.CollectAxioms
import NumberTheory.Constants

/-!
# MetaM Manifest Exporter (`lake exe export-manifest`)

Inspects the compiled `Lean.Environment` across all library targets
(`NumberTheory`, `Quasiperfect`, `QuasiperfectCerts`, `Search`), collects
axioms for every theorem via `Lean.CollectAxioms`, separates pure-kernel
proofs (`propext`, `Classical.choice`, `Quot.sound`) from any
`Lean.ofReduceBool` / `sorryAx` / custom axioms, enforces the strict axiom
gate on `NumberTheory` and `Quasiperfect`, and emits a single JSON manifest.
-/

namespace Search.ExportManifest

open Lean

private def libraryTargets : Array String :=
  #["NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search"]

private def gatedTargets : Array String :=
  #["NumberTheory", "Quasiperfect"]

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

private def mergeAxiomArrays (a b : Array Name) : Array Name :=
  b.foldl (init := a) fun acc x => if acc.contains x then acc else acc.push x

private partial def collectAxiomsMemo (env : Environment)
    (cache : Std.HashMap Name (Array Name)) (c : Name) :
    Array Name × Std.HashMap Name (Array Name) :=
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
        let (dAxs, m') := collectAxiomsMemo env m dep
        (mergeAxiomArrays acc dAxs, m')
      (res, cache.insert c res)
    | some (.thmInfo v) =>
      let used := v.type.getUsedConstants ++ v.value.getUsedConstants
      let (res, cache) := used.foldl (init := (#[], cache)) fun (acc, m) dep =>
        let (dAxs, m') := collectAxiomsMemo env m dep
        (mergeAxiomArrays acc dAxs, m')
      (res, cache.insert c res)
    | some (.opaqueInfo v) =>
      let used := v.type.getUsedConstants ++ v.value.getUsedConstants
      let (res, cache) := used.foldl (init := (#[], cache)) fun (acc, m) dep =>
        let (dAxs, m') := collectAxiomsMemo env m dep
        (mergeAxiomArrays acc dAxs, m')
      (res, cache.insert c res)
    | some (.ctorInfo v) =>
      let (res, cache) := v.type.getUsedConstants.foldl (init := (#[], cache)) fun (acc, m) dep =>
        let (dAxs, m') := collectAxiomsMemo env m dep
        (mergeAxiomArrays acc dAxs, m')
      (res, cache.insert c res)
    | some (.recInfo v) =>
      let (res, cache) := v.type.getUsedConstants.foldl (init := (#[], cache)) fun (acc, m) dep =>
        let (dAxs, m') := collectAxiomsMemo env m dep
        (mergeAxiomArrays acc dAxs, m')
      (res, cache.insert c res)
    | some (.inductInfo v) =>
      let (res, cache) := v.type.getUsedConstants.foldl (init := (#[], cache)) fun (acc, m) dep =>
        let (dAxs, m') := collectAxiomsMemo env m dep
        (mergeAxiomArrays acc dAxs, m')
      (res, cache.insert c res)
    | some (.quotInfo _) => (#[], cache)

private def classifyTheorem (env : Environment)
    (cache : Std.HashMap Name (Array Name)) (declName modName : Name)
    (target : String) : IO (TheoremRecord × Std.HashMap Name (Array Name)) := do
  let (rawAxioms, cache') := collectAxiomsMemo env cache declName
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
  let pureKernel := !usesSorry && !usesReduceBool && custom.isEmpty
  let modStr := modName.toString
  let isConjectural :=
    modStr == "NumberTheory.ABCConjecture" || modStr == "Quasiperfect.ABCBridge"
  return ({
    name := declName.toString
    module := modStr
    target := target
    file := moduleToFile modName
    status := if isConjectural then "conjectural" else "proven"
    axioms := axNames.map Name.toString
    pureKernel := pureKernel
    usesSorry := usesSorry
    usesOfReduceBool := usesReduceBool
    customAxioms := custom.map Name.toString
  }, cache')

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
  #["NumberTheory", "Quasiperfect", "Search"]

private def optionalCertModules : Array Name :=
  #[
    `QuasiperfectCerts,
    `QuasiperfectCerts.Bound10Cert,
    `QuasiperfectCerts.SecondLargest53CertAssembly,
    `QuasiperfectCerts.Smoothness97CertAssembly,
    `QuasiperfectCerts.SigmaSmoothness139CertAssembly
  ]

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
  let mut imports : Array Import := coreTargets.map fun t => { module := Name.mkSimple t }
  if ← moduleOleanExists `QuasiperfectCerts then
    imports := imports.push { module := `QuasiperfectCerts }
  else
    for certMod in optionalCertModules do
      if certMod != `QuasiperfectCerts then
        if ← moduleOleanExists certMod then
          imports := imports.push { module := certMod }
  let env ← importModules imports {}

  let modNames := env.header.moduleNames
  let mut targetModules : Std.HashMap String (Array String) := {}
  for t in libraryTargets do
    targetModules := targetModules.insert t #[]
  for modName in modNames do
    if let some t := moduleRootTarget modName then
      let prev := targetModules.getD t #[]
      targetModules := targetModules.insert t (prev.push modName.toString)

  let mut records : Array TheoremRecord := #[]
  let mut axiomCache : Std.HashMap Name (Array Name) := {}
  let modData := env.header.moduleData
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if let some target := moduleRootTarget modName then
      if h : idx < modData.size then
        for declName in modData[idx].constNames do
          if !isInternalDecl declName then
            if let some (ConstantInfo.thmInfo _) := env.find? declName then
              let (rec, nextCache) ← classifyTheorem env axiomCache declName modName target
              records := records.push rec
              axiomCache := nextCache

  records := records.qsort (fun a b => a.name < b.name)

  let pureRecs := records.filter (·.pureKernel)
  let nonPureRecs := records.filter (!·.pureKernel)
  let sorryCount := (records.filter (·.usesSorry)).size
  let reduceBoolCount := (records.filter (·.usesOfReduceBool)).size
  let customCount := (records.filter (!·.customAxioms.isEmpty)).size

  let gateViolations := records.filter fun r =>
    gatedTargets.contains r.target && !r.pureKernel

  if !gateViolations.isEmpty then
    IO.eprintln s!"ERROR: Axiom gate failed with {gateViolations.size} violation(s) in NumberTheory/Quasiperfect:"
    for v in gateViolations do
      IO.eprintln s!"  - {v.name} ({v.module}): axioms={v.axioms.toList}"
    return 1

  let mut targetEntries : List (String × Json) := []
  for t in libraryTargets do
    let mods := (targetModules.getD t #[]).qsort (· < ·)
    let tRecs := records.filter (·.target == t)
    let tPure := tRecs.filter (·.pureKernel)
    targetEntries := targetEntries ++ [(t, Json.mkObj [
      ("modules", Json.arr (mods.map Json.str)),
      ("module_count", Json.num mods.size),
      ("theorem_count", Json.num tRecs.size),
      ("pure_kernel_count", Json.num tPure.size)
    ])]

  let toolchain ← do
    try
      let raw ← IO.FS.readFile "lean-toolchain"
      pure raw.trimAscii.toString
    catch _ =>
      pure "leanprover/lean4:v4.30.0"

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
      ("axiom_gate_passed", Json.bool true)
    ]),
    ("pure_kernel_theorems", Json.arr (pureRecs.map TheoremRecord.toJson)),
    ("non_pure_theorems", Json.arr (nonPureRecs.map TheoremRecord.toJson)),
    ("theorems", Json.arr (records.map TheoremRecord.toJson)),
    ("bounds", boundsJson)
  ]

  let rendered := manifest.pretty
  match outPath with
  | some p =>
    IO.FS.writeFile p (rendered ++ "\n")
    IO.eprintln s!"Wrote manifest ({records.size} theorems, {pureRecs.size} pure-kernel) to {p}"
  | none =>
    IO.println rendered
  return 0

end Search.ExportManifest

def main (args : List String) : IO UInt32 :=
  Search.ExportManifest.run args
