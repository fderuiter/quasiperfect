import Lean
import Quasiperfect.Constants
import Search.ExportManifest.Types
import Search.ExportManifest.Sha256
import Search.ExportManifest.ModuleRole

/-!
# Manifest JSON Serialization (Schema 2.0)

Constructs the `bounds` payload (including MetaM-verified certificate
milestones derived strictly from compiled Lean `Nat` bounds) and the complete
`manifest.json` schema `2.0` document.
-/

namespace Search.ExportManifest

open Lean

def deriveVerifiedBoundsJson (modNames : Array Name)
    (fileChecksums : Std.HashMap String String) (verified : VerifiedBoundsBundle) : Json := Id.run do
  let analyticalLog10 := log10Floor verified.lbUnconditional.value
  let mut highestLog10 : Nat := analyticalLog10
  let mut highestShardedCertLog10 : Option Nat := none
  if let some (_, certLog10) := verified.optionalBound10Cert then
    highestLog10 := Nat.max highestLog10 certLog10
    highestShardedCertLog10 := some (match highestShardedCertLog10 with
      | some prev => Nat.max prev certLog10
      | none => certLog10)

  let mut milestones : Array Json := #[]

  for m in verified.discoveredCertMilestones do
    let k := m.log10
    highestLog10 := Nat.max highestLog10 k
    highestShardedCertLog10 := some (match highestShardedCertLog10 with
      | some prev => Nat.max prev k
      | none => k)
    let shardPrefix := s!"QuasiperfectCerts.Bound{k}CertShard"
    let shardCount := (modNames.filter fun mod => mod.toString.startsWith shardPrefix).size
    let rootHash := fileChecksums.getD m.file ""
    milestones := milestones.push (Json.mkObj [
      ("id", Json.str s!"pure_kernel_10e{k}"),
      ("label", Json.str s!"Pure-Kernel Sharded Certificate (N <= 10^{k})"),
      ("target_log10", Json.num k),
      ("reference", Json.str m.theoremName.toString),
      ("status", Json.str "verified"),
      ("verification_method", Json.str "sharded_certificate"),
      ("artifact_url", Json.null),
      ("bundle_sha256", Json.null),
      ("root_sha256", if rootHash.isEmpty then Json.null else Json.str rootHash),
      ("shard_count", if shardCount > 0 then Json.num shardCount else Json.null)
    ])

  let analyticalFile := moduleToFile verified.lbUnconditional.moduleName
  let analyticalHash := fileChecksums.getD analyticalFile ""
  milestones := milestones.push (Json.mkObj [
    ("id", Json.str s!"analytical_unconditional_10e{analyticalLog10}"),
    ("label", Json.str s!"Unconditional Analytical Lower Bound (N >= 10^{analyticalLog10})"),
    ("target_log10", Json.num analyticalLog10),
    ("reference", Json.str verified.lbUnconditional.theoremName.toString),
    ("status", Json.str "verified"),
    ("verification_method", Json.str "analytical_proof"),
    ("artifact_url", Json.null),
    ("bundle_sha256", Json.null),
    ("root_sha256", if analyticalHash.isEmpty then Json.null else Json.str analyticalHash),
    ("shard_count", Json.null)
  ])

  let roadmap : Array (String × String × Nat × String) := #[
    ("hagis_cohen_1982_10e35", "Milestone 1: Reproduce Hagis & Cohen (1982)", 35,
      "Hagis & Cohen (1982), N > 10^35"),
    ("alekseyev_2026_10e45", "Milestone 2: Reproduce Alekseyev (2026)", 45,
      "Alekseyev (2026), N > 10^45")
  ]
  for (mid, mlabel, targetLog10, mref) in roadmap do
    let mstatus := if highestLog10 ≥ targetLog10 then "verified" else "pending"
    milestones := milestones.push (Json.mkObj [
      ("id", Json.str mid),
      ("label", Json.str mlabel),
      ("target_log10", Json.num targetLog10),
      ("reference", Json.str mref),
      ("status", Json.str mstatus),
      ("verification_method", Json.str "roadmap_target"),
      ("artifact_url", Json.null),
      ("bundle_sha256", Json.null),
      ("root_sha256", Json.null),
      ("shard_count", Json.null)
    ])

  let highestShardedJson : Json := match highestShardedCertLog10 with
    | some k => Json.num k
    | none => Json.null
  Json.mkObj [
    ("highest_verified_log10", Json.num highestLog10),
    ("highest_sharded_cert_log10", highestShardedJson),
    ("highest_analytical_log10", Json.num analyticalLog10),
    ("milestones", Json.arr milestones)
  ]

def boundsJson (modNames : Array Name)
    (fileChecksums : Std.HashMap String String) (verified : VerifiedBoundsBundle) : Json :=
  Json.mkObj [
    ("omega_bounds", Json.mkObj [
      ("prasad_sunitha", Json.mkObj [
        ("proof_bound", Json.num verified.omegaPrasadSunitha.value),
        ("engine_justified_gap", Json.num 0),
        ("justification", Json.str "Proved in Lean 4 by pure-kernel rfl reduction (UALBF.QPN.HagisCohen.qpn_coprime_15_omega_ge_16 / UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound) using Cert.liftExp: every quasiperfect number coprime to 15 has at least 16 distinct prime factors."),
        ("is_axiomatic", Json.bool false),
        ("theorem", Json.str verified.omegaPrasadSunitha.theoremName.toString),
        ("module", Json.str verified.omegaPrasadSunitha.moduleName.toString),
        ("pure_kernel", Json.bool verified.omegaPrasadSunitha.pureKernel),
        ("citation", Json.mkObj [
          ("author", Json.str "Prasad, V. Siva Rama and Sunitha, C."),
          ("year", Json.str "2017"),
          ("title", Json.str "On quasiperfect numbers"),
          ("identifier", Json.str "Notes on Number Theory and Discrete Mathematics 23(3)")
        ])
      ]),
      ("div_5_coprime_3", Json.mkObj [
        ("proof_bound", Json.num verified.omegaDiv5Coprime3.value),
        ("engine_justified_gap", Json.num 0),
        ("justification", Json.str "Proved in Lean 4 by pure-kernel reduction (UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_10): every quasiperfect number coprime to 3 has at least 10 distinct prime factors."),
        ("is_axiomatic", Json.bool false),
        ("theorem", Json.str verified.omegaDiv5Coprime3.theoremName.toString),
        ("module", Json.str verified.omegaDiv5Coprime3.moduleName.toString),
        ("pure_kernel", Json.bool verified.omegaDiv5Coprime3.pureKernel),
        ("citation", Json.mkObj [
          ("author", Json.str "Hagis & Cohen"),
          ("year", Json.str "1982"),
          ("title", Json.str "Some results concerning quasiperfect numbers"),
          ("identifier", Json.str "10.1017/S1446788700018401")
        ])
      ]),
      ("not_div_15", Json.mkObj [
        ("proof_bound", Json.num verified.omegaNotDiv15.value),
        ("engine_justified_gap", Json.num 0),
        ("justification", Json.str "Proved in Lean 4 by pure-kernel reduction (UALBF.QPN.PrasadSunitha.qpn_not_div_15_omega_ge_8): every quasiperfect number not divisible by 15 has at least 8 distinct prime factors."),
        ("is_axiomatic", Json.bool false),
        ("theorem", Json.str verified.omegaNotDiv15.theoremName.toString),
        ("module", Json.str verified.omegaNotDiv15.moduleName.toString),
        ("pure_kernel", Json.bool verified.omegaNotDiv15.pureKernel),
        ("citation", Json.mkObj [
          ("author", Json.str "UALBF Project"),
          ("year", Json.str "2026"),
          ("title", Json.str "Pure-kernel distinct prime factor bound for 15 not dividing N"),
          ("identifier", Json.str "Quasiperfect/MultiplicityBounds.lean")
        ])
      ]),
      ("hagis1982", Json.mkObj [
        ("proof_bound", Json.num verified.omegaHagis1982.value),
        ("engine_justified_gap", Json.num 0),
        ("justification", Json.str "Unconditional Hagis & Cohen (1982) 7-factor lower bound proved in Lean 4 for all quasiperfect numbers (UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound)."),
        ("is_axiomatic", Json.bool false),
        ("theorem", Json.str verified.omegaHagis1982.theoremName.toString),
        ("module", Json.str verified.omegaHagis1982.moduleName.toString),
        ("pure_kernel", Json.bool verified.omegaHagis1982.pureKernel),
        ("citation", Json.mkObj [
          ("author", Json.str "Hagis & Cohen"),
          ("year", Json.str "1982"),
          ("title", Json.str "Some results concerning quasiperfect numbers"),
          ("identifier", Json.str "10.1017/S1446788700018401")
        ])
      ])
    ]),
    ("coprime_partition_omega_bounds", Json.mkObj [
      ("coprime_21", verified.omegaCoprime21.toJson),
      ("coprime_105", verified.omegaCoprime105.toJson),
      ("coprime_1155", verified.omegaCoprime1155.toJson),
      ("coprime_15015", verified.omegaCoprime15015.toJson)
    ]),
    ("analytical_lower_bounds", Json.mkObj [
      ("unconditional", verified.lbUnconditional.toJson),
      ("div_3", verified.lbDiv3.toJson),
      ("div_5_coprime_3", verified.lbDiv5Coprime3.toJson),
      ("div_3_5_17", verified.lbDiv3Div5Div17.toJson),
      ("coprime_3", verified.lbCoprime3.toJson),
      ("coprime_15", verified.lbCoprime15.toJson),
      ("coprime_21", verified.lbCoprime21.toJson),
      ("coprime_105", verified.lbCoprime105.toJson),
      ("coprime_1155", verified.lbCoprime1155.toJson),
      ("coprime_15015", verified.lbCoprime15015.toJson),
      ("coprime_15_mod_9_one_or_seven", verified.lbCoprime15Mod9.toJson),
      ("coprime_15_mod_27_four_or_twentytwo", verified.lbCoprime15Mod27.toJson),
      ("div_5_coprime_3_mod_9_one_or_seven", verified.lbDiv5Coprime3Mod9.toJson)
    ]),
    ("prime_factor_bounds", Json.mkObj [
      ("largest_prime_factor_n", verified.lpfN.toJson),
      ("second_largest_prime_factor_n", verified.secondLpfN.toJson),
      ("largest_two_prime_factors_product", verified.lpfProduct.toJson),
      ("third_largest_prime_factor_n", verified.thirdLpfN.toJson),
      ("largest_three_prime_factors_product", verified.lpfTripleProduct.toJson),
      ("fourth_largest_prime_factor_n", verified.fourthLpfN.toJson),
      ("largest_four_prime_factors_product", verified.lpfQuadProduct.toJson),
      ("omega_eq_7_second_prime_upper", verified.omega7SecondPrimeUpper.toJson),
      ("omega_eq_7_third_prime_upper", verified.omega7ThirdPrimeUpper.toJson),
      ("largest_prime_factor_sigma", verified.lpfSigma.toJson)
    ]),
    ("multiplicity_bounds", Json.mkObj [
      ("big_omega_n", verified.bigOmegaN.toJson),
      ("big_omega_two_n_plus_one", verified.bigOmegaTwoNPlusOne.toJson)
    ]),
    ("divisor_count_bounds", Json.mkObj [
      ("tau_n", verified.tauN.toJson)
    ]),
    ("omega_upper_bounds", Json.mkObj [
      ("qpn_upper_bound_by_omega", verified.upperByOmega.toJson),
      ("qpn_upper_bound_of_omega_le", verified.upperOfOmegaLe.toJson),
      ("qpn_finite_of_omega_le", verified.finiteOfOmegaLe.toJson),
      ("k7_decimal_digits", Json.num verified.omegaUpperK7Digits),
      ("k8_decimal_digits", Json.num verified.omegaUpperK8Digits)
    ]),
    ("structural_bounds", verified.structuralBounds.toJson),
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
    ("lattice_target_penalty_base", floatToJson UALBF.Manifest.LATTICE_TARGET_PENALTY_BASE),
    ("lattice_precision_tolerance", floatToJson UALBF.Manifest.LATTICE_PRECISION_TOLERANCE),
    ("verified_bounds", deriveVerifiedBoundsJson modNames fileChecksums verified)
  ]

def buildManifestJson (toolchain : String)
    (targetModules : Std.HashMap String (Array String))
    (targetAuditedCounts : Std.HashMap String Nat)
    (records : Array TheoremRecord) (opaqueRecords : Array OpaqueRecord)
    (axiomViolations : Array AxiomViolation) (tcbViolations : Array TcbViolation)
    (layerViolations : Array LayerViolation) (totalAuditedDecls : Nat)
    (sortedProofFiles : Array Json) (boundsHash : String) (boundsVal : Json) : Json :=
  let pureRecs := records.filter (·.pureKernel)
  let nonPureRecs := records.filter (!·.pureKernel)
  let provenCount := (records.filter (·.status == "proven")).size
  let conjecturalCount := (records.filter (·.status == "conjectural")).size
  let sorryCount := (axiomViolations.filter (·.usesSorry)).size
  let reduceBoolCount := (axiomViolations.filter (·.usesOfReduceBool)).size
  let customCount := (axiomViolations.filter (!·.customAxioms.isEmpty)).size
  let externCount := (tcbViolations.filter (·.category == "extern")).size
  let implementedByCount := (tcbViolations.filter (·.category == "implemented_by")).size
  let csimpCount := (tcbViolations.filter (·.category == "csimp")).size
  let unsafeCount := (tcbViolations.filter (·.category == "unsafe")).size
  let partialCount := (tcbViolations.filter (·.category == "partial")).size
  let targetEntries : List (String × Json) := libraryTargets.toList.map fun t =>
    let mods := (targetModules.getD t #[]).qsort (· < ·)
    let tRecs := records.filter (·.target == t)
    let tPure := tRecs.filter (·.pureKernel)
    let tTcb := tcbViolations.filter (·.target == t)
    (t, Json.mkObj [
      ("modules", Json.arr (mods.map Json.str)),
      ("module_count", Json.num mods.size),
      ("theorem_count", Json.num tRecs.size),
      ("pure_kernel_count", Json.num tPure.size),
      ("audited_declaration_count", Json.num (targetAuditedCounts.getD t 0)),
      ("tcb_escape_count", Json.num tTcb.size)
    ])
  let tcbViolationsJson := Json.arr (tcbViolations.map TcbViolation.toJson)
  Json.mkObj [
    ("schema_version", Json.str "2.0"),
    ("toolchain", Json.str toolchain),
    ("targets", Json.mkObj targetEntries),
    ("summary", Json.mkObj [
      ("total_theorems", Json.num records.size),
      ("proven_count", Json.num provenCount),
      ("conjectural_count", Json.num conjecturalCount),
      ("pure_kernel_count", Json.num pureRecs.size),
      ("non_pure_count", Json.num nonPureRecs.size),
      ("opaque_count", Json.num opaqueRecords.size),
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
      ("tcb_gate_passed", Json.bool true),
      ("literal_gate_passed", Json.bool true),
      ("layer_violation_count", Json.num layerViolations.size),
      ("layer_gate_passed", Json.bool true)
    ]),
    ("tcb_violations", tcbViolationsJson),
    ("opaque_declarations", Json.arr (opaqueRecords.map OpaqueRecord.toJson)),
    ("pure_kernel_theorems", Json.arr (pureRecs.map TheoremRecord.toJson)),
    ("non_pure_theorems", Json.arr (nonPureRecs.map TheoremRecord.toJson)),
    ("theorems", Json.arr (records.map TheoremRecord.toJson)),
    ("proof_files", Json.arr sortedProofFiles),
    ("bounds_manifest_hash", Json.str boundsHash),
    ("ghost_pruning_bindings", Json.mkObj []),
    ("bounds", boundsVal)
  ]

def CoreAuditArtifact.toJson (a : CoreAuditArtifact) : Json :=
  let sortedMods := a.auditedModules.qsort (· < ·)
  let sortedCounts := a.targetAuditedCounts.qsort (fun x y => x.1 < y.1)
  let sortedChecksums := a.fileChecksums.qsort (fun x y => x.1 < y.1)
  Json.mkObj [
    ("schema_version", Json.str a.schemaVersion),
    ("audited_modules", Json.arr (sortedMods.map Json.str)),
    ("target_audited_counts", Json.mkObj (sortedCounts.toList.map fun (t, c) => (t, Json.num c))),
    ("total_audited_declarations", Json.num a.totalAuditedDecls),
    ("file_checksums", Json.arr (sortedChecksums.map fun (f, c) =>
      Json.mkObj [("file", Json.str f), ("checksum", Json.str c)])),
    ("records", Json.arr (a.records.map TheoremRecord.toJson)),
    ("opaque_records", Json.arr (a.opaqueRecords.map OpaqueRecord.toJson))
  ]

def CoreAuditArtifact.fromJson? (j : Json) : Except String CoreAuditArtifact := do
  let ver ← j.getObjValAs? String "schema_version"
  if ver != "1.0" then
    .error s!"Unsupported core audit artifact schema_version '{ver}' (expected '1.0')"
  let auditedModules ← j.getObjValAs? (Array String) "audited_modules"
  let countsObj ← j.getObjVal? "target_audited_counts"
  let mut targetCounts : Array (String × Nat) := #[]
  for t in coreLibraryTargets do
    let c ← countsObj.getObjValAs? Nat t
    targetCounts := targetCounts.push (t, c)
  let totalAuditedDecls ← j.getObjValAs? Nat "total_audited_declarations"
  let checksumArr ← j.getObjValAs? (Array Json) "file_checksums"
  let mut fileChecksums : Array (String × String) := #[]
  for entry in checksumArr do
    let f ← entry.getObjValAs? String "file"
    let c ← entry.getObjValAs? String "checksum"
    fileChecksums := fileChecksums.push (f, c)
  let recArr ← j.getObjValAs? (Array Json) "records"
  let mut records : Array TheoremRecord := #[]
  for entry in recArr do
    records := records.push (← TheoremRecord.fromJson? entry)
  let opqArr ← j.getObjValAs? (Array Json) "opaque_records"
  let mut opaqueRecords : Array OpaqueRecord := #[]
  for entry in opqArr do
    opaqueRecords := opaqueRecords.push (← OpaqueRecord.fromJson? entry)
  return {
    schemaVersion := ver
    auditedModules := auditedModules
    targetAuditedCounts := targetCounts
    totalAuditedDecls := totalAuditedDecls
    fileChecksums := fileChecksums
    records := records
    opaqueRecords := opaqueRecords
  }

/-- Fail-closed verification of a `CoreAuditArtifact` against the live core modules on disk.
    Checks exact module-set equality (no missing or extra core modules, no duplicates),
    pure-kernel invariants on all recorded core declarations, and exact FIPS 180-4 SHA-256
    digests against the disk files via `hashFile`. -/
def verifyCoreAuditArtifact (artifact : CoreAuditArtifact) (coreDiskModules : Array Name)
    (hashFile : System.FilePath → IO String := sha256File) :
    IO (Except String (Std.HashSet Name × Std.HashMap String String)) := do
  let mut expectedModSet : Std.HashSet String := {}
  let mut expectedFileSet : Std.HashSet String := {}
  let mut diskModByName : Std.HashMap String Name := {}
  for m in coreDiskModules do
    let s := m.toString
    expectedModSet := expectedModSet.insert s
    expectedFileSet := expectedFileSet.insert (moduleToFile m)
    diskModByName := diskModByName.insert s m

  let mut artifactModSet : Std.HashSet String := {}
  let mut auditedNameSet : Std.HashSet Name := {}
  for mStr in artifact.auditedModules do
    if artifactModSet.contains mStr then
      return .error s!"Core audit artifact contains duplicate module '{mStr}'"
    if !expectedModSet.contains mStr then
      return .error s!"Core audit artifact contains unexpected/extra core module '{mStr}'"
    artifactModSet := artifactModSet.insert mStr
    if let some mName := diskModByName.get? mStr then
      auditedNameSet := auditedNameSet.insert mName

  for m in coreDiskModules do
    if !artifactModSet.contains m.toString then
      return .error s!"Core audit artifact is missing core module '{m}' ({moduleToFile m})"

  let mut checksumMap : Std.HashMap String String := {}
  for (rel, recorded) in artifact.fileChecksums do
    if checksumMap.contains rel then
      return .error s!"Core audit artifact contains duplicate file checksum entry '{rel}'"
    if !expectedFileSet.contains rel then
      return .error s!"Core audit artifact contains unexpected file checksum entry '{rel}'"
    if recorded.length != 64 then
      return .error s!"Core audit artifact has invalid SHA-256 length for '{rel}'"
    let actual ← hashFile (rel : System.FilePath)
    if actual.isEmpty || actual != recorded then
      return .error s!"Core audit SHA-256 mismatch for '{rel}': recorded={recorded}, actual={actual}"
    checksumMap := checksumMap.insert rel recorded

  for m in coreDiskModules do
    let rel := moduleToFile m
    if !checksumMap.contains rel then
      return .error s!"Core audit artifact is missing SHA-256 checksum for '{rel}'"

  for r in artifact.records do
    if !coreLibraryTargets.contains r.target then
      return .error s!"Core audit artifact contains non-core theorem target '{r.target}' ({r.name})"
    if !r.pureKernel || r.usesSorry || r.usesOfReduceBool || !r.customAxioms.isEmpty then
      return .error s!"Core audit artifact contains non-pure-kernel theorem '{r.name}'"

  for r in artifact.opaqueRecords do
    if !coreLibraryTargets.contains r.target then
      return .error s!"Core audit artifact contains non-core opaque target '{r.target}' ({r.name})"
    if !r.pureKernel then
      return .error s!"Core audit artifact contains non-pure-kernel opaque '{r.name}'"

  return .ok (auditedNameSet, checksumMap)

end Search.ExportManifest
