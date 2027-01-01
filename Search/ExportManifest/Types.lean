import Lean

/-!
# ExportManifest Shared Types & Constants

Shared target lists, pure helper functions, and JSON-serializable audit and
bound-verification record types used across `Search.ExportManifest.*`.
-/

namespace Search.ExportManifest

open Lean

def libraryTargets : Array String :=
  #["NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search"]

def coreLibraryTargets : Array String :=
  #["NumberTheory", "Quasiperfect", "Search"]

def gatedTargets : Array String :=
  #["NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search"]

def coreTargets : Array String :=
  #["NumberTheory", "Quasiperfect", "QuasiperfectCerts", "Search"]

def standaloneSearchExecutables : Array Name :=
  #[`Search.ExportManifest, `Search.CertEmitterMain, `Search.ZSqrt2HunterMain]

def isolatedSearchModules : Array Name :=
  standaloneSearchExecutables.push `Search.ExportManifest.Tests

def standardAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

def isQuasiperfectName : Name := `UALBF.IsQuasiperfect

def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

def moduleRootTarget (modName : Name) : Option String :=
  let root := modName.getRoot.toString
  if libraryTargets.contains root then some root else none

def targetLayerRank : String → Option Nat
  | "NumberTheory" => some 0
  | "Quasiperfect" => some 1
  | "QuasiperfectCerts" => some 2
  | "Search" => some 3
  | _ => none

def moduleToFile (modName : Name) : String :=
  "/".intercalate (modName.components.map Name.toString) ++ ".lean"

def declKindOf? : ConstantInfo → Option String
  | .thmInfo _ => some "theorem"
  | .defnInfo _ => some "definition"
  | .opaqueInfo _ => some "opaque"
  | .axiomInfo _ => some "axiom"
  | .inductInfo _ => some "inductive"
  | .ctorInfo _ => some "constructor"
  | .recInfo _ => some "recursor"
  | .quotInfo _ => some "quotient"

/-- Group deterministically sorted audited module names by their `moduleRootTarget`,
    initializing every target in `libraryTargets` with an empty array. -/
def groupTargetModules (sortedAuditedMods : Array Name) : Std.HashMap String (Array String) := Id.run do
  let mut grouped : Std.HashMap String (Array String) := {}
  for t in libraryTargets do
    grouped := grouped.insert t #[]
  for modName in sortedAuditedMods do
    if let some t := moduleRootTarget modName then
      let prev := grouped.getD t #[]
      grouped := grouped.insert t (prev.push modName.toString)
  return grouped

def natArrayJson (xs : Array Nat) : Json :=
  Json.arr (xs.map toJson)

def jsMaxSafeInt : Nat := 9007199254740991

def log10Floor (n : Nat) : Nat :=
  if n == 0 then 0 else (toString n).length - 1

def floatToJson (x : Float) : Json :=
  if x == 0.0 then
    Json.num 0
  else
    let neg := x < 0.0
    let ax := if neg then -x else x
    if ax ≥ 1.0 && ax == Float.floor ax then
      let n : Int := ax.toUInt64.toNat
      Json.num (JsonNumber.fromInt (if neg then -n else n))
    else
      Id.run do
        let mut scaled := ax
        let mut exp : Nat := 0
        for _ in [:18] do
          if scaled < 1.0 || Float.abs (scaled - Float.round scaled) > 1e-9 then
            scaled := scaled * 10.0
            exp := exp + 1
        let m : Int := (Float.round scaled).toUInt64.toNat
        Json.num { mantissa := if neg then -m else m, exponent := exp }

structure LayerViolation where
  module : String
  sourceTarget : String
  importedModule : String
  importedTarget : String

structure TheoremRecord where
  name : String
  module : String
  target : String
  file : String
  status : String
  checksum : String
  hypothesisDependency : Option String
  axioms : Array String
  pureKernel : Bool
  usesSorry : Bool
  usesOfReduceBool : Bool
  customAxioms : Array String
  deriving Inhabited

def TheoremRecord.toJson (r : TheoremRecord) : Json :=
  let base : List (String × Json) := [
    ("name", Json.str r.name),
    ("module", Json.str r.module),
    ("target", Json.str r.target),
    ("file", Json.str r.file),
    ("status", Json.str r.status),
    ("checksum", Json.str r.checksum),
    ("pure_kernel", Json.bool r.pureKernel),
    ("axioms", Json.arr (r.axioms.map Json.str)),
    ("uses_sorry", Json.bool r.usesSorry),
    ("uses_of_reduce_bool", Json.bool r.usesOfReduceBool),
    ("custom_axioms", Json.arr (r.customAxioms.map Json.str))
  ]
  match r.hypothesisDependency with
  | some dep => Json.mkObj (base ++ [("hypothesis_dependency", Json.str dep)])
  | none => Json.mkObj base

def TheoremRecord.fromJson? (j : Json) : Except String TheoremRecord := do
  let name ← j.getObjValAs? String "name"
  let mod ← j.getObjValAs? String "module"
  let target ← j.getObjValAs? String "target"
  let file ← j.getObjValAs? String "file"
  let status ← j.getObjValAs? String "status"
  let checksum ← j.getObjValAs? String "checksum"
  let pureKernel ← j.getObjValAs? Bool "pure_kernel"
  let axioms ← j.getObjValAs? (Array String) "axioms"
  let usesSorry ← j.getObjValAs? Bool "uses_sorry"
  let usesOfReduceBool ← j.getObjValAs? Bool "uses_of_reduce_bool"
  let customAxioms ← j.getObjValAs? (Array String) "custom_axioms"
  let hypDep ←
    match j.getObjVal? "hypothesis_dependency" with
    | .ok .null => pure none
    | .ok v => some <$> FromJson.fromJson? v
    | .error _ => pure none
  return {
    name := name
    module := mod
    target := target
    file := file
    status := status
    checksum := checksum
    hypothesisDependency := hypDep
    axioms := axioms
    pureKernel := pureKernel
    usesSorry := usesSorry
    usesOfReduceBool := usesOfReduceBool
    customAxioms := customAxioms
  }

structure OpaqueRecord where
  name : String
  module : String
  target : String
  file : String
  axioms : Array String
  pureKernel : Bool
  deriving Inhabited

def OpaqueRecord.toJson (r : OpaqueRecord) : Json :=
  Json.mkObj [
    ("name", Json.str r.name),
    ("module", Json.str r.module),
    ("target", Json.str r.target),
    ("file", Json.str r.file),
    ("pure_kernel", Json.bool r.pureKernel),
    ("axioms", Json.arr (r.axioms.map Json.str))
  ]

def OpaqueRecord.fromJson? (j : Json) : Except String OpaqueRecord := do
  let name ← j.getObjValAs? String "name"
  let mod ← j.getObjValAs? String "module"
  let target ← j.getObjValAs? String "target"
  let file ← j.getObjValAs? String "file"
  let pureKernel ← j.getObjValAs? Bool "pure_kernel"
  let axioms ← j.getObjValAs? (Array String) "axioms"
  return {
    name := name
    module := mod
    target := target
    file := file
    axioms := axioms
    pureKernel := pureKernel
  }

/-- Digest-bound core audit handoff artifact emitted by `export-manifest --core-only --core-audit-out`
    and verified fail-closed by `export-manifest --from-core-audit`. -/
structure CoreAuditArtifact where
  schemaVersion : String := "1.0"
  auditedModules : Array String
  targetAuditedCounts : Array (String × Nat)
  totalAuditedDecls : Nat
  fileChecksums : Array (String × String)
  records : Array TheoremRecord
  opaqueRecords : Array OpaqueRecord
  deriving Inhabited

structure TcbViolation where
  name : String
  module : String
  target : String
  file : String
  declKind : String
  category : String
  details : String
  deriving Inhabited

def TcbViolation.toJson (v : TcbViolation) : Json :=
  Json.mkObj [
    ("name", Json.str v.name),
    ("module", Json.str v.module),
    ("target", Json.str v.target),
    ("file", Json.str v.file),
    ("decl_kind", Json.str v.declKind),
    ("category", Json.str v.category),
    ("details", Json.str v.details)
  ]

structure AxiomViolation where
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

structure ClassificationConflict where
  name : String
  module : String
  file : String
  reason : String
  deriving Inhabited

structure ModuleAuditResult where
  records : Array TheoremRecord
  opaqueRecords : Array OpaqueRecord
  axiomViolations : Array AxiomViolation
  tcbViolations : Array TcbViolation
  classificationConflicts : Array ClassificationConflict
  auditedCount : Nat

structure LiteralViolation where
  name : String
  module : String
  target : String
  file : String
  declKind : String
  literal : Nat
  deriving Inhabited

structure VerifiedNatBound where
  theoremName : Name
  moduleName : Name
  pureKernel : Bool
  value : Nat
  includeLog10 : Bool := false
  deriving Inhabited

def VerifiedNatBound.toJson (b : VerifiedNatBound) : Json :=
  let base : List (String × Json) := [
    ("theorem", Json.str b.theoremName.toString),
    ("module", Json.str b.moduleName.toString),
    ("pure_kernel", Json.bool b.pureKernel)
  ]
  let valField : List (String × Json) :=
    if b.value > jsMaxSafeInt then
      [("value_exact", Json.str (toString b.value))]
    else
      [("value", Json.num b.value)]
  let logField : List (String × Json) :=
    if b.includeLog10 then
      [("log10_floor", Json.num (log10Floor b.value))]
    else
      []
  Json.mkObj (base ++ valField ++ logField)

structure VerifiedSigmaPrimeBound where
  primary : VerifiedNatBound
  equivalentTheorem : Name
  deriving Inhabited

def VerifiedSigmaPrimeBound.toJson (b : VerifiedSigmaPrimeBound) : Json :=
  Json.mkObj [
    ("theorem", Json.str b.primary.theoremName.toString),
    ("equivalent_theorem", Json.str b.equivalentTheorem.toString),
    ("module", Json.str b.primary.moduleName.toString),
    ("pure_kernel", Json.bool b.primary.pureKernel),
    ("value", Json.num b.primary.value)
  ]

structure VerifiedBranchedNatBound where
  unconditional : VerifiedNatBound
  branches : List (String × VerifiedNatBound)
  deriving Inhabited

def VerifiedBranchedNatBound.toJson (b : VerifiedBranchedNatBound) : Json :=
  let base : List (String × Json) := [
    ("theorem", Json.str b.unconditional.theoremName.toString),
    ("module", Json.str b.unconditional.moduleName.toString),
    ("pure_kernel", Json.bool b.unconditional.pureKernel)
  ]
  let valField : List (String × Json) :=
    if b.unconditional.value > jsMaxSafeInt then
      [("value_exact", Json.str (toString b.unconditional.value))]
    else
      [("value", Json.num b.unconditional.value)]
  let branchesObj := Json.mkObj (b.branches.map fun (k, v) => (k, v.toJson))
  Json.mkObj (base ++ valField ++ [("branches", branchesObj)])

structure VerifiedTheoremRef where
  theoremName : Name
  moduleName : Name
  pureKernel : Bool
  deriving Inhabited

def VerifiedTheoremRef.toJson (r : VerifiedTheoremRef) : Json :=
  Json.mkObj [
    ("theorem", Json.str r.theoremName.toString),
    ("module", Json.str r.moduleName.toString),
    ("pure_kernel", Json.bool r.pureKernel)
  ]

structure VerifiedCertMilestone where
  theoremName : Name
  moduleName : Name
  file : String
  boundValue : Nat
  log10 : Nat
  deriving Inhabited

structure VerifiedStructuralBounds where
  -- PR #958 mod-9 head-product ceilings
  mod9HeadProductBase : VerifiedTheoremRef
  mod9HeadProductCert : VerifiedTheoremRef
  mod9HeadProductNotDiv7 : VerifiedTheoremRef
  mod9HeadProductDiv19 : VerifiedTheoremRef
  -- PR #982 BHV and Ljunggren structural bounds
  bhvSigmaLpfSixMulAddSeven : VerifiedTheoremRef
  ljunggrenOddValCattaneoGeSix : VerifiedTheoremRef
  ljunggrenComponentSigmaNotSquare : VerifiedTheoremRef
  bhvTwoNPlusOneOmegaGeThreeOfTauGeFour : VerifiedTheoremRef
  deriving Inhabited

def VerifiedStructuralBounds.toJson (s : VerifiedStructuralBounds) : Json :=
  Json.mkObj [
    ("mod_9_head_product_ceilings", Json.mkObj [
      ("base_ge7_251", s.mod9HeadProductBase.toJson),
      ("cert_ge7_251", s.mod9HeadProductCert.toJson),
      ("not_div_7_ge7_251", s.mod9HeadProductNotDiv7.toJson),
      ("div_19_ge7_251", s.mod9HeadProductDiv19.toJson)
    ]),
    ("bhv_ljunggren_bounds", Json.mkObj [
      ("sigma_lpf_six_mul_add_seven", s.bhvSigmaLpfSixMulAddSeven.toJson),
      ("odd_val_cattaneo_components_ge_six", s.ljunggrenOddValCattaneoGeSix.toJson),
      ("component_sigma_not_square", s.ljunggrenComponentSigmaNotSquare.toJson),
      ("two_mul_add_one_omega_ge_three_of_tau_ge_four", s.bhvTwoNPlusOneOmegaGeThreeOfTauGeFour.toJson)
    ])
  ]

structure VerifiedBoundsBundle where
  -- Cross-verified omega bounds
  omegaPrasadSunitha : VerifiedNatBound
  omegaDiv5Coprime3 : VerifiedNatBound
  omegaHagis1982 : VerifiedNatBound
  omegaNotDiv15 : VerifiedNatBound
  -- Higher coprime-partition omega bounds
  omegaCoprime21 : VerifiedNatBound
  omegaCoprime105 : VerifiedNatBound
  omegaCoprime1155 : VerifiedNatBound
  omegaCoprime15015 : VerifiedNatBound
  -- Analytical lower bounds
  lbUnconditional : VerifiedNatBound
  lbDiv3 : VerifiedNatBound
  lbDiv5Coprime3 : VerifiedNatBound
  lbDiv3Div5Div17 : VerifiedNatBound
  lbCoprime3 : VerifiedNatBound
  lbCoprime15 : VerifiedNatBound
  lbCoprime21 : VerifiedNatBound
  lbCoprime105 : VerifiedNatBound
  lbCoprime1155 : VerifiedNatBound
  lbCoprime15015 : VerifiedNatBound
  lbCoprime15Mod9 : VerifiedNatBound
  lbCoprime15Mod27 : VerifiedNatBound
  lbDiv5Coprime3Mod9 : VerifiedNatBound
  -- Prime factor bounds
  lpfN : VerifiedNatBound
  secondLpfN : VerifiedNatBound
  lpfProduct : VerifiedNatBound
  thirdLpfN : VerifiedNatBound
  lpfTripleProduct : VerifiedNatBound
  fourthLpfN : VerifiedNatBound
  lpfQuadProduct : VerifiedNatBound
  omega7SecondPrimeUpper : VerifiedNatBound
  omega7ThirdPrimeUpper : VerifiedNatBound
  lpfSigma : VerifiedSigmaPrimeBound
  -- Multiplicity bounds
  bigOmegaN : VerifiedBranchedNatBound
  bigOmegaTwoNPlusOne : VerifiedBranchedNatBound
  -- Divisor count bounds
  tauN : VerifiedBranchedNatBound
  -- Effective omega upper bounds
  upperByOmega : VerifiedTheoremRef
  upperOfOmegaLe : VerifiedTheoremRef
  finiteOfOmegaLe : VerifiedTheoremRef
  omegaUpperK7Digits : Nat
  omegaUpperK8Digits : Nat
  -- Structured PR #958 / #982 bounds
  structuralBounds : VerifiedStructuralBounds
  -- Optional Bound10Cert certificate bound
  optionalBound10Cert : Option (VerifiedNatBound × Nat)
  -- MetaM-verified certificate milestones discovered in QuasiperfectCerts
  discoveredCertMilestones : Array VerifiedCertMilestone
  deriving Inhabited

end Search.ExportManifest
