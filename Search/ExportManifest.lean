import Lean
import Lean.Util.CollectAxioms
import NumberTheory.Attributes
import Quasiperfect.Constants

/-!
# MetaM Manifest Exporter (`lake exe export-manifest`)

Inspects the compiled `Lean.Environment` across all library targets
(`NumberTheory`, `Quasiperfect`, `QuasiperfectCerts`, `Search`), unconditionally
collects axioms for every `thmInfo`, `defnInfo`, `opaqueInfo`, and `axiomInfo`
declaration via `Lean.collectAxioms` inside `CoreM`, classifies theorems from
compile-time `@[ualbf_core_theorem]` and `@[ualbf_conjectural_theorem]` tags,
checks `Lean.Environment` metadata for TCB escapes (`@[extern]`,
`@[implemented_by]`, `@[csimp]`, `unsafe`, `partial`), derives published bounds
and verified certificate milestones directly from compiled Lean constants and
theorems, audits elaborated expressions across user declarations for forbidden
hardcoded manifest literals, computes FIPS 180-4 SHA-256 digests for all Lean
source files, and emits a single authoritative `manifest.json`.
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

private def targetLayerRank : String → Option Nat
  | "NumberTheory" => some 0
  | "Quasiperfect" => some 1
  | "QuasiperfectCerts" => some 2
  | "Search" => some 3
  | _ => none

private structure LayerViolation where
  module : String
  sourceTarget : String
  importedModule : String
  importedTarget : String

private def moduleToFile (modName : Name) : String :=
  "/".intercalate (modName.components.map Name.toString) ++ ".lean"

/-! ### Total Pure-Lean FIPS 180-4 SHA-256 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def readUInt32BE (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32
  let b1 := (bs.get! (off + 1)).toUInt32
  let b2 := (bs.get! (off + 2)).toUInt32
  let b3 := (bs.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def hexDigit (n : UInt32) : Char :=
  let d := n &&& 0xf
  if d < 10 then Char.ofNat (48 + d.toNat)
  else Char.ofNat (87 + d.toNat)

private def uint32ToHex (w : UInt32) : String :=
  String.ofList [
    hexDigit (w >>> 28),
    hexDigit (w >>> 24),
    hexDigit (w >>> 20),
    hexDigit (w >>> 16),
    hexDigit (w >>> 12),
    hexDigit (w >>> 8),
    hexDigit (w >>> 4),
    hexDigit w
  ]

private def sha256Hex (data : ByteArray) : String := Id.run do
  let bitLen : UInt64 := data.size.toUInt64 * 8
  let rem := (data.size + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  let mut padded := ByteArray.emptyWithCapacity (data.size + 1 + padZeros + 8)
  padded := padded ++ data
  padded := padded.push 0x80
  for _ in [:padZeros] do
    padded := padded.push 0x00
  for shift in #[56, 48, 40, 32, 24, 16, 8, 0] do
    padded := padded.push ((bitLen >>> shift.toUInt64) &&& 0xff).toUInt8

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := padded.size / 64
  for blk in [:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.replicate 64 0
    for i in [:16] do
      w := w.set! i (readUInt32BE padded (base + i * 4))
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2 := w[i - 2]!
      let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
      let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
      w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut hh := h7

    for i in [:64] do
      let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := hh + s1 + ch + sha256K[i]! + w[i]!
      let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := s0 + maj
      hh := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + hh

  uint32ToHex h0 ++ uint32ToHex h1 ++ uint32ToHex h2 ++ uint32ToHex h3 ++
    uint32ToHex h4 ++ uint32ToHex h5 ++ uint32ToHex h6 ++ uint32ToHex h7

private def sha256File (path : System.FilePath) : IO String := do
  if ← path.pathExists then
    let bytes ← IO.FS.readBinFile path
    return sha256Hex bytes
  else
    return ""

/-! ### Manifest Data Structures -/

private structure TheoremRecord where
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

private def TheoremRecord.toJson (r : TheoremRecord) : Json :=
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

private structure OpaqueRecord where
  name : String
  module : String
  target : String
  file : String
  axioms : Array String
  pureKernel : Bool
  deriving Inhabited

private def OpaqueRecord.toJson (r : OpaqueRecord) : Json :=
  Json.mkObj [
    ("name", Json.str r.name),
    ("module", Json.str r.module),
    ("target", Json.str r.target),
    ("file", Json.str r.file),
    ("pure_kernel", Json.bool r.pureKernel),
    ("axioms", Json.arr (r.axioms.map Json.str))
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

private structure ClassificationConflict where
  name : String
  module : String
  file : String
  reason : String
  deriving Inhabited

private def declKindOf? : ConstantInfo → Option String
  | .thmInfo _ => some "theorem"
  | .defnInfo _ => some "definition"
  | .opaqueInfo _ => some "opaque"
  | .axiomInfo _ => some "axiom"
  | _ => none

private def collectDeclAxioms (declName : Name) :
    CoreM (Array Name × Bool × Bool × Array Name) := do
  let rawAxioms ← Lean.collectAxioms declName
  let axNames := rawAxioms.qsort (fun a b => a.toString < b.toString)
  let usesSorry := axNames.any isSorryAxiom
  let usesReduceBool := axNames.any isOfReduceBoolAxiom
  let custom := axNames.filter fun ax =>
    !isStandardAxiom ax && !isSorryAxiom ax && !isOfReduceBoolAxiom ax
  return (axNames, usesSorry, usesReduceBool, custom)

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

private def conditionalHypothesisDisplayName (c : Name) : String :=
  match c with
  | .str _ "ABCConjectureStatement" => "ABCConjecture"
  | .str _ shortName => shortName
  | _ => c.toString

private def classifyTheoremStatus (env : Environment) (declName : Name) (typeExpr : Expr) :
    Except String (String × Option String) :=
  let isCoreTag := NumberTheory.Attributes.ualbfCoreTheoremAttr.hasTag env declName
  let isConjTag := NumberTheory.Attributes.ualbfConjecturalTheoremAttr.hasTag env declName
  if isCoreTag && isConjTag then
    .error "tagged with both @[ualbf_core_theorem] and @[ualbf_conjectural_theorem]"
  else
    let usedInType := typeExpr.getUsedConstants
    let condHyps := usedInType.filter fun c =>
      NumberTheory.Attributes.conditionalHypothesisAttr.hasTag env c
    if !condHyps.isEmpty then
      let dep := conditionalHypothesisDisplayName condHyps[0]!
      if isCoreTag then
        .error s!"tagged @[ualbf_core_theorem] but references @[conditional_hypothesis] {dep}"
      else
        .ok ("conjectural", some dep)
    else if isConjTag then
      .ok ("conjectural", some "ConditionalHypothesis")
    else
      .ok ("proven", none)

private structure ModuleAuditResult where
  records : Array TheoremRecord
  opaqueRecords : Array OpaqueRecord
  axiomViolations : Array AxiomViolation
  tcbViolations : Array TcbViolation
  classificationConflicts : Array ClassificationConflict
  auditedCount : Nat

private def auditSingleModule (modName : Name) (target : String)
    (constNames : Array Name) (csimpState : Compiler.CSimp.State)
    (collectTheorems : Bool) : CoreM ModuleAuditResult := do
  let env ← getEnv
  let mut records : Array TheoremRecord := #[]
  let mut opaqueRecords : Array OpaqueRecord := #[]
  let mut axiomViolations : Array AxiomViolation := #[]
  let mut tcbViolations : Array TcbViolation := #[]
  let mut classificationConflicts : Array ClassificationConflict := #[]
  let mut auditedCount : Nat := 0
  let modStr := modName.toString
  let file := moduleToFile modName
  for declName in constNames do
    if let some ci := env.find? declName then
      if let some declKind := declKindOf? ci then
        auditedCount := auditedCount + 1
        let escapes := checkTcbEscapes env csimpState declName modName target declKind ci
        if !escapes.isEmpty then
          tcbViolations := tcbViolations ++ escapes
        if NumberTheory.Attributes.ualbfCoreTheoremAttr.hasTag env declName &&
           NumberTheory.Attributes.ualbfConjecturalTheoremAttr.hasTag env declName then
          classificationConflicts := classificationConflicts.push {
            name := declName.toString
            module := modStr
            file := file
            reason := "tagged with both @[ualbf_core_theorem] and @[ualbf_conjectural_theorem]"
          }
        else if let .thmInfo v := ci then
          if !isInternalDecl declName then
            match classifyTheoremStatus env declName v.type with
            | .error reason =>
              classificationConflicts := classificationConflicts.push {
                name := declName.toString
                module := modStr
                file := file
                reason := reason
              }
            | .ok _ => pure ()
        if !isInternalDecl declName then
          let (axNames, usesSorry, usesReduceBool, custom) ← collectDeclAxioms declName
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
          if collectTheorems then
            match ci with
            | .thmInfo v =>
              match classifyTheoremStatus env declName v.type with
              | .ok (status, hypDep) =>
                records := records.push {
                  name := declName.toString
                  module := modStr
                  target := target
                  file := file
                  status := status
                  checksum := ""
                  hypothesisDependency := hypDep
                  axioms := axNames.map Name.toString
                  pureKernel := pureKernel
                  usesSorry := usesSorry
                  usesOfReduceBool := usesReduceBool
                  customAxioms := custom.map Name.toString
                }
              | .error _ => pure ()
            | .opaqueInfo _ =>
              opaqueRecords := opaqueRecords.push {
                name := declName.toString
                module := modStr
                target := target
                file := file
                axioms := axNames.map Name.toString
                pureKernel := pureKernel
              }
            | _ => pure ()
  return {
    records := records
    opaqueRecords := opaqueRecords
    axiomViolations := axiomViolations
    tcbViolations := tcbViolations
    classificationConflicts := classificationConflicts
    auditedCount := auditedCount
  }

private def natArrayJson (xs : Array Nat) : Json :=
  Json.arr (xs.map toJson)

private def jsMaxSafeInt : Nat := 9007199254740991

private def log10Floor (n : Nat) : Nat :=
  if n == 0 then 0 else (toString n).length - 1

private structure VerifiedNatBound where
  theoremName : Name
  moduleName : Name
  pureKernel : Bool
  value : Nat
  includeLog10 : Bool := false
  deriving Inhabited

private def VerifiedNatBound.toJson (b : VerifiedNatBound) : Json :=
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

private structure VerifiedSigmaPrimeBound where
  primary : VerifiedNatBound
  equivalentTheorem : Name
  deriving Inhabited

private def VerifiedSigmaPrimeBound.toJson (b : VerifiedSigmaPrimeBound) : Json :=
  Json.mkObj [
    ("theorem", Json.str b.primary.theoremName.toString),
    ("equivalent_theorem", Json.str b.equivalentTheorem.toString),
    ("module", Json.str b.primary.moduleName.toString),
    ("pure_kernel", Json.bool b.primary.pureKernel),
    ("value", Json.num b.primary.value)
  ]

private structure VerifiedBranchedNatBound where
  unconditional : VerifiedNatBound
  branches : List (String × VerifiedNatBound)
  deriving Inhabited

private def VerifiedBranchedNatBound.toJson (b : VerifiedBranchedNatBound) : Json :=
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

private structure VerifiedTheoremRef where
  theoremName : Name
  moduleName : Name
  pureKernel : Bool
  deriving Inhabited

private def VerifiedTheoremRef.toJson (r : VerifiedTheoremRef) : Json :=
  Json.mkObj [
    ("theorem", Json.str r.theoremName.toString),
    ("module", Json.str r.moduleName.toString),
    ("pure_kernel", Json.bool r.pureKernel)
  ]

private structure VerifiedBoundsBundle where
  -- Cross-verified omega bounds
  omegaPrasadSunitha : VerifiedNatBound
  omegaDiv5Coprime3 : VerifiedNatBound
  omegaHagis1982 : VerifiedNatBound
  omegaNotDiv15 : VerifiedNatBound
  -- Analytical lower bounds
  lbUnconditional : VerifiedNatBound
  lbDiv3 : VerifiedNatBound
  lbCoprime3 : VerifiedNatBound
  lbCoprime15 : VerifiedNatBound
  -- Prime factor bounds
  lpfN : VerifiedNatBound
  secondLpfN : VerifiedNatBound
  lpfProduct : VerifiedNatBound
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
  -- Optional Bound10Cert certificate bound
  optionalBound10Cert : Option (VerifiedNatBound × Nat)

private def isQuasiperfectName : Name := `UALBF.IsQuasiperfect

private def verifyPureTheorem (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) : MetaM (Name × TheoremVal) := do
  let env ← getEnv
  let some ci := env.find? declName
    | throwError "Bound verification failed for {declName}: declaration not found in Lean.Environment"
  let .thmInfo val := ci
    | throwError "Bound verification failed for {declName}: expected ConstantInfo.thmInfo"
  let some modIdx := env.getModuleIdxFor? declName
    | throwError "Bound verification failed for {declName}: could not resolve defining module"
  let modName := env.header.moduleNames[modIdx.toNat]!
  match auditedRecords.get? declName.toString with
  | some rec =>
    if !rec.pureKernel || rec.usesSorry || rec.usesOfReduceBool || !rec.customAxioms.isEmpty then
      throwError "Bound verification failed for {declName} ({modName}): non-pure-kernel axioms {rec.axioms.toList}"
  | none =>
    let (axNames, usesSorry, usesReduceBool, custom) ← collectDeclAxioms declName
    if usesSorry || usesReduceBool || !custom.isEmpty then
      throwError "Bound verification failed for {declName} ({modName}): non-pure-kernel axioms {axNames.toList}"
  return (modName, val)

private def extractNatExprAux : Nat → Expr → MetaM (Option Nat)
  | 0, _ => return none
  | fuel + 1, e => do
    if let some n ← Meta.getNatValue? e then
      return some n
    let e' := e.consumeMData
    if e'.isAppOfArity ``HPow.hPow 6 then
      let baseExpr := e'.getArg! 4
      let expExpr := e'.getArg! 5
      if let (some b, some k) := (← extractNatExprAux fuel baseExpr, ← extractNatExprAux fuel expExpr) then
        return some (b ^ k)
    let reduced ← Meta.whnf e'
    if let some n ← Meta.getNatValue? reduced then
      return some n
    if reduced.isAppOfArity ``Nat.succ 1 then
      if let some pred ← extractNatExprAux fuel (reduced.getArg! 0) then
        return some (pred + 1)
    return none

private def extractNatExpr (e : Expr) : MetaM (Option Nat) :=
  extractNatExprAux 16 e

private def hasQuasiperfectHyp (fvars : Array Expr) : MetaM Bool := do
  for fv in fvars do
    let ty ← Meta.inferType fv
    if ty.getUsedConstants.contains isQuasiperfectName then
      return true
  return false

private def verifyLeLowerBound (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) (expectedRhsConst? : Option Name)
    (includeLog10 : Bool := false) : MetaM VerifiedNatBound := do
  let (modName, val) ← verifyPureTheorem auditedRecords declName
  let boundVal ← Meta.forallTelescopeReducing val.type fun fvars body => do
    if !(← hasQuasiperfectHyp fvars) then
      throwError "Bound verification failed for {declName}: missing IsQuasiperfect hypothesis"
    let body := body.consumeMData
    if !body.isAppOfArity ``LE.le 4 then
      throwError "Bound verification failed for {declName}: expected conclusion of shape `c ≤ rhs`, got {body}"
    let lhs := body.getArg! 2
    let rhs := body.getArg! 3
    match expectedRhsConst? with
    | some expectedConst =>
      if !rhs.getUsedConstants.contains expectedConst then
        throwError "Bound verification failed for {declName}: RHS {rhs} does not reference expected constant {expectedConst}"
    | none =>
      if !rhs.isFVar then
        throwError "Bound verification failed for {declName}: expected RHS to be bound variable N, got {rhs}"
    let some n ← extractNatExpr lhs
      | throwError "Bound verification failed for {declName}: could not extract Nat literal from LHS {lhs}"
    return n
  return {
    theoremName := declName
    moduleName := modName
    pureKernel := true
    value := boundVal
    includeLog10 := includeLog10
  }

private def verifyExistsPrimeFactorGeBound (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) : MetaM VerifiedNatBound := do
  let (modName, val) ← verifyPureTheorem auditedRecords declName
  let boundVal ← Meta.forallTelescopeReducing val.type fun fvars body => do
    if !(← hasQuasiperfectHyp fvars) then
      throwError "Bound verification failed for {declName}: missing IsQuasiperfect hypothesis"
    let body := body.consumeMData
    if !body.isAppOfArity ``Exists 2 then
      throwError "Bound verification failed for {declName}: expected existential conclusion `∃ q ∈ ..., c ≤ q`, got {body}"
    let pred := body.getArg! 1
    Meta.lambdaTelescope pred fun qVars inner => do
      let inner := inner.consumeMData
      let ineqExpr ←
        if inner.isAppOfArity ``And 2 then
          pure (inner.getArg! 1).consumeMData
        else if inner.isAppOfArity ``Exists 2 then
          Meta.lambdaTelescope (inner.getArg! 1) fun _ body2 => pure body2.consumeMData
        else
          throwError "Bound verification failed for {declName}: expected conjunction inside Exists, got {inner}"
      if !ineqExpr.isAppOfArity ``LE.le 4 then
        throwError "Bound verification failed for {declName}: expected `c ≤ q` inside Exists, got {ineqExpr}"
      let lhs := ineqExpr.getArg! 2
      let rhs := ineqExpr.getArg! 3
      if !rhs.isFVar || !(qVars.contains rhs) then
        throwError "Bound verification failed for {declName}: expected RHS of `c ≤ q` to be existential witness q"
      let some n ← extractNatExpr lhs
        | throwError "Bound verification failed for {declName}: could not extract Nat literal from LHS {lhs}"
      return n
  return {
    theoremName := declName
    moduleName := modName
    pureKernel := true
    value := boundVal
  }

private def verifyTheoremShape (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) (expectedConst : Name) :
    MetaM VerifiedTheoremRef := do
  let (modName, val) ← verifyPureTheorem auditedRecords declName
  Meta.forallTelescopeReducing val.type fun fvars body => do
    let hasHyp ← hasQuasiperfectHyp fvars
    let bodyHasQpn := body.getUsedConstants.contains isQuasiperfectName
    if !hasHyp && !bodyHasQpn then
      throwError "Bound verification failed for {declName}: theorem does not reference IsQuasiperfect"
    if !body.getUsedConstants.contains expectedConst then
      throwError "Bound verification failed for {declName}: conclusion does not reference expected constant {expectedConst}"
  return {
    theoremName := declName
    moduleName := modName
    pureKernel := true
  }

private def verifyCrossCheckedConstant (bound : VerifiedNatBound) (constName : String)
    (expectedConstVal : Nat) : MetaM VerifiedNatBound := do
  if bound.value != expectedConstVal then
    throwError "Bound verification failed for {bound.theoremName}: theorem proves {bound.value}, but {constName} is {expectedConstVal}"
  return bound

private def verifyOptionalBoundCert (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) :
    MetaM (Option (VerifiedNatBound × Nat)) := do
  let env ← getEnv
  let some _ := env.find? declName
    | return none
  let (modName, val) ← verifyPureTheorem auditedRecords declName
  let boundVal ← Meta.forallTelescopeReducing val.type fun fvars body => do
    let body := body.consumeMData
    let hasHyp ← hasQuasiperfectHyp fvars
    if !hasHyp && !body.getUsedConstants.contains isQuasiperfectName then
      throwError "Bound verification failed for {declName}: theorem does not reference IsQuasiperfect"
    let mut extracted : Option Nat := none
    for fv in fvars do
      let ty := (← Meta.inferType fv).consumeMData
      if ty.isAppOfArity ``LE.le 4 then
        let rhs := ty.getArg! 3
        if let some n ← extractNatExpr rhs then
          extracted := some n
    let some n := extracted
      | throwError "Bound verification failed for {declName}: could not extract upper bound from hypothesis `N ≤ B`"
    return n
  let recBound : VerifiedNatBound := {
    theoremName := declName
    moduleName := modName
    pureKernel := true
    value := boundVal
    includeLog10 := true
  }
  return some (recBound, log10Floor boundVal)

private def verifyAllBounds (auditedRecords : Std.HashMap String TheoremRecord) :
    MetaM VerifiedBoundsBundle := do
  -- 1. Cross-verify omega_bounds against compiled theorems and Quasiperfect.Constants
  let omegaPrasadSunitha ← verifyCrossCheckedConstant
    (← verifyLeLowerBound auditedRecords `UALBF.QPN.HagisCohen.qpn_coprime_15_omega_ge_16 (some `Nat.primeFactors))
    "UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND"
    UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND
  let omegaDiv5Coprime3 ← verifyCrossCheckedConstant
    (← verifyLeLowerBound auditedRecords `UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9 (some `Nat.primeFactors))
    "UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND"
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND
  let omegaHagis1982 ← verifyCrossCheckedConstant
    (← verifyLeLowerBound auditedRecords `UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound (some `Nat.primeFactors))
    "UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND"
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND
  let omegaNotDiv15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.PrasadSunitha.qpn_not_div_15_omega_ge_8 (some `Nat.primeFactors)

  -- 2. Analytical lower bounds (Quasiperfect.AnalyticalLowerBound)
  let lbUnconditional ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_unconditional none true
  let lbDiv3 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_div_3 none true
  let lbCoprime3 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_3 none true
  let lbCoprime15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_15 none true

  -- 3. Prime factor bounds (Quasiperfect.LargestPrimeFactor & Quasiperfect.SmoothnessBound)
  let lpfN ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_ge_97
      (some `UALBF.QPN.LargestPrimeFactor.largestPrimeFactor)
  let secondLpfN ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.LargestPrimeFactor.secondLargestPrimeFactor_ge_53
      (some `UALBF.QPN.LargestPrimeFactor.secondLargestPrimeFactor)
  let lpfProduct ←
    verifyLeLowerBound auditedRecords
      `UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_mul_secondLargestPrimeFactor_ge_5141
      (some `UALBF.QPN.LargestPrimeFactor.secondLargestPrimeFactor)
  let lpfSigmaPrimary ←
    verifyExistsPrimeFactorGeBound auditedRecords `UALBF.QPN.SmoothnessBound.qpn_sigma_largest_prime_factor_ge_139
  let lpfSigmaEquiv ←
    verifyExistsPrimeFactorGeBound auditedRecords `UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_139
  if lpfSigmaPrimary.value != lpfSigmaEquiv.value then
    throwError "Bound verification failed: {lpfSigmaPrimary.theoremName} ({lpfSigmaPrimary.value}) != {lpfSigmaEquiv.theoremName} ({lpfSigmaEquiv.value})"
  let lpfSigma : VerifiedSigmaPrimeBound := {
    primary := lpfSigmaPrimary
    equivalentTheorem := lpfSigmaEquiv.theoremName
  }

  -- 4. Multiplicity bounds (Quasiperfect.MultiplicityBounds)
  let bigOmegaUncond ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_20 (some `Nat.factorization)
  let bigOmegaDiv15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_20_div_15 (some `Nat.factorization)
  let bigOmegaDiv3Not5 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_22_div_3_not_div_5
      (some `Nat.factorization)
  let bigOmegaDiv5Cop3 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_22_div_5_coprime_3
      (some `Nat.factorization)
  let bigOmegaCop15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_32_coprime_15
      (some `Nat.factorization)
  let bigOmegaN : VerifiedBranchedNatBound := {
    unconditional := bigOmegaUncond
    branches := [
      ("div_15", bigOmegaDiv15),
      ("div_3_not_div_5", bigOmegaDiv3Not5),
      ("div_5_coprime_3", bigOmegaDiv5Cop3),
      ("coprime_15", bigOmegaCop15)
    ]
  }

  let bigOmega2N1Uncond ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_7
      (some `Nat.factorization)
  let bigOmega2N1NotDiv15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_8_not_div_15
      (some `Nat.factorization)
  let bigOmega2N1Cop3 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_9_coprime_3
      (some `Nat.factorization)
  let bigOmega2N1Cop15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_16_coprime_15
      (some `Nat.factorization)
  let bigOmegaTwoNPlusOne : VerifiedBranchedNatBound := {
    unconditional := bigOmega2N1Uncond
    branches := [
      ("not_div_15", bigOmega2N1NotDiv15),
      ("coprime_3", bigOmega2N1Cop3),
      ("coprime_15", bigOmega2N1Cop15)
    ]
  }

  -- 5. Divisor count bounds (Quasiperfect.MultiplicityBounds)
  let tauUncond ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_tau_ge_8505 (some `Nat.divisors)
  let tauDiv15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_tau_ge_8505_div_15 (some `Nat.divisors)
  let tauDiv3Not5 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_tau_ge_30375_div_3_not_div_5
      (some `Nat.divisors)
  let tauDiv5Cop3 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_tau_ge_45927_div_5_coprime_3
      (some `Nat.divisors)
  let tauCop15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_tau_ge_43046721_coprime_15
      (some `Nat.divisors)
  let tauN : VerifiedBranchedNatBound := {
    unconditional := tauUncond
    branches := [
      ("div_15", tauDiv15),
      ("div_3_not_div_5", tauDiv3Not5),
      ("div_5_coprime_3", tauDiv5Cop3),
      ("coprime_15", tauCop15)
    ]
  }

  -- 6. Effective omega upper bounds (Quasiperfect.UpperBoundByOmega)
  let upperByOmega ←
    verifyTheoremShape auditedRecords `UALBF.QPN.UpperBoundByOmega.qpn_upper_bound_by_omega
      `UALBF.QPN.UpperBoundByOmega.omegaUpperBound
  let upperOfOmegaLe ←
    verifyTheoremShape auditedRecords `UALBF.QPN.UpperBoundByOmega.qpn_upper_bound_of_omega_le
      `UALBF.QPN.UpperBoundByOmega.omegaUpperBound
  let finiteOfOmegaLe ←
    verifyTheoremShape auditedRecords `UALBF.QPN.UpperBoundByOmega.qpn_finite_of_omega_le
      `Set.Finite

  -- 7. Optional sharded certificate bound (QuasiperfectCerts.Bound10Cert)
  let optionalBound10Cert ←
    verifyOptionalBoundCert auditedRecords `UALBF.Certificate.Bound10Cert.no_qpn_le_10_10

  return {
    omegaPrasadSunitha := omegaPrasadSunitha
    omegaDiv5Coprime3 := omegaDiv5Coprime3
    omegaHagis1982 := omegaHagis1982
    omegaNotDiv15 := omegaNotDiv15
    lbUnconditional := lbUnconditional
    lbDiv3 := lbDiv3
    lbCoprime3 := lbCoprime3
    lbCoprime15 := lbCoprime15
    lpfN := lpfN
    secondLpfN := secondLpfN
    lpfProduct := lpfProduct
    lpfSigma := lpfSigma
    bigOmegaN := bigOmegaN
    bigOmegaTwoNPlusOne := bigOmegaTwoNPlusOne
    tauN := tauN
    upperByOmega := upperByOmega
    upperOfOmegaLe := upperOfOmegaLe
    finiteOfOmegaLe := finiteOfOmegaLe
    optionalBound10Cert := optionalBound10Cert
  }

private def parseBoundLog10? (thmName : String) : Option Nat :=
  let shortName := (thmName.splitOn ".").getLastD thmName
  let pfx := "no_qpn_le_10_"
  if shortName.startsWith pfx then
    let suffix := (shortName.drop pfx.length).toString
    match suffix.toNat? with
    | some k => if k > 0 then some k else none
    | none => none
  else
    none

private def deriveVerifiedBoundsJson (modNames : Array Name) (records : Array TheoremRecord)
    (fileChecksums : Std.HashMap String String) (verified : VerifiedBoundsBundle) : Json := Id.run do
  let mut discovered : Array (Nat × TheoremRecord) := #[]
  for r in records do
    if r.target == "QuasiperfectCerts" && r.pureKernel && r.status == "proven" then
      if let some k := parseBoundLog10? r.name then
        discovered := discovered.push (k, r)
  let discoveredSorted := discovered.qsort (fun a b => a.1 < b.1)

  let analyticalLog10 := log10Floor verified.lbUnconditional.value
  let mut highestLog10 : Nat := analyticalLog10
  if let some (_, certLog10) := verified.optionalBound10Cert then
    highestLog10 := Nat.max highestLog10 certLog10

  let mut milestones : Array Json := #[]

  for (k, r) in discoveredSorted do
    highestLog10 := Nat.max highestLog10 k
    let shardPrefix := s!"QuasiperfectCerts.Bound{k}CertShard"
    let shardCount := (modNames.filter fun m => m.toString.startsWith shardPrefix).size
    let rootHash := fileChecksums.getD r.file ""
    milestones := milestones.push (Json.mkObj [
      ("id", Json.str s!"pure_kernel_10e{k}"),
      ("label", Json.str s!"Pure-Kernel Sharded Certificate (N <= 10^{k})"),
      ("target_log10", Json.num k),
      ("reference", Json.str r.name),
      ("status", Json.str "verified"),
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
      ("artifact_url", Json.null),
      ("bundle_sha256", Json.null),
      ("root_sha256", Json.null),
      ("shard_count", Json.null)
    ])

  Json.mkObj [
    ("highest_verified_log10", Json.num highestLog10),
    ("milestones", Json.arr milestones)
  ]

private def floatToJson (x : Float) : Json :=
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

private def boundsJson (modNames : Array Name) (records : Array TheoremRecord)
    (fileChecksums : Std.HashMap String String) (verified : VerifiedBoundsBundle) : Json :=
  let M := UALBF.Manifest.PRIME_SPLIT_THRESHOLD
  let _ := M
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
        ("justification", Json.str "Proved in Lean 4 by pure-kernel rfl reduction (UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9): every quasiperfect number coprime to 3 has at least 9 distinct prime factors."),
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
    ("analytical_lower_bounds", Json.mkObj [
      ("unconditional", verified.lbUnconditional.toJson),
      ("div_3", verified.lbDiv3.toJson),
      ("coprime_3", verified.lbCoprime3.toJson),
      ("coprime_15", verified.lbCoprime15.toJson)
    ]),
    ("prime_factor_bounds", Json.mkObj [
      ("largest_prime_factor_n", verified.lpfN.toJson),
      ("second_largest_prime_factor_n", verified.secondLpfN.toJson),
      ("largest_two_prime_factors_product", verified.lpfProduct.toJson),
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
      ("qpn_finite_of_omega_le", verified.finiteOfOmegaLe.toJson)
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
    ("lattice_target_penalty_base", floatToJson UALBF.Manifest.LATTICE_TARGET_PENALTY_BASE),
    ("lattice_precision_tolerance", floatToJson UALBF.Manifest.LATTICE_PRECISION_TOLERANCE),
    ("verified_bounds", deriveVerifiedBoundsJson modNames records fileChecksums verified)
  ]

/-! ### MetaM Hardcoded Manifest Literal Audit -/

private structure LiteralViolation where
  name : String
  module : String
  target : String
  file : String
  declKind : String
  literal : Nat
  deriving Inhabited

private def excludedLiteralBoundSections : Array String := #[
  "verified_bounds",
  "analytical_lower_bounds",
  "prime_factor_bounds",
  "multiplicity_bounds",
  "divisor_count_bounds",
  "omega_upper_bounds",
  "lattice_target_penalty_base",
  "lattice_precision_tolerance"
]

private def ignoredLiteralBounds : Std.HashSet Nat :=
  #[0, 1, 3, 4, 5, 7, 8, 9, 11, 16, 19, 24, 30, 35, 37, 46, 59, 61, 67, 69, 128, 1155, 2973, 100000].foldl
    (fun s n => s.insert n) {}

private def collectBoundsIntsAux : Nat → Json → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, acc => acc
  | fuel + 1, j, acc =>
    match j with
    | .obj kvs =>
      kvs.foldl (init := acc) fun s k v =>
        if excludedLiteralBoundSections.contains k then s
        else collectBoundsIntsAux fuel v s
    | .num n =>
      if n.exponent == 0 && n.mantissa >= 0 then
        acc.insert n.mantissa.toNat
      else
        acc
    | _ => acc

private def collectForbiddenLiterals (boundsVal : Json) : Std.HashSet Nat :=
  let raw := collectBoundsIntsAux 64 boundsVal {}
  raw.fold (init := {}) fun acc n =>
    if ignoredLiteralBounds.contains n then acc else acc.insert n

private def moduleLeafName (modName : Name) : String :=
  match modName with
  | .str _ s => s
  | _ => modName.toString

private def isGeneratedCertModuleLeaf (leaf : String) : Bool :=
  let prefixes : Array String := #[
    "Bound", "Div3Omega", "SecondLargest", "Smoothness", "SigmaSmoothness"
  ]
  prefixes.any fun pfx =>
    if leaf.startsWith pfx then
      let rest := (leaf.drop pfx.length).toString
      match rest.splitOn "Cert" with
      | [digits, suffix] =>
        digits.toNat?.isSome &&
          (suffix.isEmpty ||
           suffix == "Assembly" ||
           (suffix.startsWith "Shard" && ((suffix.drop 5).toString).toNat?.isSome))
      | _ => false
    else
      false

private def isLiteralAuditExemptModule (modName : Name) : Bool :=
  let leaf := moduleLeafName modName
  leaf == "ManifestConstants" ||
  leaf == "Constants" ||
  leaf == "ExportManifest" ||
  isGeneratedCertModuleLeaf leaf

private def extractNatLit? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``OfNat.ofNat && args.size >= 2 then
      match args[1]! with
      | .lit (.natVal n) => some n
      | _ => none
    else if (fn.isConstOf ``Nat.cast || fn.isConstOf ``Int.ofNat) && args.size >= 1 then
      match args.back! with
      | .lit (.natVal n) => some n
      | inner =>
        let ifn := inner.getAppFn
        let iargs := inner.getAppArgs
        if ifn.isConstOf ``OfNat.ofNat && iargs.size >= 2 then
          match iargs[1]! with
          | .lit (.natVal n) => some n
          | _ => none
        else
          none
    else
      none

/-- Return the subexpressions to continue auditing when `e` is a scoped contextual
    mathematical expression whose literal argument (such as `10000` in a ratio denominator,
    or `15` / `43` in divisibility, gcd, coprimality, or primality lemmas) is explicitly
    permitted. Returns `none` when `e` is not a scoped exemption. -/
private def contextualAllowedSubexprs? (e : Expr) : Option (Array Expr) :=
  let fn := e.getAppFn
  let args := e.getAppArgs
  -- Ratio denominator `lhs / 10000` (e.g., `10048 / (10000 : ℚ)` or `20018 / 10000`)
  if fn.isConstOf ``HDiv.hDiv && args.size == 6 then
    if extractNatLit? args[5]! == some 10000 then some #[args[4]!]
    else if extractNatLit? args[4]! == some 16 && extractNatLit? args[5]! == some 15 then some #[]
    else none
  else if fn.isConstOf ``Div.div && args.size == 4 then
    if extractNatLit? args[3]! == some 10000 then some #[args[2]!]
    else if extractNatLit? args[2]! == some 16 && extractNatLit? args[3]! == some 15 then some #[]
    else none
  else if fn.isConstOf ``Nat.div && args.size == 2 then
    if extractNatLit? args[1]! == some 10000 then some #[args[0]!] else none
  else if (fn.isConstOf ``Nat.gcd || fn.isConstOf `Nat.Coprime) && args.size == 2 then
    if extractNatLit? args[1]! == some 15 then some #[args[0]!]
    else if extractNatLit? args[0]! == some 15 then some #[args[1]!]
    else none
  else if fn.isConstOf ``Dvd.dvd && args.size == 4 then
    if extractNatLit? args[3]! == some 15 then some #[args[2]!]
    else if extractNatLit? args[2]! == some 15 then some #[args[3]!]
    else none
  else if fn.isConstOf ``LE.le && args.size == 4 then
    if extractNatLit? args[2]! == some 43 then some #[args[3]!] else none
  else if fn.isConstOf ``LT.lt && args.size == 4 then
    if extractNatLit? args[3]! == some 43 then some #[args[2]!] else none
  else
    none

private def collectDisallowedExprLiteralsAux (forbidden : Std.HashSet Nat)
    (foundRef : IO.Ref (Std.HashSet Nat)) : Nat → Array Expr → CoreM Unit
  | 0, _ => pure ()
  | fuel + 1, worklist => do
    if worklist.isEmpty then
      pure ()
    else
      let nextRef ← IO.mkRef (#[] : Array Expr)
      for root in worklist do
        root.forEach' fun sub => do
          if let some kept := contextualAllowedSubexprs? sub then
            for k in kept do
              nextRef.modify (·.push k)
            return false
          if let .lit (.natVal n) := sub then
            if forbidden.contains n then
              foundRef.modify (·.insert n)
          return true
      let next ← nextRef.get
      collectDisallowedExprLiteralsAux forbidden foundRef fuel next

private def isInternalLiteralDecl (n : Name) : Bool :=
  let userName := (privateToUserName? n).getD n
  isInternalDecl userName

private def auditModuleLiterals (env : Environment) (modName : Name) (target : String)
    (constNames : Array Name) (forbidden : Std.HashSet Nat) : CoreM (Array LiteralViolation) := do
  if forbidden.isEmpty || isLiteralAuditExemptModule modName then
    return #[]
  let modStr := modName.toString
  let file := moduleToFile modName
  let mut violations : Array LiteralViolation := #[]
  for declName in constNames do
    if !isInternalLiteralDecl declName && !isDerivedReprOrBEqHelper env declName &&
       !declName.toString.endsWith "._unsafe_rec" then
      if let some ci := env.find? declName then
        if let some declKind := declKindOf? ci then
          let foundRef ← IO.mkRef ({} : Std.HashSet Nat)
          let mut roots : Array Expr := #[ci.type]
          if let some val := ci.value? then
            roots := roots.push val
          collectDisallowedExprLiteralsAux forbidden foundRef 64 roots
          let found ← foundRef.get
          let sortedFound := found.toArray.qsort (· < ·)
          let displayName := ((privateToUserName? declName).getD declName).toString
          for lit in sortedFound do
            violations := violations.push {
              name := displayName
              module := modStr
              target := target
              file := file
              declKind := declKind
              literal := lit
            }
  return violations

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

  let modData := env.header.moduleData
  let mut layerViolations : Array LayerViolation := #[]
  let mut moduleTasks : Array (String × Task (Except IO.Error ModuleAuditResult)) := #[]
  for idx in [:modNames.size] do
    let modName := modNames[idx]!
    if let some target := moduleRootTarget modName then
      if h : idx < modData.size then
        if let some srcRank := targetLayerRank target then
          for imp in modData[idx].imports do
            if let some dstTarget := moduleRootTarget imp.module then
              if let some dstRank := targetLayerRank dstTarget then
                if dstRank > srcRank then
                  layerViolations := layerViolations.push {
                    module := modName.toString
                    sourceTarget := target
                    importedModule := imp.module.toString
                    importedTarget := dstTarget
                  }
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

  -- Audit standalone Search executable entrypoints in isolated environments to avoid `_root_.main` collisions.
  for execMod in standaloneSearchExecutables do
    if ← moduleOleanExists execMod then
      let execEnv ← importModules #[{ module := execMod }] {}
      let execCsimp := Compiler.CSimp.ext.getState execEnv
      let execModNames := execEnv.header.moduleNames
      let execModData := execEnv.header.moduleData
      let execAuditAction : CoreM (Array AxiomViolation × Array TcbViolation ×
          Array ClassificationConflict × Nat) := do
        let mut axViols : Array AxiomViolation := #[]
        let mut tcbViols : Array TcbViolation := #[]
        let mut conflicts : Array ClassificationConflict := #[]
        let mut audited : Nat := 0
        for idx in [:execModNames.size] do
          if execModNames[idx]! == execMod then
            if h : idx < execModData.size then
              let res ← auditSingleModule execMod "Search" execModData[idx].constNames execCsimp false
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
      let (vb, _) ← ((verifyAllBounds auditedRecords).run').toIO
        { fileName := "<export-manifest>", fileMap := default, maxHeartbeats := 0 } { env := env }
      pure (Except.ok vb)
    catch e =>
      pure (Except.error (toString e))
  let verifiedBounds ← match verifiedBoundsRes with
    | Except.ok vb => pure vb
    | Except.error msg =>
      IO.eprintln s!"ERROR: {msg}"
      return 1

  let boundsVal := boundsJson modNames records fileChecksums verifiedBounds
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

  for execMod in standaloneSearchExecutables do
    if !isLiteralAuditExemptModule execMod then
      if ← moduleOleanExists execMod then
        let execEnv ← importModules #[{ module := execMod }] {}
        let execModNames := execEnv.header.moduleNames
        let execModData := execEnv.header.moduleData
        for idx in [:execModNames.size] do
          if execModNames[idx]! == execMod then
            if h : idx < execModData.size then
              let (modLitViols, _) ←
                (auditModuleLiterals execEnv execMod "Search" execModData[idx].constNames forbiddenLiterals).toIO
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
    ("cross_language_bindings", Json.arr #[]),
    ("bounds", boundsVal)
  ]

  let rendered := manifest.pretty
  match outPath with
  | some p =>
    IO.FS.writeFile p (rendered ++ "\n")
    IO.eprintln s!"Wrote manifest ({records.size} theorems, {provenCount} proven, {conjecturalCount} conjectural, {pureRecs.size} pure-kernel, {totalAuditedDecls} audited declarations, 0 TCB escapes, 0 forbidden literals, 0 layering violations) to {p}"
  | none =>
    IO.println rendered
  return 0

end Search.ExportManifest

def main (args : List String) : IO UInt32 :=
  Search.ExportManifest.run args
