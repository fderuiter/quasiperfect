import Lean
import Lean.Util.CollectAxioms
import NumberTheory.Attributes
import Search.ExportManifest.Types

/-!
# MetaM Axiom, TCB Escape & Theorem Classification Audit

Separates genuine Lean compiler auxiliary filtering (`isCompilerAuxDecl`) from
public manifest visibility (`isPublicManifestDecl`) so that **all** user
declarations—including `private` declarations and public `eq_*` lemmas—are
audited by `Lean.collectAxioms`, `checkTcbEscapes`, and classification guards,
while `manifest.json` `theorems` and `opaque_declarations` exclude mangled
`_private.*` entries.
-/

namespace Search.ExportManifest

open Lean

def isSorryAxiom (ax : Name) : Bool :=
  ax == ``sorryAx

def isOfReduceBoolAxiom (ax : Name) : Bool :=
  ax == ``Lean.ofReduceBool ||
  ax == ``Lean.trustCompiler ||
  containsSubstr ax.toString "native_decide"

def isStandardAxiom (ax : Name) : Bool :=
  standardAxioms.contains ax

/-- Returns `true` iff the final dot-separated segment of `s` has the exact
    compiler equation-lemma form `eq_<digits>` (e.g. `foo.eq_1`, `bar.eq_42`),
    without matching user declarations such as `eq_mul_pow_of_primeFactors_subset_two`. -/
def hasNumericEqSuffix (s : String) : Bool :=
  match (s.splitOn ".").reverse with
  | last :: _ =>
    if last.startsWith "eq_" then
      let rest := (last.drop 3).toString
      !rest.isEmpty && rest.all Char.isDigit
    else
      false
  | [] => false

/-- Returns `true` ONLY for genuine Lean compiler-generated auxiliary declarations.
    Unwraps `_private.<mod>.0.` via `Lean.privateToUserName` before checking
    `Name.isInternal` / `Name.isInternalDetail`, so:
    - 100% of user `_private.*` declarations remain axiom-audited (never skipped
      by `isCompilerAuxDecl`, while still excluded from public `manifest.json`
      listings by `isPublicManifestDecl`).
    - All public user-declared `eq_*` theorems remain audited and included.
    - All compiler-generated internal auxiliaries (`._sparseCasesOn_*`,
      `.else_eq`, `._simp_*`, `._sizeOf_*_eq`, `._unary`, `._proof_*`,
      `._match_*`, `._cstage`, `._sunfold`, `._redArg`, `._closed_*`,
      `._lambda_*`, `._splitter`, `._unsafe_rec`, `.eq_def`, `.eq_<digits>`)
      are classified as compiler aux. -/
def isCompilerAuxDecl (env : Environment) (n : Name) : Bool :=
  let userName := if Lean.isPrivateName n then Lean.privateToUserName n else n
  Lean.isAuxRecursor env n ||
  Lean.isNoConfusion env n ||
  Lean.Meta.isMatcherCore env n ||
  userName.isInternal ||
  userName.isInternalDetail ||
  let s := userName.toString
  containsSubstr s "._proof_" ||
  containsSubstr s "._match_" ||
  containsSubstr s "._cstage" ||
  containsSubstr s "._sunfold" ||
  containsSubstr s "._eq_" ||
  s.endsWith "._unsafe_rec" ||
  s.endsWith ".eq_def" ||
  hasNumericEqSuffix s

/-- Returns `true` iff `n` should be listed in `manifest.json` (`theorems` /
    `opaque_declarations`): non-auxiliary and non-private. Public `eq_*` user
    theorems are included; `_private.*` declarations are audited via
    `isCompilerAuxDecl` but excluded from the public manifest listings. -/
def isPublicManifestDecl (env : Environment) (n : Name) : Bool :=
  !isCompilerAuxDecl env n && !Lean.isPrivateName n

/-- Deterministically sorts and deduplicates theorem records by declaration name
    so realized constants recorded in multiple modules can never emit duplicate
    entries in `manifest.json`. -/
def dedupTheoremRecords (records : Array TheoremRecord) : Array TheoremRecord := Id.run do
  let sorted := records.qsort fun a b =>
    if a.name != b.name then a.name < b.name else a.module < b.module
  let mut seen : Std.HashSet String := {}
  let mut out : Array TheoremRecord := #[]
  for r in sorted do
    if !seen.contains r.name then
      seen := seen.insert r.name
      out := out.push r
  return out

/-- Deterministically sorts and deduplicates opaque records by declaration name. -/
def dedupOpaqueRecords (records : Array OpaqueRecord) : Array OpaqueRecord := Id.run do
  let sorted := records.qsort fun a b =>
    if a.name != b.name then a.name < b.name else a.module < b.module
  let mut seen : Std.HashSet String := {}
  let mut out : Array OpaqueRecord := #[]
  for r in sorted do
    if !seen.contains r.name then
      seen := seen.insert r.name
      out := out.push r
  return out

/-- Persistent environment-wide memoization cache mapping each constant name to its
    exact sorted transitive axiom array. -/
structure AxiomCache where
  cache : Std.HashMap Name (Array Name) := {}
  deriving Inhabited

/-- Direct dependency extraction mirroring `Lean.CollectAxioms.collect` across all
    `ConstantInfo` constructors. Returns `(isAxiom, directDeps)`. -/
private def directConstantDeps (privateEnv : Environment) (c : Name) : Bool × Array Name :=
  match privateEnv.checked.get.find? c with
  | some (.axiomInfo v)  => (true, v.type.getUsedConstants)
  | some (.defnInfo v)   => (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.thmInfo v)    => (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.opaqueInfo v) => (false, v.type.getUsedConstants ++ v.value.getUsedConstants)
  | some (.quotInfo _)   => (false, #[])
  | some (.ctorInfo v)   => (false, v.type.getUsedConstants)
  | some (.recInfo v)    => (false, v.type.getUsedConstants)
  | some (.inductInfo v) => (false, v.type.getUsedConstants ++ v.ctors.toArray)
  | none                 => (false, #[])

private structure DfsFrame where
  name : Name
  deps : Array Name
  depIdx : Nat
  disc : Nat
  lowlink : Nat
  axioms : NameSet
  deriving Inhabited

/-- Total (non-`partial`) iterative Tarjan-SCC transitive axiom collector.
    Visits each uncached constant in `privateEnv` at most once per audit pass,
    persists exact sorted transitive axiom arrays for every completed SCC into
    `AxiomCache`, produces the exact same sorted axiom set as `Lean.collectAxioms`,
    and fails closed with `.error` if `dfsStack` remains non-empty after `maxSteps`. -/
def collectAxiomsMemoized (env : Environment) (cache : AxiomCache) (root : Name)
    (maxSteps : Nat := 100000000) : Except String (Array Name × AxiomCache) := Id.run do
  if let some cached := cache.cache.get? root then
    return .ok (cached, cache)
  let privateEnv := env.setExporting false
  let mut memo := cache.cache
  let mut nextDisc : Nat := 0
  let mut dfsStack : Array DfsFrame := #[]
  let mut tarjanStack : Array Name := #[]
  let mut onTarjan : Std.HashMap Name Nat := {}
  let (rootIsAx, rootDeps) := directConstantDeps privateEnv root
  let rootInitAx : NameSet := if rootIsAx then ({} : NameSet).insert root else {}
  dfsStack := dfsStack.push {
    name := root
    deps := rootDeps
    depIdx := 0
    disc := nextDisc
    lowlink := nextDisc
    axioms := rootInitAx
  }
  tarjanStack := tarjanStack.push root
  onTarjan := onTarjan.insert root nextDisc
  nextDisc := nextDisc + 1
  let mut rootResult : Array Name := #[]
  -- Total iteration bound: each constant is pushed/popped at most once plus one step per edge.
  for _ in [:maxSteps] do
    if dfsStack.isEmpty then
      break
    let topIdx := dfsStack.size - 1
    let frame := dfsStack[topIdx]!
    if h : frame.depIdx < frame.deps.size then
      let dep := frame.deps[frame.depIdx]
      let frame' := { frame with depIdx := frame.depIdx + 1 }
      if let some cachedAxs := memo.get? dep then
        let merged := cachedAxs.foldl (init := frame'.axioms) fun acc ax => acc.insert ax
        dfsStack := dfsStack.set! topIdx { frame' with axioms := merged }
      else if let some depDisc := onTarjan.get? dep then
        dfsStack := dfsStack.set! topIdx { frame' with lowlink := Nat.min frame'.lowlink depDisc }
      else
        dfsStack := dfsStack.set! topIdx frame'
        let (isAx, depDeps) := directConstantDeps privateEnv dep
        let initAx : NameSet := if isAx then ({} : NameSet).insert dep else {}
        let d := nextDisc
        nextDisc := nextDisc + 1
        dfsStack := dfsStack.push {
          name := dep
          deps := depDeps
          depIdx := 0
          disc := d
          lowlink := d
          axioms := initAx
        }
        tarjanStack := tarjanStack.push dep
        onTarjan := onTarjan.insert dep d
    else
      dfsStack := dfsStack.pop
      let mut sccResult : Option (Array Name) := none
      if frame.lowlink == frame.disc then
        let result := frame.axioms.toArray.qsort (fun a b => a.toString < b.toString)
        sccResult := some result
        let popBound := tarjanStack.size
        for _ in [:popBound] do
          if tarjanStack.isEmpty then
            break
          let w := tarjanStack.back!
          tarjanStack := tarjanStack.pop
          onTarjan := onTarjan.erase w
          memo := memo.insert w result
          if w == frame.name then
            break
      if !dfsStack.isEmpty then
        let parentIdx := dfsStack.size - 1
        let parent := dfsStack[parentIdx]!
        let merged := frame.axioms.foldl (init := parent.axioms) fun acc ax => acc.insert ax
        dfsStack := dfsStack.set! parentIdx {
          parent with
          axioms := merged
          lowlink := Nat.min parent.lowlink frame.lowlink
        }
      else
        rootResult := sccResult.getD (frame.axioms.toArray.qsort (fun a b => a.toString < b.toString))
  if !dfsStack.isEmpty then
    return .error s!"Axiom collection step limit ({maxSteps}) exceeded while auditing '{root}' ({dfsStack.size} unresolved DFS frame(s) remaining)"
  return .ok (rootResult, { cache := memo })

def collectDeclAxiomsCached (cacheRef : IO.Ref AxiomCache) (declName : Name) :
    CoreM (Array Name × Bool × Bool × Array Name) := do
  let env ← getEnv
  let cache ← cacheRef.get
  let (axNames, cache') ←
    match collectAxiomsMemoized env cache declName with
    | .ok res => pure res
    | .error err => throwError "{err}"
  cacheRef.set cache'
  let usesSorry := axNames.any isSorryAxiom
  let usesReduceBool := axNames.any isOfReduceBoolAxiom
  let custom := axNames.filter fun ax =>
    !isStandardAxiom ax && !isSorryAxiom ax && !isOfReduceBoolAxiom ax
  return (axNames, usesSorry, usesReduceBool, custom)

def collectDeclAxioms (declName : Name) :
    CoreM (Array Name × Bool × Bool × Array Name) := do
  let rawAxioms ← Lean.collectAxioms declName
  let axNames := rawAxioms.qsort (fun a b => a.toString < b.toString)
  let usesSorry := axNames.any isSorryAxiom
  let usesReduceBool := axNames.any isOfReduceBoolAxiom
  let custom := axNames.filter fun ax =>
    !isStandardAxiom ax && !isSorryAxiom ax && !isOfReduceBoolAxiom ax
  return (axNames, usesSorry, usesReduceBool, custom)

def isDerivedReprOrBEqHelper (env : Environment) (declName : Name) : Bool :=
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

def checkTcbEscapes (env : Environment) (csimpState : Compiler.CSimp.State)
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

def conditionalHypothesisDisplayName (c : Name) : String :=
  match c with
  | .str _ "ABCConjectureStatement" => "ABCConjecture"
  | .str _ shortName => shortName
  | _ => c.toString

def classifyTheoremStatus (env : Environment) (declName : Name) (typeExpr : Expr) :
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

def auditSingleModuleCached (cacheRef : IO.Ref AxiomCache) (modName : Name) (target : String)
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
          if !isCompilerAuxDecl env declName then
            match classifyTheoremStatus env declName v.type with
            | .error reason =>
              classificationConflicts := classificationConflicts.push {
                name := declName.toString
                module := modStr
                file := file
                reason := reason
              }
            | .ok _ => pure ()
        if !isCompilerAuxDecl env declName then
          auditedCount := auditedCount + 1
          let (axNames, usesSorry, usesReduceBool, custom) ← collectDeclAxiomsCached cacheRef declName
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
          if collectTheorems && isPublicManifestDecl env declName then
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

def auditSingleModule (modName : Name) (target : String)
    (constNames : Array Name) (csimpState : Compiler.CSimp.State)
    (collectTheorems : Bool) : CoreM ModuleAuditResult := do
  let cacheRef ← IO.mkRef ({} : AxiomCache)
  auditSingleModuleCached cacheRef modName target constNames csimpState collectTheorems

end Search.ExportManifest
