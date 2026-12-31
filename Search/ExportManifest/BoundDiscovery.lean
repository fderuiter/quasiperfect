import Lean
import NumberTheory.Attributes
import Search.ExportManifest.Types
import Search.ExportManifest.BoundVerifier

/-!
# MetaM Environment Bound Discovery & Maximality Verification

Scans compiled, pure-kernel `@[ualbf_core_theorem]` declarations across
`Quasiperfect` and `QuasiperfectCerts` using `Meta.forallTelescopeReducing`
and exact `fvar` binder verification (`verifyBinders`), selecting the strongest
verified bound per `(family, branch)` slot (maximum for lower bounds, minimum
for upper bounds) and failing closed if:
1. Any pinned theorem is strictly weaker than a discovered pure-kernel theorem
   in the same slot, or
2. Any `@[ualbf_manifest_bound]` declaration in `Quasiperfect` or
   `QuasiperfectCerts` fails pure-kernel verification or is left unhandled by
   the manifest exporter.
-/

namespace Search.ExportManifest

open Lean

inductive BoundDirection where
  | lower
  | upper
  deriving BEq, Repr, Inhabited

/-- Exact `Expr` target classifier for bound discovery so distinct theorem
    families sharing constants (e.g. `N.factorization` vs `(2*N+1).factorization`,
    or `secondLargestPrimeFactor N` vs `largestPrimeFactor N * secondLargestPrimeFactor N`)
    can never cross-match. -/
inductive BoundTarget where
  | selfN
  | omegaN
  | bigOmegaN
  | bigOmegaTwoNPlusOne
  | tauN
  | unaryFn (constName : Name)
  | mulConsts (required forbidden : Array Name)
  | existsSigmaPrime
  | existsTwoNPlusOnePrime
  deriving BEq, Repr, Inhabited

structure BoundSlot where
  slotId : String
  branch : BranchKind
  target : BoundTarget
  direction : BoundDirection := .lower
  includeLog10 : Bool := false
  pinned? : Option Name := none
  deriving Inhabited

structure SlotDiscoveryResult where
  winner : VerifiedNatBound
  matchedNames : Array Name
  deriving Inhabited

private def isNatLitVal (e : Expr) (k : Nat) : Bool :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => n == k
  | _ =>
    if e.isAppOf ``OfNat.ofNat && e.getAppNumArgs ≥ 2 then
      match (e.getArg! 1).consumeMData with
      | .lit (.natVal n) => n == k
      | _ => false
    else if k == 0 then
      e.isConstOf ``Nat.zero
    else if e.isAppOfArity ``Nat.succ 1 then
      match k with
      | 1 => (e.getArg! 0).consumeMData.isConstOf ``Nat.zero
      | 2 =>
        let inner := (e.getArg! 0).consumeMData
        inner.isAppOfArity ``Nat.succ 1 && (inner.getArg! 0).consumeMData.isConstOf ``Nat.zero
      | _ => false
    else
      false

private def isTwoMulN (e nFVar : Expr) : Bool :=
  let e := e.consumeMData
  let checkPair (lhs rhs : Expr) : Bool :=
    let lhs := lhs.consumeMData
    let rhs := rhs.consumeMData
    (isNatLitVal lhs 2 && rhs == nFVar) || (lhs == nFVar && isNatLitVal rhs 2)
  if e.isAppOfArity ``HMul.hMul 6 then
    checkPair (e.getArg! 4) (e.getArg! 5)
  else if e.isAppOfArity ``Mul.mul 4 then
    checkPair (e.getArg! 2) (e.getArg! 3)
  else if e.isAppOfArity ``Nat.mul 2 then
    checkPair (e.getArg! 0) (e.getArg! 1)
  else
    false

private def isTwoMulNPlusOne (e nFVar : Expr) : Bool :=
  let e := e.consumeMData
  let checkPair (lhs rhs : Expr) : Bool :=
    let lhs := lhs.consumeMData
    let rhs := rhs.consumeMData
    (isTwoMulN lhs nFVar && isNatLitVal rhs 1) || (isNatLitVal lhs 1 && isTwoMulN rhs nFVar)
  if e.isAppOfArity ``HAdd.hAdd 6 then
    checkPair (e.getArg! 4) (e.getArg! 5)
  else if e.isAppOfArity ``Add.add 4 then
    checkPair (e.getArg! 2) (e.getArg! 3)
  else if e.isAppOfArity ``Nat.add 2 then
    checkPair (e.getArg! 0) (e.getArg! 1)
  else
    false

private def isSigmaOfN (e nFVar : Expr) : Bool :=
  let e := e.consumeMData
  (e.isAppOfArity `NumberTheory.sigma 1 || e.isAppOfArity `UALBF.sigma 1) &&
  (e.getArg! 0).consumeMData == nFVar

private def isDirectFactorizationOfN (e nFVar : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity `Nat.factorization 1 && (e.getArg! 0).consumeMData == nFVar

private def isFactorizationOfTwoNPlusOne (e nFVar : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity `Nat.factorization 1 && isTwoMulNPlusOne (e.getArg! 0) nFVar

private def isMulApp (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``Mul.mul 4 || e.isAppOfArity ``Nat.mul 2

private def flattenMulFactorsAux : Nat → Expr → Array Expr
  | 0, e => #[e.consumeMData]
  | fuel + 1, e =>
    let e := e.consumeMData
    if e.isAppOfArity ``HMul.hMul 6 then
      flattenMulFactorsAux fuel (e.getArg! 4) ++ flattenMulFactorsAux fuel (e.getArg! 5)
    else if e.isAppOfArity ``Mul.mul 4 then
      flattenMulFactorsAux fuel (e.getArg! 2) ++ flattenMulFactorsAux fuel (e.getArg! 3)
    else if e.isAppOfArity ``Nat.mul 2 then
      flattenMulFactorsAux fuel (e.getArg! 0) ++ flattenMulFactorsAux fuel (e.getArg! 1)
    else
      #[e]

private def matchesMulConsts (e nFVar : Expr) (required forbidden : Array Name) : Bool :=
  if !isMulApp e then
    false
  else
    let factors := flattenMulFactorsAux 32 e
    if factors.size != required.size then
      false
    else
      let consts? : Option (Array Name) := factors.foldlM (init := #[]) fun acc f => do
        let f := f.consumeMData
        if f.getAppNumArgs == 1 && (f.getArg! 0).consumeMData == nFVar then
          match f.getAppFn.constName? with
          | some c => some (acc.push c)
          | none => none
        else
          none
      match consts? with
      | none => false
      | some actual =>
        let actualSorted := actual.qsort (fun a b => a.toString < b.toString)
        let reqSorted := required.qsort (fun a b => a.toString < b.toString)
        actualSorted == reqSorted && forbidden.all (fun c => !actualSorted.contains c)

private def matchesWitness (expr : Expr) (qFVar? : Option Expr) : Bool :=
  let expr := expr.consumeMData
  match qFVar? with
  | some qFVar => expr == qFVar
  | none => expr.isFVar

private def isPrimeOfWitness (e : Expr) (qFVar? : Option Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity `Nat.Prime 1 && matchesWitness (e.getArg! 0) qFVar?

private def isDvdSubject (e : Expr) (qFVar? : Option Expr) (subjectOk : Expr → Bool) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity ``Dvd.dvd 4 &&
  matchesWitness (e.getArg! 2) qFVar? &&
  subjectOk (e.getArg! 3)

private def isPrimeFactorsMem (e : Expr) (qFVar? : Option Expr) (subjectOk : Expr → Bool) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``Membership.mem 5 then
    let setExpr := (e.getArg! 3).consumeMData
    let elemExpr := (e.getArg! 4).consumeMData
    matchesWitness elemExpr qFVar? &&
    setExpr.isAppOfArity `Nat.primeFactors 1 &&
    subjectOk (setExpr.getArg! 0)
  else
    false

/-- Structurally verify a prime-factor membership predicate for `.existsSigmaPrime`
    or `.existsTwoNPlusOnePrime`: either `q ∈ (subject).primeFactors` or
    `Nat.Prime q ∧ q ∣ subject` (in either conjunct order). -/
def matchesExistsPrimePred (target : BoundTarget) (memExpr : Expr)
    (qFVar? : Option Expr) (nFVar : Expr) : Bool :=
  let subjectOk? : Option (Expr → Bool) :=
    match target with
    | .existsSigmaPrime => some (fun s => isSigmaOfN s nFVar)
    | .existsTwoNPlusOnePrime => some (fun s => isTwoMulNPlusOne s nFVar)
    | _ => none
  match subjectOk? with
  | none => false
  | some subjectOk =>
    let memExpr := memExpr.consumeMData
    if isPrimeFactorsMem memExpr qFVar? subjectOk then
      true
    else if memExpr.isAppOfArity ``And 2 then
      let lhs := (memExpr.getArg! 0).consumeMData
      let rhs := (memExpr.getArg! 1).consumeMData
      (isPrimeOfWitness lhs qFVar? && isDvdSubject rhs qFVar? subjectOk) ||
      (isPrimeOfWitness rhs qFVar? && isDvdSubject lhs qFVar? subjectOk)
    else
      false

/-- Normalize a `LE.le` or `GE.ge` inequality into `(lhs, rhs)` representing
    `lhs ≤ rhs` (swapping operands for `GE.ge`). Returns `none` otherwise. -/
def normalizeLeExpr? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``LE.le 4 then
    some ((e.getArg! 2).consumeMData, (e.getArg! 3).consumeMData)
  else if e.isAppOfArity ``GE.ge 4 then
    some ((e.getArg! 3).consumeMData, (e.getArg! 2).consumeMData)
  else
    none

def matchesBoundTarget (target : BoundTarget) (e nFVar : Expr) : Bool :=
  let e := e.consumeMData
  match target with
  | .selfN => e == nFVar
  | .omegaN =>
    if e.isAppOfArity `Finset.card 2 then
      let inner := (e.getArg! 1).consumeMData
      inner.isAppOfArity `Nat.primeFactors 1 && (inner.getArg! 0).consumeMData == nFVar
    else
      false
  | .bigOmegaN =>
    e.isAppOf `Finsupp.sum && e.getAppArgs.any (fun a => isDirectFactorizationOfN a nFVar)
  | .bigOmegaTwoNPlusOne =>
    e.isAppOf `Finsupp.sum && e.getAppArgs.any (fun a => isFactorizationOfTwoNPlusOne a nFVar)
  | .tauN =>
    if e.isAppOfArity `Finset.card 2 then
      let inner := (e.getArg! 1).consumeMData
      inner.isAppOfArity `Nat.divisors 1 && (inner.getArg! 0).consumeMData == nFVar
    else
      false
  | .unaryFn constName =>
    e.isAppOf constName && e.getAppNumArgs ≥ 1 && (e.getArg! 0).consumeMData == nFVar
  | .mulConsts required forbidden =>
    matchesMulConsts e nFVar required forbidden
  | .existsSigmaPrime =>
    matchesExistsPrimePred .existsSigmaPrime e none nFVar
  | .existsTwoNPlusOnePrime =>
    matchesExistsPrimePred .existsTwoNPlusOnePrime e none nFVar

private def quickMatchesTarget (target : BoundTarget) (used : Array Name) : Bool :=
  if !used.contains isQuasiperfectName then
    false
  else
    match target with
    | .selfN => true
    | .omegaN => used.contains `Nat.primeFactors
    | .bigOmegaN => used.contains `Nat.factorization
    | .bigOmegaTwoNPlusOne => used.contains `Nat.factorization
    | .tauN => used.contains `Nat.divisors
    | .unaryFn constName => used.contains constName
    | .mulConsts required _ => required.all (fun c => used.contains c)
    | .existsSigmaPrime => used.contains `NumberTheory.sigma || used.contains `UALBF.sigma
    | .existsTwoNPlusOnePrime => used.contains ``Exists

private def extractExistsPrimeParts? (inner : Expr) : MetaM (Option (Expr × Expr)) := do
  let inner := inner.consumeMData
  if inner.isAppOfArity ``Exists 2 then
    let memProp := (inner.getArg! 0).consumeMData
    let ineq ← Meta.lambdaTelescope (inner.getArg! 1) fun _ b2 => pure b2.consumeMData
    return some (memProp, ineq)
  else if inner.isAppOfArity ``And 2 then
    let a := (inner.getArg! 0).consumeMData
    let b := (inner.getArg! 1).consumeMData
    if a.isAppOfArity ``And 2 then
      return some (a, b)
    else if b.isAppOfArity ``And 2 then
      let b1 := (b.getArg! 0).consumeMData
      let b2 := (b.getArg! 1).consumeMData
      return some (mkApp2 (Expr.const ``And []) a b1, b2)
    else
      return some (a, b)
  else
    return none

/-- Attempt to match a single pure-kernel declaration against `slot`, returning
    `some VerifiedNatBound` iff the declaration's compiled Lean `Expr` type
    matches `slot.branch`, `slot.target`, and `slot.direction` with exact
    `fvar` binder verification. -/
def tryVerifySlotCandidate (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) (slot : BoundSlot) : MetaM (Option VerifiedNatBound) := do
  let (modName, val) ←
    try
      verifyPureTheorem auditedRecords declName
    catch _ =>
      return none
  if !quickMatchesTarget slot.target val.type.getUsedConstants then
    return none
  try
    let boundVal ← Meta.forallTelescopeReducing val.type fun fvars body => do
      let nFVar ← verifyBinders declName fvars slot.branch
      let body := body.consumeMData
      match slot.target with
      | .existsSigmaPrime | .existsTwoNPlusOnePrime =>
        if !body.isAppOfArity ``Exists 2 then
          throwError "not Exists"
        let pred := body.getArg! 1
        Meta.lambdaTelescope pred fun qVars inner => do
          if qVars.size != 1 then throwError "not single witness"
          let qFVar := qVars[0]!
          let some (memExpr, ineqExpr) ← extractExistsPrimeParts? inner
            | throwError "not conjunction"
          if !matchesExistsPrimePred slot.target memExpr (some qFVar) nFVar then
            throwError "mem mismatch"
          let some (lhs, rhs) := normalizeLeExpr? ineqExpr | throwError "not LE/GE"
          if rhs != qFVar then throwError "rhs != q"
          let some n ← extractNatExpr lhs | throwError "no nat"
          return n
      | _ =>
        let some (lhs, rhs) := normalizeLeExpr? body
          | throwError "not LE/GE"
        match slot.direction with
        | .lower =>
          if !matchesBoundTarget slot.target rhs nFVar then
            throwError "rhs target mismatch"
          let some n ← extractNatExpr lhs | throwError "no nat lhs"
          return n
        | .upper =>
          if !matchesBoundTarget slot.target lhs nFVar then
            throwError "lhs target mismatch"
          let some n ← extractNatExpr rhs | throwError "no nat rhs"
          return n
    return some {
      theoremName := declName
      moduleName := modName
      pureKernel := true
      value := boundVal
      includeLog10 := slot.includeLog10
    }
  catch _ =>
    return none

private def isStrictlyStronger (dir : BoundDirection) (a b : Nat) : Bool :=
  match dir with
  | .lower => a > b
  | .upper => a < b

/-- Scans all audited pure-kernel `@[ualbf_core_theorem]` declarations in
    `Quasiperfect` and `QuasiperfectCerts`, selects the strongest verified
    theorem matching `slot`, and fails closed if:
    - no matching pure-kernel theorem exists, or
    - `slot.pinned?` is specified and is strictly weaker than the strongest
      discovered pure-kernel theorem (or fails pure-kernel / shape verification). -/
def discoverStrongestSlot (auditedRecords : Std.HashMap String TheoremRecord)
    (records : Array TheoremRecord) (slot : BoundSlot) : MetaM SlotDiscoveryResult := do
  let env ← getEnv
  let mut candidates : Array VerifiedNatBound := #[]
  for r in records do
    if (r.target == "Quasiperfect" || r.target == "QuasiperfectCerts") &&
       r.pureKernel && r.status == "proven" then
      let declName := r.name.toName
      if NumberTheory.Attributes.ualbfCoreTheoremAttr.hasTag env declName then
        if let some b ← tryVerifySlotCandidate auditedRecords declName slot then
          candidates := candidates.push b
  if candidates.isEmpty then
    throwError "Bound discovery failed for slot '{slot.slotId}': no matching pure-kernel @[ualbf_core_theorem] found for branch {repr slot.branch}"
  let sorted := candidates.qsort fun a b =>
    if a.value != b.value then
      isStrictlyStronger slot.direction a.value b.value
    else
      a.theoremName.toString < b.theoremName.toString
  let best := sorted[0]!
  let matchedNames := sorted.map (·.theoremName)
  match slot.pinned? with
  | none =>
    return { winner := best, matchedNames := matchedNames }
  | some pinnedName =>
    let some pinnedBound ← tryVerifySlotCandidate auditedRecords pinnedName slot
      | throwError "Bound discovery failed for slot '{slot.slotId}': pinned theorem {pinnedName} failed pure-kernel or shape verification"
    if isStrictlyStronger slot.direction best.value pinnedBound.value then
      throwError "Stale bound pin detected for slot '{slot.slotId}': pinned theorem {pinnedName} proves {pinnedBound.value}, but pure-kernel theorem {best.theoremName} proves strictly stronger bound {best.value}"
    let winner := if pinnedBound.value == best.value then pinnedBound else best
    return { winner := winner, matchedNames := matchedNames }

/-- Fails closed if any `@[ualbf_manifest_bound]` declaration in `Quasiperfect`
    or `QuasiperfectCerts` fails pure-kernel verification or is not accounted
    for in `handledDecls` (matched by a discovered `BoundSlot` or exported in a
    structured theorem group). -/
def verifyManifestBoundCoverage (auditedRecords : Std.HashMap String TheoremRecord)
    (records : Array TheoremRecord) (handledDecls : Std.HashSet Name) : MetaM Unit := do
  let env ← getEnv
  let mut unhandled : Array Name := #[]
  for r in records do
    if r.target == "Quasiperfect" || r.target == "QuasiperfectCerts" then
      let declName := r.name.toName
      if NumberTheory.Attributes.ualbfManifestBoundAttr.hasTag env declName then
        let _ ← verifyPureTheorem auditedRecords declName
        if !handledDecls.contains declName then
          unhandled := unhandled.push declName
  if !unhandled.isEmpty then
    let sorted := unhandled.qsort (fun a b => a.toString < b.toString)
    let namesStr := ", ".intercalate (sorted.toList.map Name.toString)
    throwError "Unhandled @[ualbf_manifest_bound] declaration(s) not exported by BoundCatalog/ManifestJson: {namesStr}"

end Search.ExportManifest
