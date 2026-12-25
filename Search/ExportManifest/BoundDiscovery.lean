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

private def isDirectFactorizationOfN (e nFVar : Expr) : Bool :=
  let e := e.consumeMData
  e.isAppOfArity `Nat.factorization 1 && (e.getArg! 0).consumeMData == nFVar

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
    e.isAppOf `Finsupp.sum &&
    e.getUsedConstants.contains `Nat.factorization &&
    e.containsFVar nFVar.fvarId! &&
    !(e.getAppArgs.any (fun a => isDirectFactorizationOfN a nFVar))
  | .tauN =>
    if e.isAppOfArity `Finset.card 2 then
      let inner := (e.getArg! 1).consumeMData
      inner.isAppOfArity `Nat.divisors 1 && (inner.getArg! 0).consumeMData == nFVar
    else
      false
  | .unaryFn constName =>
    e.isAppOf constName && e.getAppNumArgs ≥ 1 && (e.getArg! 0).consumeMData == nFVar
  | .mulConsts required forbidden =>
    let used := e.getUsedConstants
    e.isAppOf ``HMul.hMul &&
    e.containsFVar nFVar.fvarId! &&
    required.all (fun c => used.contains c) &&
    forbidden.all (fun c => !used.contains c)
  | .existsSigmaPrime =>
    let used := e.getUsedConstants
    (used.contains `NumberTheory.sigma || used.contains `UALBF.sigma) && e.containsFVar nFVar.fvarId!
  | .existsTwoNPlusOnePrime =>
    let used := e.getUsedConstants
    !used.contains `NumberTheory.sigma &&
    !used.contains `UALBF.sigma &&
    used.contains ``HAdd.hAdd &&
    e.containsFVar nFVar.fvarId!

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
          let inner := inner.consumeMData
          let (memExpr, ineqExpr) ←
            if inner.isAppOfArity ``And 2 then
              pure ((inner.getArg! 0).consumeMData, (inner.getArg! 1).consumeMData)
            else if inner.isAppOfArity ``Exists 2 then
              let memProp := (inner.getArg! 0).consumeMData
              let ineq ← Meta.lambdaTelescope (inner.getArg! 1) fun _ b2 => pure b2.consumeMData
              pure (memProp, ineq)
            else
              throwError "not conjunction"
          if !memExpr.containsFVar qFVar.fvarId! || !matchesBoundTarget slot.target memExpr nFVar then
            throwError "mem mismatch"
          if !ineqExpr.isAppOfArity ``LE.le 4 then throwError "not LE"
          if (ineqExpr.getArg! 3).consumeMData != qFVar then throwError "rhs != q"
          let some n ← extractNatExpr (ineqExpr.getArg! 2) | throwError "no nat"
          return n
      | _ =>
        if !body.isAppOfArity ``LE.le 4 then
          throwError "not LE"
        let lhs := (body.getArg! 2).consumeMData
        let rhs := (body.getArg! 3).consumeMData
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
