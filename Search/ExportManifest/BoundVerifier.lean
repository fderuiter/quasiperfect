import Lean
import Quasiperfect.Constants
import Search.ExportManifest.Types
import Search.ExportManifest.AxiomAudit

/-!
# Strict MetaM Bound & Certificate Verifier

Inspects compiled Lean 4 `Expr` theorem types inside `MetaM` to verify:
1. Exact `N` `fvar` identity between `IsQuasiperfect N`, branch predicates,
   and inequality conclusions (`c ≤ rhs`, `∃ q ∈ (... N ...), c ≤ q`).
2. Strict allowlisting of declared branch predicates matched to each theorem's
   `BranchKind`, rejecting all extraneous or contradictory hypotheses (`False`,
   `1 = 0`, arbitrary `Prop`, or mismatched binders).
3. Strict certificate verification (`∀ N ≤ B, ¬ IsQuasiperfect N`) requiring
   exact 3 binders `(N : ℕ)`, `(h_le : N ≤ B)`, `(h_qpn : IsQuasiperfect N)`
   with conclusion `False`, deriving `highest_verified_log10` and roadmap
   milestones solely from verified `Nat` bounds `B`.
-/

namespace Search.ExportManifest

open Lean

inductive BranchPred where
  | dvd (k : Nat)
  | notDvd (k : Nat)
  | gcdEqOne (k : Nat)
  | modOr (m r1 r2 : Nat)
  | omegaEq (k : Nat)
  deriving BEq, Repr, Inhabited

inductive BranchKind where
  | unconditional
  | div3
  | div15
  | notDiv15
  | coprime3
  | coprime15
  | coprime21
  | coprime105
  | coprime1155
  | coprime15015
  | div3NotDiv5
  | div5Coprime3
  | div3Div5Div17
  | coprime15Mod9OneOrSeven
  | coprime15Mod27FourOrTwentyTwo
  | div5Coprime3Mod9OneOrSeven
  | omegaEq7
  deriving BEq, Repr, Inhabited

def BranchKind.expectedPreds : BranchKind → List BranchPred
  | .unconditional => []
  | .div3 => [.dvd 3]
  | .div15 => [.dvd 15]
  | .notDiv15 => [.notDvd 15]
  | .coprime3 => [.gcdEqOne 3]
  | .coprime15 => [.gcdEqOne 15]
  | .coprime21 => [.gcdEqOne 21]
  | .coprime105 => [.gcdEqOne 105]
  | .coprime1155 => [.gcdEqOne 1155]
  | .coprime15015 => [.gcdEqOne 15015]
  | .div3NotDiv5 => [.dvd 3, .notDvd 5]
  | .div5Coprime3 => [.gcdEqOne 3, .dvd 5]
  | .div3Div5Div17 => [.dvd 3, .dvd 5, .dvd 17]
  | .coprime15Mod9OneOrSeven => [.gcdEqOne 15, .modOr 9 1 7]
  | .coprime15Mod27FourOrTwentyTwo => [.gcdEqOne 15, .modOr 27 4 22]
  | .div5Coprime3Mod9OneOrSeven => [.gcdEqOne 3, .dvd 5, .modOr 9 1 7]
  | .omegaEq7 => [.omegaEq 7]

def verifyPureTheorem (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) : MetaM (Name × TheoremVal) := do
  let env ← getEnv
  let some ci := env.find? declName
    | throwError "Bound verification failed for {declName}: declaration not found in Lean.Environment"
  let .thmInfo val := ci
    | throwError "Bound verification failed for {declName}: expected ConstantInfo.thmInfo"
  let modName ←
    match env.getModuleIdxFor? declName with
    | some modIdx => pure env.header.moduleNames[modIdx.toNat]!
    | none =>
      if env.mainModule != .anonymous then
        pure env.mainModule
      else
        throwError "Bound verification failed for {declName}: could not resolve defining module"
  match auditedRecords.get? declName.toString with
  | some rec =>
    if !rec.pureKernel || rec.usesSorry || rec.usesOfReduceBool || !rec.customAxioms.isEmpty then
      throwError "Bound verification failed for {declName} ({modName}): non-pure-kernel axioms {rec.axioms.toList}"
  | none =>
    let (axNames, usesSorry, usesReduceBool, custom) ← collectDeclAxioms declName
    if usesSorry || usesReduceBool || !custom.isEmpty then
      throwError "Bound verification failed for {declName} ({modName}): non-pure-kernel axioms {axNames.toList}"
  return (modName, val)

def extractNatExprAux : Nat → Expr → MetaM (Option Nat)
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

def extractNatExpr (e : Expr) : MetaM (Option Nat) :=
  extractNatExprAux 16 e

private def isIsQuasiperfectOn (ty : Expr) (nFVar : Expr) : Bool :=
  let ty := ty.consumeMData
  ty.isAppOfArity isQuasiperfectName 1 && (ty.getArg! 0).consumeMData == nFVar

private def matchDvdOn (ty : Expr) (nFVar : Expr) (k : Nat) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Dvd.dvd 4 then
    if (ty.getArg! 3).consumeMData == nFVar then
      return (← extractNatExpr (ty.getArg! 2)) == some k
  return false

private def matchNotDvdOn (ty : Expr) (nFVar : Expr) (k : Nat) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Not 1 then
    matchDvdOn (ty.getArg! 0) nFVar k
  else
    match ty with
    | .forallE _ dom body _ =>
      if body.consumeMData.isConstOf ``False then
        matchDvdOn dom nFVar k
      else
        return false
    | _ => return false

private def matchGcdEqOneOn (ty : Expr) (nFVar : Expr) (k : Nat) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Eq 3 then
    let lhs := (ty.getArg! 1).consumeMData
    let rhs := (ty.getArg! 2).consumeMData
    if lhs.isAppOfArity ``Nat.gcd 2 && (lhs.getArg! 0).consumeMData == nFVar then
      return (← extractNatExpr (lhs.getArg! 1)) == some k && (← extractNatExpr rhs) == some 1
  return false

private def matchModEqOn (ty : Expr) (nFVar : Expr) (m r : Nat) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Eq 3 then
    let lhs := (ty.getArg! 1).consumeMData
    let rhs := (ty.getArg! 2).consumeMData
    let modMatches ←
      if lhs.isAppOfArity ``HMod.hMod 6 && (lhs.getArg! 4).consumeMData == nFVar then
        pure ((← extractNatExpr (lhs.getArg! 5)) == some m)
      else if lhs.isAppOfArity ``Mod.mod 4 && (lhs.getArg! 2).consumeMData == nFVar then
        pure ((← extractNatExpr (lhs.getArg! 3)) == some m)
      else if lhs.isAppOfArity ``Nat.mod 2 && (lhs.getArg! 0).consumeMData == nFVar then
        pure ((← extractNatExpr (lhs.getArg! 1)) == some m)
      else
        pure false
    if modMatches then
      return (← extractNatExpr rhs) == some r
  return false

private def matchModOrOn (ty : Expr) (nFVar : Expr) (m r1 r2 : Nat) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Or 2 then
    let a := ty.getArg! 0
    let b := ty.getArg! 1
    if (← matchModEqOn a nFVar m r1) && (← matchModEqOn b nFVar m r2) then
      return true
    if (← matchModEqOn a nFVar m r2) && (← matchModEqOn b nFVar m r1) then
      return true
  return false

private def matchOmegaEqOn (ty : Expr) (nFVar : Expr) (k : Nat) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Eq 3 then
    let lhs := (ty.getArg! 1).consumeMData
    let rhs := (ty.getArg! 2).consumeMData
    if lhs.isAppOfArity `Finset.card 2 then
      let inner := (lhs.getArg! 1).consumeMData
      if inner.isAppOfArity `Nat.primeFactors 1 && (inner.getArg! 0).consumeMData == nFVar then
        return (← extractNatExpr rhs) == some k
  return false

private def matchBranchPred (ty : Expr) (nFVar : Expr) : BranchPred → MetaM Bool
  | .dvd k => matchDvdOn ty nFVar k
  | .notDvd k => matchNotDvdOn ty nFVar k
  | .gcdEqOne k => matchGcdEqOneOn ty nFVar k
  | .modOr m r1 r2 => matchModOrOn ty nFVar m r1 r2
  | .omegaEq k => matchOmegaEqOn ty nFVar k

/-- Strictly verifies that `fvars` consists of:
    1. Exactly one `(N : ℕ)` binder,
    2. Exactly one `(h_qpn : IsQuasiperfect N)` bound to that exact `N`, and
    3. A 1-to-1 match for every predicate in `branch.expectedPreds` bound to `N`,
       with zero extraneous or contradictory hypotheses. -/
def verifyBinders (declName : Name) (fvars : Array Expr) (branch : BranchKind) :
    MetaM Expr := do
  let mut natVars : Array Expr := #[]
  for fv in fvars do
    let ty := (← Meta.inferType fv).consumeMData
    if ty.isConstOf ``Nat then
      natVars := natVars.push fv
  if natVars.size != 1 then
    throwError "Bound verification failed for {declName}: expected exactly 1 Nat binder `N`, found {natVars.size}"
  let nFVar := natVars[0]!

  let mut qpnVars : Array Expr := #[]
  let mut extraFVars : Array Expr := #[]
  for fv in fvars do
    if fv != nFVar then
      let ty := (← Meta.inferType fv).consumeMData
      if isIsQuasiperfectOn ty nFVar then
        qpnVars := qpnVars.push fv
      else
        extraFVars := extraFVars.push fv
  if qpnVars.size != 1 then
    throwError "Bound verification failed for {declName}: expected exactly 1 `IsQuasiperfect N` hypothesis on `N`, found {qpnVars.size}"

  let expected := branch.expectedPreds.toArray
  if extraFVars.size != expected.size then
    throwError "Bound verification failed for {declName}: expected {expected.size} branch hypothesis(es) for {repr branch}, found {extraFVars.size}"

  let mut used : Array Bool := Array.replicate expected.size false
  for fv in extraFVars do
    let ty := (← Meta.inferType fv).consumeMData
    let mut matched := false
    for idx in [:expected.size] do
      if !matched && !used[idx]! then
        if ← matchBranchPred ty nFVar expected[idx]! then
          used := used.set! idx true
          matched := true
    if !matched then
      throwError "Bound verification failed for {declName}: disallowed or mismatched hypothesis `{ty}` for branch {repr branch}"
  return nFVar

def verifyLeLowerBound (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) (expectedRhsConst? : Option Name)
    (branch : BranchKind := .unconditional)
    (includeLog10 : Bool := false) : MetaM VerifiedNatBound := do
  let (modName, val) ← verifyPureTheorem auditedRecords declName
  let boundVal ← Meta.forallTelescopeReducing val.type fun fvars body => do
    let nFVar ← verifyBinders declName fvars branch
    let body := body.consumeMData
    if !body.isAppOfArity ``LE.le 4 then
      throwError "Bound verification failed for {declName}: expected conclusion of shape `c ≤ rhs`, got {body}"
    let lhs := body.getArg! 2
    let rhs := (body.getArg! 3).consumeMData
    match expectedRhsConst? with
    | some expectedConst =>
      if !rhs.getUsedConstants.contains expectedConst then
        throwError "Bound verification failed for {declName}: RHS {rhs} does not reference expected constant {expectedConst}"
      if !rhs.containsFVar nFVar.fvarId! then
        throwError "Bound verification failed for {declName}: RHS {rhs} does not reference bound variable N"
    | none =>
      if rhs != nFVar then
        throwError "Bound verification failed for {declName}: expected RHS to be exact bound variable N, got {rhs}"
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

def verifyLeUpperBound (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) (expectedLhsConst : Name)
    (branch : BranchKind := .unconditional) : MetaM VerifiedNatBound := do
  let (modName, val) ← verifyPureTheorem auditedRecords declName
  let boundVal ← Meta.forallTelescopeReducing val.type fun fvars body => do
    let nFVar ← verifyBinders declName fvars branch
    let body := body.consumeMData
    if !body.isAppOfArity ``LE.le 4 then
      throwError "Bound verification failed for {declName}: expected conclusion of shape `lhs ≤ c`, got {body}"
    let lhs := (body.getArg! 2).consumeMData
    let rhs := body.getArg! 3
    if !lhs.getUsedConstants.contains expectedLhsConst then
      throwError "Bound verification failed for {declName}: LHS {lhs} does not reference expected constant {expectedLhsConst}"
    if !lhs.containsFVar nFVar.fvarId! then
      throwError "Bound verification failed for {declName}: LHS {lhs} does not reference bound variable N"
    let some n ← extractNatExpr rhs
      | throwError "Bound verification failed for {declName}: could not extract Nat literal from RHS {rhs}"
    return n
  return {
    theoremName := declName
    moduleName := modName
    pureKernel := true
    value := boundVal
  }

def verifyExistsPrimeFactorGeBound (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) (branch : BranchKind := .unconditional) : MetaM VerifiedNatBound := do
  let (modName, val) ← verifyPureTheorem auditedRecords declName
  let boundVal ← Meta.forallTelescopeReducing val.type fun fvars body => do
    let nFVar ← verifyBinders declName fvars branch
    let body := body.consumeMData
    if !body.isAppOfArity ``Exists 2 then
      throwError "Bound verification failed for {declName}: expected existential conclusion `∃ q ∈ ..., c ≤ q`, got {body}"
    let pred := body.getArg! 1
    Meta.lambdaTelescope pred fun qVars inner => do
      if qVars.size != 1 then
        throwError "Bound verification failed for {declName}: expected single existential witness `q`"
      let qFVar := qVars[0]!
      let inner := inner.consumeMData
      let (memExpr, ineqExpr) ←
        if inner.isAppOfArity ``And 2 then
          pure ((inner.getArg! 0).consumeMData, (inner.getArg! 1).consumeMData)
        else if inner.isAppOfArity ``Exists 2 then
          let memProp := (inner.getArg! 0).consumeMData
          let ineq ← Meta.lambdaTelescope (inner.getArg! 1) fun _ body2 => pure body2.consumeMData
          pure (memProp, ineq)
        else
          throwError "Bound verification failed for {declName}: expected conjunction inside Exists, got {inner}"
      if !memExpr.containsFVar qFVar.fvarId! || !memExpr.containsFVar nFVar.fvarId! then
        throwError "Bound verification failed for {declName}: membership predicate {memExpr} must reference both witness q and N"
      if !ineqExpr.isAppOfArity ``LE.le 4 then
        throwError "Bound verification failed for {declName}: expected `c ≤ q` inside Exists, got {ineqExpr}"
      let lhs := ineqExpr.getArg! 2
      let rhs := (ineqExpr.getArg! 3).consumeMData
      if rhs != qFVar then
        throwError "Bound verification failed for {declName}: expected RHS of `c ≤ q` to be exact existential witness q"
      let some n ← extractNatExpr lhs
        | throwError "Bound verification failed for {declName}: could not extract Nat literal from LHS {lhs}"
      return n
  return {
    theoremName := declName
    moduleName := modName
    pureKernel := true
    value := boundVal
  }

def verifyTheoremShape (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) (expectedConst : Name) :
    MetaM VerifiedTheoremRef := do
  let (modName, val) ← verifyPureTheorem auditedRecords declName
  Meta.forallTelescopeReducing val.type fun fvars body => do
    let mut hasQpnHyp := false
    for fv in fvars do
      let ty ← Meta.inferType fv
      if ty.getUsedConstants.contains isQuasiperfectName then
        hasQpnHyp := true
    let bodyHasQpn := body.getUsedConstants.contains isQuasiperfectName
    if !hasQpnHyp && !bodyHasQpn then
      throwError "Bound verification failed for {declName}: theorem does not reference IsQuasiperfect"
    if !body.getUsedConstants.contains expectedConst then
      throwError "Bound verification failed for {declName}: conclusion does not reference expected constant {expectedConst}"
  return {
    theoremName := declName
    moduleName := modName
    pureKernel := true
  }

def verifyCrossCheckedConstant (bound : VerifiedNatBound) (constName : String)
    (expectedConstVal : Nat) : MetaM VerifiedNatBound := do
  if bound.value != expectedConstVal then
    throwError "Bound verification failed for {bound.theoremName}: theorem proves {bound.value}, but {constName} is {expectedConstVal}"
  return bound

/-- Strictly verifies a pure-kernel certificate theorem of exact shape
    `∀ (N : ℕ), N ≤ B → ¬ IsQuasiperfect N` (equivalently concluding `False`
    under exact binders `(N : ℕ)`, `(h_le : N ≤ B)`, `(h_qpn : IsQuasiperfect N)`
    with matching `N` `fvar` identity and zero extra hypotheses). -/
def verifyBoundCert (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) : MetaM (VerifiedNatBound × Nat) := do
  let (modName, val) ← verifyPureTheorem auditedRecords declName
  let boundVal ← Meta.forallTelescopeReducing val.type fun fvars body => do
    let body := body.consumeMData
    if !body.isConstOf ``False then
      throwError "Bound certificate verification failed for {declName}: expected conclusion `False` (from `¬ IsQuasiperfect N`), got `{body}`"
    if fvars.size != 3 then
      throwError "Bound certificate verification failed for {declName}: expected exactly 3 binders `(N : ℕ)`, `(h_le : N ≤ B)`, `(h_qpn : IsQuasiperfect N)`, got {fvars.size}"
    let mut natVars : Array Expr := #[]
    for fv in fvars do
      let ty := (← Meta.inferType fv).consumeMData
      if ty.isConstOf ``Nat then
        natVars := natVars.push fv
    if natVars.size != 1 then
      throwError "Bound certificate verification failed for {declName}: expected exactly 1 Nat binder `N`, found {natVars.size}"
    let nFVar := natVars[0]!
    let mut hasQpn := false
    let mut extracted : Option Nat := none
    for fv in fvars do
      if fv != nFVar then
        let ty := (← Meta.inferType fv).consumeMData
        if isIsQuasiperfectOn ty nFVar then
          hasQpn := true
        else if ty.isAppOfArity ``LE.le 4 && (ty.getArg! 2).consumeMData == nFVar then
          if let some n ← extractNatExpr (ty.getArg! 3) then
            extracted := some n
        else
          throwError "Bound certificate verification failed for {declName}: unexpected or mismatched hypothesis `{ty}`"
    if !hasQpn then
      throwError "Bound certificate verification failed for {declName}: missing `IsQuasiperfect N` hypothesis bound to `N`"
    let some n := extracted
      | throwError "Bound certificate verification failed for {declName}: missing `N ≤ B` hypothesis bound to `N`"
    if n == 0 then
      throwError "Bound certificate verification failed for {declName}: certificate upper bound must be > 0"
    return n
  let recBound : VerifiedNatBound := {
    theoremName := declName
    moduleName := modName
    pureKernel := true
    value := boundVal
    includeLog10 := true
  }
  return (recBound, log10Floor boundVal)

def verifyOptionalBoundCert (auditedRecords : Std.HashMap String TheoremRecord)
    (declName : Name) : MetaM (Option (VerifiedNatBound × Nat)) := do
  let env ← getEnv
  let some _ := env.find? declName
    | return none
  let res ← verifyBoundCert auditedRecords declName
  return some res

/-- Inspects every pure-kernel proven theorem in `QuasiperfectCerts` via
    MetaM `Expr` verification (`verifyBoundCert`), deriving milestone bounds
    solely from the verified `Nat` bound `B`. Any theorem whose short name
    claims `no_qpn_le_10_<k>` must pass `verifyBoundCert` AND match
    `log10Floor B == k` so forged or misnamed certificates fail closed. -/
def discoverVerifiedCertBounds (auditedRecords : Std.HashMap String TheoremRecord)
    (records : Array TheoremRecord) : MetaM (Array VerifiedCertMilestone) := do
  let mut discovered : Array VerifiedCertMilestone := #[]
  for r in records do
    if r.target == "QuasiperfectCerts" && r.pureKernel && r.status == "proven" then
      let declName := r.name.toName
      let shortName := (r.name.splitOn ".").getLastD r.name
      let pfx := "no_qpn_le_10_"
      if shortName.startsWith pfx then
        let (bound, verifiedLog10) ← verifyBoundCert auditedRecords declName
        let suffix := (shortName.drop pfx.length).toString
        if let some claimedK := suffix.toNat? then
          if verifiedLog10 != claimedK then
            throwError "Bound certificate verification failed for {declName}: theorem name claims 10^{claimedK}, but compiled Lean type proves N ≤ {bound.value} (log10 = {verifiedLog10})"
        discovered := discovered.push {
          theoremName := declName
          moduleName := bound.moduleName
          file := r.file
          boundValue := bound.value
          log10 := verifiedLog10
        }
      else
        let verified? ←
          try
            let res ← verifyBoundCert auditedRecords declName
            pure (some res)
          catch _ =>
            pure none
        if let some (bound, verifiedLog10) := verified? then
          discovered := discovered.push {
            theoremName := declName
            moduleName := bound.moduleName
            file := r.file
            boundValue := bound.value
            log10 := verifiedLog10
          }
  return discovered.qsort (fun a b => a.boundValue < b.boundValue)

end Search.ExportManifest
