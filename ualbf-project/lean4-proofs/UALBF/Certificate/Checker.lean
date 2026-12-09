import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import UALBF.Basic
import UALBF.ManifestConstants
import UALBF.Certificate.Schema

/-!
# UALBF Proof-Tree Certificate Checker

Total, executable boolean verifier `checkCert (tree : CertTree) (bound : Nat) : Bool`
together with a diagnostic path-reporting checker `checkCertDetailed`.

All arithmetic helpers (`isPrimeBool`, `sigmaPrimePow`, `sigmaNat`) are total
and computable so they can run both inside the Lean 4 kernel and as a compiled
native binary (`validator`).
-/

namespace UALBF.Certificate

/-- Trial-division primality test helper checking that no `d` in `[2, 2 + fuel)`
    divides `n`. -/
def noDivisorFrom (n d fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivisorFrom n (d + 1) fuel'

/-- Total computable primality test for `Nat`. -/
def isPrimeBool (n : Nat) : Bool :=
  if n < 2 then false
  else noDivisorFrom n 2 n

/-- Computes `σ(p^k) = 1 + p + p^2 + ... + p^k` via Horner's rule. -/
def sigmaPrimePow (p k : Nat) : Nat :=
  match k with
  | 0 => 1
  | k' + 1 => sigmaPrimePow p k' * p + 1

/-- Computes `σ(n) = ∑_{d | n} d` by summing divisors in `[1, n]`. -/
def sigmaNatAux (n d acc : Nat) : Nat :=
  match d with
  | 0 => acc
  | d' + 1 =>
    let acc' := if n % (d' + 1) == 0 then acc + (d' + 1) else acc
    sigmaNatAux n d' acc'

/-- Total computable sum-of-divisors function `σ(n)`. -/
def sigmaNat (n : Nat) : Nat :=
  sigmaNatAux n n 0

/-- Branch context maintained during top-down verification of a `CertTree`. -/
structure BranchCtx where
  /-- Exact prime-power valuations `(p, e)` meaning `p^(2*e) || N`, with
      pairwise distinct odd primes `p` and `e ≥ 1`. -/
  exactVals : List (Nat × Nat) := []
  /-- Product `N_L = ∏ p^(2*e)` over `exactVals`. -/
  prefixProd : Nat := 1
  /-- Product `σ(N_L) = ∏ σ(p^(2*e))` over `exactVals`. -/
  sigmaPrefix : Nat := 1
  /-- Odd primes known not to divide `N`. -/
  excluded : List Nat := []
  /-- Lower-bound prime-power divisibilities `(p, k)` meaning `p^k ∣ N`,
      with pairwise distinct odd primes `p` disjoint from `exactVals` and `excluded`. -/
  higherDivs : List (Nat × Nat) := []
  /-- Optional fixed odd suffix root `z` meaning `N_R = z^2` and `N = N_L * z^2`. -/
  fixedSuffix : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Initial root context for verifying all `N ≤ bound`. -/
def BranchCtx.root : BranchCtx := {}

/-- Product of all forced divisors in `higherDivs`. -/
def higherDivProd (hs : List (Nat × Nat)) : Nat :=
  hs.foldl (fun acc pk => acc * pk.1 ^ pk.2) 1

/-- Total forced divisor `N_L * ∏_{(p,k) ∈ higherDivs} p^k` guaranteed to divide `N`. -/
def BranchCtx.forcedDiv (ctx : BranchCtx) : Nat :=
  ctx.prefixProd * higherDivProd ctx.higherDivs

/-- Check if prime `p` is already assigned an exact valuation in `ctx`. -/
def BranchCtx.hasExactPrime (ctx : BranchCtx) (p : Nat) : Bool :=
  ctx.exactVals.any (fun pe => pe.1 == p)

/-- Check if `(p, e)` is in `ctx.exactVals`. -/
def BranchCtx.hasExactVal (ctx : BranchCtx) (p e : Nat) : Bool :=
  ctx.exactVals.any (fun pe => pe.1 == p && pe.2 == e)

/-- Check if `(p, k)` is in `ctx.higherDivs`. -/
def BranchCtx.hasHigherDiv (ctx : BranchCtx) (p k : Nat) : Bool :=
  ctx.higherDivs.any (fun pk => pk.1 == p && pk.2 == k)

/-- Check if prime `p` appears in `ctx.higherDivs` with any exponent. -/
def BranchCtx.hasAnyHigherPrime (ctx : BranchCtx) (p : Nat) : Bool :=
  ctx.higherDivs.any (fun pk => pk.1 == p)

/-- Check if prime `p` is guaranteed to divide `N` (either via `exactVals` or `higherDivs`). -/
def BranchCtx.primeDivides (ctx : BranchCtx) (p : Nat) : Bool :=
  ctx.hasExactPrime p || ctx.hasAnyHigherPrime p

/-- Remove any entry for prime `p` from `higherDivs`. -/
def removeHigherPrime (hs : List (Nat × Nat)) (p : Nat) : List (Nat × Nat) :=
  hs.filter (fun pk => pk.1 != p)

/-- Update `higherDivs` to record `p^k ∣ N`, replacing any prior entry for `p`. -/
def setHigherDiv (hs : List (Nat × Nat)) (p k : Nat) : List (Nat × Nat) :=
  (p, k) :: removeHigherPrime hs p

/-- Transition context for the `notDiv` branch (`¬ (p ∣ N)`). -/
def BranchCtx.withExcluded (ctx : BranchCtx) (p : Nat) : BranchCtx :=
  { ctx with excluded := p :: ctx.excluded }

/-- Transition context for the `exact` branch (`ExactValuation p (2*e) N`). -/
def BranchCtx.withExact (ctx : BranchCtx) (p e : Nat) : BranchCtx :=
  { ctx with
    exactVals := (p, e) :: ctx.exactVals
    prefixProd := ctx.prefixProd * p ^ (2 * e)
    sigmaPrefix := ctx.sigmaPrefix * sigmaPrimePow p (2 * e)
    higherDivs := removeHigherPrime ctx.higherDivs p
    fixedSuffix := none }

/-- Transition context for the `higher` branch (`p^(2*e+2) ∣ N`). -/
def BranchCtx.withHigher (ctx : BranchCtx) (p e : Nat) : BranchCtx :=
  { ctx with higherDivs := setHigherDiv ctx.higherDivs p (2 * e + 2) }

/-- Transition context for a fixed odd suffix root `z` (`N_R = z^2`). -/
def BranchCtx.withFixedSuffix (ctx : BranchCtx) (z : Nat) : BranchCtx :=
  { ctx with fixedSuffix := some z }

/-- Check whether `z` is admissible as an odd suffix root coprime to `N_L`
    and all excluded primes. -/
def isAdmissibleSuffixRoot (ctx : BranchCtx) (z : Nat) : Bool :=
  z >= 1 &&
  z % 2 == 1 &&
  ctx.exactVals.all (fun pe => z % pe.1 != 0) &&
  ctx.excluded.all (fun p => z % p != 0)

/-- Check that every odd prime `q ≤ limit` not in `ctx.excluded` is listed in `components`. -/
def allUnexcludedOddPrimesIn (limit : Nat) (excluded components : List Nat) : Bool :=
  (List.range (limit + 1)).all fun q =>
    if isPrimeBool q && q % 2 == 1 && !(excluded.any (fun p => p == q)) then
      components.any (fun c => c == q)
    else
      true

/-- List of all primes guaranteed to divide `N` in this branch (`exactVals` plus `higherDivs`). -/
def BranchCtx.assignedPrimes (ctx : BranchCtx) : List Nat :=
  ctx.exactVals.map Prod.fst ++ ctx.higherDivs.map Prod.fst

/-- Numerator `∏ p` of the partial Euler product over `ps`. -/
def eulerProdNum (ps : List Nat) : Nat :=
  ps.foldl (fun acc p => acc * p) 1

/-- Denominator `∏ (p - 1)` of the partial Euler product over `ps`. -/
def eulerProdDen (ps : List Nat) : Nat :=
  ps.foldl (fun acc p => acc * (p - 1)) 1

/-- Partition-matched Euler ceiling `(num, den)` proven for all QPNs in this branch context. -/
def BranchCtx.eulerCeilingRat (ctx : BranchCtx) : Nat × Nat :=
  if ctx.excluded.any (fun p => p == 3) && ctx.excluded.any (fun p => p == 5) then
    (UALBF.Manifest.EULER_CEILING_NUM, UALBF.Manifest.EULER_CEILING_DEN)
  else if ctx.excluded.any (fun p => p == 3) then
    (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM, UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN)
  else
    (UALBF.Manifest.EULER_CEILING_DIV_3_NUM, UALBF.Manifest.EULER_CEILING_DIV_3_DEN)

/-- Check whether a leaf refutation is valid in the given branch context and bound. -/
def checkLeaf (reason : LeafReason) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match reason with
  | .targetBound =>
    ctx.forcedDiv > bound
  | .sieveMod8 p e q =>
    ctx.hasExactVal p e &&
    isPrimeBool q &&
    q != 2 &&
    (q % 8 == 5 || q % 8 == 7) &&
    sigmaPrimePow p (2 * e) % q == 0
  | .sieveMod3 p e =>
    ctx.hasExactVal p e &&
    ctx.primeDivides 3 &&
    sigmaPrimePow p (2 * e) % 3 == 0
  | .sieveMod5 p e =>
    ctx.hasExactVal p e &&
    sigmaPrimePow p (2 * e) % 5 == 0
  | .touchardMod24 =>
    match ctx.fixedSuffix with
    | some z =>
      if z == 1 then
        ctx.sigmaPrefix % 24 != 3 && ctx.sigmaPrefix % 24 != 19
      else
        let sTotal := ctx.sigmaPrefix * sigmaNat (z * z)
        sTotal % 24 != 3 && sTotal % 24 != 19
    | none =>
      (List.range 24).all fun r =>
        let m := (ctx.sigmaPrefix * r) % 24
        m != 3 && m != 19
  | .prasadSunitha primeLimit components =>
    ctx.excluded.any (fun p => p == 3) &&
    ctx.excluded.any (fun p => p == 5) &&
    (primeLimit + 1) * (primeLimit + 1) > bound / ctx.prefixProd &&
    components.length < UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => components.any (fun c => c == pe.1)) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .eulerCeiling =>
    let ps := ctx.assignedPrimes
    let (cNum, cDen) := ctx.eulerCeilingRat
    eulerProdNum ps * cDen >= eulerProdDen ps * cNum
  | .coprime3Omega8 primeLimit components =>
    ctx.excluded.any (fun p => p == 3) &&
    (primeLimit + 1) * (primeLimit + 1) > bound / ctx.prefixProd &&
    components.length < UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => components.any (fun c => c == pe.1)) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .div3Omega7 primeLimit components =>
    ctx.primeDivides 3 &&
    (primeLimit + 1) * (primeLimit + 1) > bound / ctx.prefixProd &&
    components.length < UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => components.any (fun c => c == pe.1)) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .mod8ExpBound p e =>
    ctx.hasExactVal p e &&
    ((p % 8 == 3 && (2 * e) % 4 != 0) ||
     (p % 8 == 5 && (2 * e) % 8 != 0 && (2 * e) % 8 != 6))
  | .suffixCongruence =>
    match ctx.fixedSuffix with
    | some z =>
      ctx.sigmaPrefix > 0 &&
      (z * z * (2 * ctx.prefixProd) + 1) % ctx.sigmaPrefix != 0
    | none => false
  | .directCheck =>
    match ctx.fixedSuffix with
    | some z =>
      let nVal := ctx.prefixProd * (z * z)
      let sVal := if z == 1 then ctx.sigmaPrefix else ctx.sigmaPrefix * sigmaNat (z * z)
      sVal != 2 * nVal + 1
    | none => false
  | .unsound _ => false

/-- Check that every admissible suffix root `z ≤ zMax` appears in `zs`. -/
def allAdmissiblePresent (zs : List Nat) (ctx : BranchCtx) (zMax : Nat) : Bool :=
  (List.range (zMax + 1)).all fun z =>
    if isAdmissibleSuffixRoot ctx z then
      zs.any (fun z' => z' == z)
    else
      true

/-- Total recursive proof-tree checker. -/
def checkNode (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match tree with
  | .leaf reason => checkLeaf reason ctx bound
  | .splitPrimePower p e notDiv exact higher =>
    if !(isPrimeBool p && p % 2 == 1 && e >= 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
      false
    else if e == 1 then
      if ctx.hasAnyHigherPrime p then
        false
      else
        checkNode notDiv (ctx.withExcluded p) bound &&
        checkNode exact (ctx.withExact p 1) bound &&
        checkNode higher (ctx.withHigher p 1) bound
    else
      if !ctx.hasHigherDiv p (2 * e) then
        false
      else
        checkNode exact (ctx.withExact p e) bound &&
        checkNode higher (ctx.withHigher p e) bound
  | .splitBipartition zMax children =>
    if ctx.prefixProd == 0 then
      false
    else
      (zMax + 1) * (zMax + 1) > bound / ctx.prefixProd &&
      allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
      checkChildren children ctx bound
where
  checkChildren : List (Nat × CertTree) → BranchCtx → Nat → Bool
    | [], _, _ => true
    | (z, child) :: rest, ctx, bound =>
      checkNode child (ctx.withFixedSuffix z) bound &&
      checkChildren rest ctx bound

/-- Top-level total boolean checker for a proof-tree certificate up to `bound`. -/
def checkCert (tree : CertTree) (bound : Nat) : Bool :=
  checkNode tree BranchCtx.root bound

/-- Format an optional suffix root `z` for human-readable diagnostics. -/
def formatSuffixRoot : Option Nat → String
  | some z => s!"{z}"
  | none => "unset"

/-- Diagnostic leaf checker returning a human-readable error message on rejection. -/
def checkLeafDetailed (reason : LeafReason) (ctx : BranchCtx) (bound : Nat) (path : String) :
    Except String Unit :=
  if checkLeaf reason ctx bound then
    Except.ok ()
  else
    match reason with
    | .targetBound =>
      Except.error s!"{path}: target_bound failed (forced divisor {ctx.forcedDiv} does not exceed bound {bound})"
    | .sieveMod8 p e q =>
      Except.error s!"{path}: sieve_mod8(p={p}, e={e}, q={q}) witness invalid"
    | .sieveMod3 p e =>
      Except.error s!"{path}: sieve_mod3(p={p}, e={e}) witness invalid"
    | .sieveMod5 p e =>
      Except.error s!"{path}: sieve_mod5(p={p}, e={e}) witness invalid"
    | .touchardMod24 =>
      Except.error s!"{path}: touchard_mod24 failed (prefix divisor sum σ(N_L)={ctx.sigmaPrefix}, suffix root z={formatSuffixRoot ctx.fixedSuffix})"
    | .prasadSunitha primeLimit components =>
      Except.error s!"{path}: prasad_sunitha failed (prime limit {primeLimit}, {components.length} component(s))"
    | .eulerCeiling =>
      let ps := ctx.assignedPrimes
      let (cNum, cDen) := ctx.eulerCeilingRat
      Except.error s!"{path}: euler_ceiling failed (product {eulerProdNum ps}/{eulerProdDen ps} < ceiling {cNum}/{cDen})"
    | .coprime3Omega8 primeLimit components =>
      Except.error s!"{path}: coprime3_omega8 failed (prime limit {primeLimit}, {components.length} component(s))"
    | .div3Omega7 primeLimit components =>
      Except.error s!"{path}: div3_omega7 failed (prime limit {primeLimit}, {components.length} component(s))"
    | .mod8ExpBound p e =>
      Except.error s!"{path}: mod8_exp_bound(p={p}, e={e}) witness invalid"
    | .suffixCongruence =>
      Except.error s!"{path}: suffix_congruence failed (prefix product N_L={ctx.prefixProd}, prefix divisor sum σ(N_L)={ctx.sigmaPrefix}, suffix root z={formatSuffixRoot ctx.fixedSuffix})"
    | .directCheck =>
      Except.error s!"{path}: direct_check failed (prefix product N_L={ctx.prefixProd}, suffix root z={formatSuffixRoot ctx.fixedSuffix})"
    | .unsound r =>
      Except.error s!"{path}: rejected unsound or unproven prune rule '{r}'"

/-- Find the first admissible `z ≤ zMax` missing from `zs`, if any. -/
def firstMissingAdmissible (zs : List Nat) (ctx : BranchCtx) (zMax : Nat) : Option Nat :=
  (List.range (zMax + 1)).find? fun z =>
    isAdmissibleSuffixRoot ctx z && !(zs.any (fun z' => z' == z))

/-- Diagnostic proof-tree checker returning the exact failing node path on rejection. -/
def checkNodeDetailed (tree : CertTree) (ctx : BranchCtx) (bound : Nat) (path : String) :
    Except String Unit :=
  match tree with
  | .leaf reason => checkLeafDetailed reason ctx bound path
  | .splitPrimePower p e notDiv exact higher =>
    let here := s!"{path} -> splitPrimePower(p={p},e={e})"
    if !(isPrimeBool p && p % 2 == 1 && e >= 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
      Except.error s!"{here}: invalid prime-power split parameters"
    else if e == 1 then
      if ctx.hasAnyHigherPrime p then
        Except.error s!"{here}: prime {p} already has a higher divisibility constraint"
      else do
        checkNodeDetailed notDiv (ctx.withExcluded p) bound (here ++ ".not_div")
        checkNodeDetailed exact (ctx.withExact p 1) bound (here ++ ".exact")
        checkNodeDetailed higher (ctx.withHigher p 1) bound (here ++ ".higher")
    else
      if !ctx.hasHigherDiv p (2 * e) then
        Except.error s!"{here}: missing prior divisibility constraint {p}^{2 * e} | N"
      else do
        checkNodeDetailed exact (ctx.withExact p e) bound (here ++ ".exact")
        checkNodeDetailed higher (ctx.withHigher p e) bound (here ++ ".higher")
  | .splitBipartition zMax children =>
    let here := s!"{path} -> splitBipartition(N_L={ctx.prefixProd})"
    if ctx.prefixProd == 0 then
      Except.error s!"{here}: prefix product N_L is zero"
    else if !((zMax + 1) * (zMax + 1) > bound / ctx.prefixProd) then
      Except.error s!"{here}: z_max={zMax} too small for bound={bound} and N_L={ctx.prefixProd}"
    else
      match firstMissingAdmissible (children.map Prod.fst) ctx zMax with
      | some missingZ =>
        Except.error s!"{here}: missing required suffix child branch for z={missingZ}"
      | none =>
        checkChildrenDetailed children ctx bound here
where
  checkChildrenDetailed : List (Nat × CertTree) → BranchCtx → Nat → String → Except String Unit
    | [], _, _, _ => Except.ok ()
    | (z, child) :: rest, ctx, bound, here => do
      checkNodeDetailed child (ctx.withFixedSuffix z) bound s!"{here}[z={z}]"
      checkChildrenDetailed rest ctx bound here

/-- Top-level diagnostic checker. -/
def checkCertDetailed (tree : CertTree) (bound : Nat) : Except String Unit :=
  checkNodeDetailed tree BranchCtx.root bound "root"

end UALBF.Certificate
