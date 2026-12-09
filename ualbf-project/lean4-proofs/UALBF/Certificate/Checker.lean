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

/-- Smallest odd integer `≥ n`. -/
def nextOdd (n : Nat) : Nat :=
  if n % 2 == 1 then n else n + 1

/-- Product of all forced divisors in `higherDivs`. -/
def higherDivProd (hs : List (Nat × Nat)) : Nat :=
  hs.foldl (fun acc pk => acc * pk.1 ^ pk.2) 1

/-- Asymptotic abundancy numerator `∏_{(p,_) ∈ higherDivs} p`. -/
def higherDivNum (hs : List (Nat × Nat)) : Nat :=
  hs.foldl (fun acc pk => acc * pk.1) 1

/-- Asymptotic abundancy denominator `∏_{(p,_) ∈ higherDivs} (p - 1)`. -/
def higherDivDen (hs : List (Nat × Nat)) : Nat :=
  hs.foldl (fun acc pk => acc * (pk.1 - 1)) 1

/-- Product `∏_{j=0}^{k-1} (m + 2*j)^2` for distinct odd integers starting at `m`. -/
def oddSqProd (m k : Nat) : Nat :=
  match k with
  | 0 => 1
  | k' + 1 => oddSqProd m k' * ((m + 2 * k') * (m + 2 * k'))

/-- Numerator `∏_{j=0}^{k-1} (m + 2*j)` for asymptotic tail abundancy bound. -/
def oddTailNum (m k : Nat) : Nat :=
  match k with
  | 0 => 1
  | k' + 1 => oddTailNum m k' * (m + 2 * k')

/-- Denominator `∏_{j=0}^{k-1} (m + 2*j - 1)` for asymptotic tail abundancy bound. -/
def oddTailDen (m k : Nat) : Nat :=
  match k with
  | 0 => 1
  | k' + 1 => oddTailDen m k' * (m + 2 * k' - 1)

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

/-- Check whether every odd prime `q` in `[ctx.minPrime, p)` is already decided in `ctx`. -/
def allOddPrimesDecidedBelow (ctx : BranchCtx) (p : Nat) : Bool :=
  if p < ctx.minPrime then
    false
  else
    (List.range (p - ctx.minPrime)).all fun d =>
      let q := ctx.minPrime + d
      if isPrimeBool q && q % 2 == 1 then
        ctx.hasExactPrime q || ctx.hasAnyHigherPrime q || ctx.excluded.any (fun r => r == q)
      else
        true

/-- Advance `minPrime` to `p + 2` when `p` is the smallest undecided odd prime `≥ ctx.minPrime`. -/
def advanceMinPrime (ctx : BranchCtx) (p : Nat) : Nat :=
  if allOddPrimesDecidedBelow ctx p then p + 2 else ctx.minPrime

/-- Transition context for the `notDiv` branch (`¬ (p ∣ N)`). -/
def BranchCtx.withExcluded (ctx : BranchCtx) (p : Nat) : BranchCtx :=
  { ctx with
    excluded := p :: ctx.excluded
    minPrime := advanceMinPrime ctx p }

/-- Transition context for the `exact` branch (`ExactValuation p (2*e) N`). -/
def BranchCtx.withExact (ctx : BranchCtx) (p e : Nat) : BranchCtx :=
  { ctx with
    exactVals := (p, e) :: ctx.exactVals
    prefixProd := ctx.prefixProd * p ^ (2 * e)
    sigmaPrefix := ctx.sigmaPrefix * sigmaPrimePow p (2 * e)
    higherDivs := removeHigherPrime ctx.higherDivs p
    minPrime := advanceMinPrime ctx p
    fixedSuffix := none }

/-- Transition context for the `higher` branch (`p^(2*e+2) ∣ N`). -/
def BranchCtx.withHigher (ctx : BranchCtx) (p e : Nat) : BranchCtx :=
  { ctx with
    higherDivs := setHigherDiv ctx.higherDivs p (2 * e + 2)
    minPrime := advanceMinPrime ctx p }

/-- Transition context for selecting the smallest unassigned prime `p` (`p^2 ∣ N`,
    all other unassigned primes `≥ p + 2`). -/
def BranchCtx.withMinPrimeChoice (ctx : BranchCtx) (p : Nat) : BranchCtx :=
  { ctx with
    higherDivs := setHigherDiv ctx.higherDivs p 2
    minPrime := max ctx.minPrime (p + 2) }

/-- Transition context for the tail branch where all unassigned primes are `≥ newMin`. -/
def BranchCtx.withMinPrime (ctx : BranchCtx) (newMin : Nat) : BranchCtx :=
  { ctx with minPrime := max ctx.minPrime newMin }

/-- Transition context for a fixed odd suffix root `z` (`N_R = z^2`). -/
def BranchCtx.withFixedSuffix (ctx : BranchCtx) (z : Nat) : BranchCtx :=
  { ctx with fixedSuffix := some z }

/-- Exact quadratic discriminant and divisor-sum test ruling out `N = N_L * q^2`
    for any odd prime `q ≥ m` coprime to `N_L` and not excluded, with `N ≤ bound`. -/
def noSinglePrimeSquareSolution (ctx : BranchCtx) (bound m : Nat) : Bool :=
  if ctx.sigmaPrefix == 0 then
    false
  else if ctx.sigmaPrefix >= 2 * ctx.prefixProd then
    true
  else
    let a := 2 * ctx.prefixProd - ctx.sigmaPrefix
    let s := ctx.sigmaPrefix
    let disc := s * s + 4 * a * (s - 1)
    let r := Nat.sqrt disc
    if r * r != disc then
      true
    else if (s + r) % (2 * a) != 0 then
      true
    else
      let q := (s + r) / (2 * a)
      q < m ||
      ctx.prefixProd * (q * q) > bound ||
      !(isPrimeBool q && q % 2 == 1) ||
      ctx.hasExactPrime q ||
      ctx.excluded.any (fun p => p == q)

/-- Check all odd primes `p` in `[pStart, pStart + 2 * fuel)` for the 2-prime terminal rule:
    rules out both `N = N_L * p^2 * q^2` (`q ≥ p + 2`) and `N = N_L * p^4`. -/
def checkTwoPrimeLoop (ctx : BranchCtx) (bound p pMax fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if p > pMax then
      true
    else
      let okThis :=
        if isPrimeBool p && p % 2 == 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun r => r == p)) then
          let p4 := p * p * p * p
          let okP2Q2 := noSinglePrimeSquareSolution (ctx.withExact p 1) bound (p + 2)
          let okP4 :=
            ctx.prefixProd * p4 > bound ||
            ctx.sigmaPrefix * sigmaPrimePow p 4 != 2 * (ctx.prefixProd * p4) + 1
          okP2Q2 && okP4
        else
          true
      okThis && checkTwoPrimeLoop ctx bound (p + 2) pMax fuel'

/-- Check that every odd prime `p` in `[m, pMax]` not in `exactVals` or `excluded` appears in `ps`. -/
def allUnassignedPrimesPresentLoop (ps : List Nat) (ctx : BranchCtx) (p pMax fuel : Nat) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if p > pMax then
      true
    else
      let okThis :=
        if isPrimeBool p && p % 2 == 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun r => r == p)) then
          ps.any (fun p' => p' == p)
        else
          true
      okThis && allUnassignedPrimesPresentLoop ps ctx (p + 2) pMax fuel'

/-- Check that every unassigned odd prime `p ∈ [m, pMax]` appears in `ps`. -/
def allUnassignedPrimesPresent (ps : List Nat) (ctx : BranchCtx) (m pMax : Nat) : Bool :=
  if pMax < m then
    true
  else
    allUnassignedPrimesPresentLoop ps ctx m pMax ((pMax - m) / 2 + 1)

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
  | .abundancyOverflow =>
    ctx.sigmaPrefix > 2 * ctx.prefixProd + 1
  | .abundancyTailBound kMax =>
    let m := nextOdd ctx.minPrime
    m >= 3 &&
    ctx.forcedDiv * oddSqProd m (kMax + 1) > bound &&
    let aNum := ctx.sigmaPrefix * higherDivNum ctx.higherDivs * oddTailNum m kMax
    let aDen := ctx.prefixProd * higherDivDen ctx.higherDivs * oddTailDen m kMax
    aNum <= 2 * aDen
  | .singlePrimeQuadratic =>
    let m := nextOdd ctx.minPrime
    ctx.higherDivs.isEmpty &&
    m >= 3 &&
    ctx.prefixProd * (m * m * m * m) > bound &&
    ctx.sigmaPrefix != 2 * ctx.prefixProd + 1 &&
    noSinglePrimeSquareSolution ctx bound m
  | .twoPrimeTerminal pMax =>
    let m := nextOdd ctx.minPrime
    let pNext := pMax + 1
    ctx.higherDivs.isEmpty &&
    m >= 3 &&
    ctx.prefixProd * (m * m * m * m * m * m) > bound &&
    ctx.prefixProd * (pNext * pNext * pNext * pNext) > bound &&
    ctx.sigmaPrefix != 2 * ctx.prefixProd + 1 &&
    noSinglePrimeSquareSolution ctx bound m &&
    (if pMax < m then true else checkTwoPrimeLoop ctx bound m pMax ((pMax - m) / 2 + 1))
  | .unsound _ => false

/-- Check that every admissible suffix root `z ≤ zMax` appears in `zs`. -/
def allAdmissiblePresent (zs : List Nat) (ctx : BranchCtx) (zMax : Nat) : Bool :=
  (List.range (zMax + 1)).all fun z =>
    if isAdmissibleSuffixRoot ctx z then
      zs.any (fun z' => z' == z)
    else
      true

/-- Total recursive proof-tree checker. Monolithic verification unconditionally
    rejects `.shardRef` leaves. -/
def checkNode (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match tree with
  | .leaf reason => checkLeaf reason ctx bound
  | .shardRef _ => false
  | .splitPrimePower p e notDiv exact higher =>
    if !(isPrimeBool p && p % 2 == 1 && e >= 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
      false
    else if ctx.hasHigherDiv p (2 * e) then
      checkNode exact (ctx.withExact p e) bound &&
      checkNode higher (ctx.withHigher p e) bound
    else if e == 1 then
      if ctx.hasAnyHigherPrime p then
        false
      else
        checkNode notDiv (ctx.withExcluded p) bound &&
        checkNode exact (ctx.withExact p 1) bound &&
        checkNode higher (ctx.withHigher p 1) bound
    else
      false
  | .splitMinPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    if !(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && ctx.prefixProd > 0 && m >= 3) then
      false
    else
      checkNode noMore (ctx.withFixedSuffix 1) bound &&
      allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
      checkMinPrimeChildren children ctx bound m pMax &&
      checkNode tail (ctx.withMinPrime (pMax + 1)) bound
  | .splitBipartition zMax children =>
    if ctx.prefixProd == 0 then
      false
    else
      (zMax + 1) * (zMax + 1) > bound / ctx.prefixProd &&
      allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
      checkChildren children ctx bound
where
  checkMinPrimeChildren : List (Nat × CertTree) → BranchCtx → Nat → Nat → Nat → Bool
    | [], _, _, _, _ => true
    | (p, child) :: rest, ctx, bound, m, pMax =>
      isPrimeBool p &&
      p % 2 == 1 &&
      m <= p &&
      p <= pMax &&
      !ctx.hasExactPrime p &&
      !(ctx.excluded.any (fun q => q == p)) &&
      checkNode child (ctx.withMinPrimeChoice p) bound &&
      checkMinPrimeChildren rest ctx bound m pMax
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
    | .abundancyOverflow =>
      Except.error s!"{path}: abundancy_overflow failed (σ(N_L)={ctx.sigmaPrefix} does not exceed 2*N_L+1={2 * ctx.prefixProd + 1})"
    | .abundancyTailBound kMax =>
      Except.error s!"{path}: abundancy_tail_bound(k_max={kMax}) failed at min_prime={ctx.minPrime}, forced_div={ctx.forcedDiv}, bound={bound}"
    | .singlePrimeQuadratic =>
      Except.error s!"{path}: single_prime_quadratic failed at N_L={ctx.prefixProd}, min_prime={ctx.minPrime}, bound={bound}"
    | .twoPrimeTerminal pMax =>
      Except.error s!"{path}: two_prime_terminal(p_max={pMax}) failed at N_L={ctx.prefixProd}, min_prime={ctx.minPrime}, bound={bound}"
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
  | .shardRef shardId =>
    Except.error s!"{path}: shard_ref '{shardId}' is not permitted in monolithic proof-tree verification"
  | .splitPrimePower p e notDiv exact higher =>
    let here := s!"{path} -> splitPrimePower(p={p},e={e})"
    if !(isPrimeBool p && p % 2 == 1 && e >= 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
      Except.error s!"{here}: invalid prime-power split parameters"
    else if ctx.hasHigherDiv p (2 * e) then do
      checkNodeDetailed exact (ctx.withExact p e) bound (here ++ ".exact")
      checkNodeDetailed higher (ctx.withHigher p e) bound (here ++ ".higher")
    else if e == 1 then
      if ctx.hasAnyHigherPrime p then
        Except.error s!"{here}: prime {p} already has a higher divisibility constraint"
      else do
        checkNodeDetailed notDiv (ctx.withExcluded p) bound (here ++ ".not_div")
        checkNodeDetailed exact (ctx.withExact p 1) bound (here ++ ".exact")
        checkNodeDetailed higher (ctx.withHigher p 1) bound (here ++ ".higher")
    else
      Except.error s!"{here}: missing prior divisibility constraint {p}^{2 * e} | N"
  | .splitMinPrime pMax noMore children tail =>
    let here := s!"{path} -> splitMinPrime(p_max={pMax},min={ctx.minPrime})"
    let m := nextOdd ctx.minPrime
    if !(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && ctx.prefixProd > 0 && m >= 3) then
      Except.error s!"{here}: invalid splitMinPrime branch context"
    else if !(allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax) then
      Except.error s!"{here}: missing required unassigned odd prime child in [{m}, {pMax}]"
    else do
      checkNodeDetailed noMore (ctx.withFixedSuffix 1) bound (here ++ ".no_more")
      checkMinPrimeChildrenDetailed children ctx bound m pMax here
      checkNodeDetailed tail (ctx.withMinPrime (pMax + 1)) bound (here ++ ".tail")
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
  checkMinPrimeChildrenDetailed :
      List (Nat × CertTree) → BranchCtx → Nat → Nat → Nat → String → Except String Unit
    | [], _, _, _, _, _ => Except.ok ()
    | (p, child) :: rest, ctx, bound, m, pMax, here =>
      if !(isPrimeBool p && p % 2 == 1 && m <= p && p <= pMax && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
        Except.error s!"{here}[p={p}]: invalid min-prime child parameter"
      else do
        checkNodeDetailed child (ctx.withMinPrimeChoice p) bound s!"{here}[p={p}]"
        checkMinPrimeChildrenDetailed rest ctx bound m pMax here
  checkChildrenDetailed : List (Nat × CertTree) → BranchCtx → Nat → String → Except String Unit
    | [], _, _, _ => Except.ok ()
    | (z, child) :: rest, ctx, bound, here => do
      checkNodeDetailed child (ctx.withFixedSuffix z) bound s!"{here}[z={z}]"
      checkChildrenDetailed rest ctx bound here

/-- Top-level diagnostic checker. -/
def checkCertDetailed (tree : CertTree) (bound : Nat) : Except String Unit :=
  checkNodeDetailed tree BranchCtx.root bound "root"

/-! ## Sharded Proof-Tree Composition Checkers -/

/-- Look up a shard specification by `shardId`. -/
def findShardSpec (specs : List ShardSpec) (shardId : String) : Option ShardSpec :=
  specs.find? (fun s => s.shardId == shardId)

/-- Total recursive skeleton checker accepting `.shardRef shardId` leaves whose
    expected `BranchCtx` in `specs` matches the current branch context. -/
def checkSkeletonNode (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : List ShardSpec) : Bool :=
  match tree with
  | .leaf reason => checkLeaf reason ctx bound
  | .shardRef shardId =>
    match findShardSpec specs shardId with
    | some spec => spec.expectedCtx == ctx
    | none => false
  | .splitPrimePower p e notDiv exact higher =>
    if !(isPrimeBool p && p % 2 == 1 && e >= 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
      false
    else if ctx.hasHigherDiv p (2 * e) then
      checkSkeletonNode exact (ctx.withExact p e) bound specs &&
      checkSkeletonNode higher (ctx.withHigher p e) bound specs
    else if e == 1 then
      if ctx.hasAnyHigherPrime p then
        false
      else
        checkSkeletonNode notDiv (ctx.withExcluded p) bound specs &&
        checkSkeletonNode exact (ctx.withExact p 1) bound specs &&
        checkSkeletonNode higher (ctx.withHigher p 1) bound specs
    else
      false
  | .splitMinPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    if !(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && ctx.prefixProd > 0 && m >= 3) then
      false
    else
      checkSkeletonNode noMore (ctx.withFixedSuffix 1) bound specs &&
      allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
      checkMinPrimeChildren children ctx bound specs m pMax &&
      checkSkeletonNode tail (ctx.withMinPrime (pMax + 1)) bound specs
  | .splitBipartition zMax children =>
    if ctx.prefixProd == 0 then
      false
    else
      (zMax + 1) * (zMax + 1) > bound / ctx.prefixProd &&
      allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
      checkChildren children ctx bound specs
where
  checkMinPrimeChildren :
      List (Nat × CertTree) → BranchCtx → Nat → List ShardSpec → Nat → Nat → Bool
    | [], _, _, _, _, _ => true
    | (p, child) :: rest, ctx, bound, specs, m, pMax =>
      isPrimeBool p &&
      p % 2 == 1 &&
      m <= p &&
      p <= pMax &&
      !ctx.hasExactPrime p &&
      !(ctx.excluded.any (fun q => q == p)) &&
      checkSkeletonNode child (ctx.withMinPrimeChoice p) bound specs &&
      checkMinPrimeChildren rest ctx bound specs m pMax
  checkChildren : List (Nat × CertTree) → BranchCtx → Nat → List ShardSpec → Bool
    | [], _, _, _ => true
    | (z, child) :: rest, ctx, bound, specs =>
      checkSkeletonNode child (ctx.withFixedSuffix z) bound specs &&
      checkChildren rest ctx bound specs

/-- Verify a single shard tree under its expected `BranchCtx` (rejects nested `.shardRef`). -/
def checkShardTree (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  checkNode tree ctx bound

/-- Top-level total boolean checker for a sharded proof-tree certificate bundle. -/
def checkShardedCert (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree) : Bool :=
  checkSkeletonNode root BranchCtx.root bound specs &&
  specs.all fun spec =>
    match shards spec.shardId with
    | some shardTree => checkShardTree shardTree spec.expectedCtx bound
    | none => false

/-- Diagnostic skeleton checker returning the exact failing node path on rejection. -/
def checkSkeletonNodeDetailed (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : List ShardSpec) (path : String) : Except String Unit :=
  match tree with
  | .leaf reason => checkLeafDetailed reason ctx bound path
  | .shardRef shardId =>
    match findShardSpec specs shardId with
    | none =>
      Except.error s!"{path}: shard_ref '{shardId}' not found in bundle manifest"
    | some spec =>
      if spec.expectedCtx == ctx then
        Except.ok ()
      else
        Except.error s!"{path}: shard_ref '{shardId}' expected_ctx mismatch"
  | .splitPrimePower p e notDiv exact higher =>
    let here := s!"{path} -> splitPrimePower(p={p},e={e})"
    if !(isPrimeBool p && p % 2 == 1 && e >= 1 && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
      Except.error s!"{here}: invalid prime-power split parameters"
    else if ctx.hasHigherDiv p (2 * e) then do
      checkSkeletonNodeDetailed exact (ctx.withExact p e) bound specs (here ++ ".exact")
      checkSkeletonNodeDetailed higher (ctx.withHigher p e) bound specs (here ++ ".higher")
    else if e == 1 then
      if ctx.hasAnyHigherPrime p then
        Except.error s!"{here}: prime {p} already has a higher divisibility constraint"
      else do
        checkSkeletonNodeDetailed notDiv (ctx.withExcluded p) bound specs (here ++ ".not_div")
        checkSkeletonNodeDetailed exact (ctx.withExact p 1) bound specs (here ++ ".exact")
        checkSkeletonNodeDetailed higher (ctx.withHigher p 1) bound specs (here ++ ".higher")
    else
      Except.error s!"{here}: missing prior divisibility constraint {p}^{2 * e} | N"
  | .splitMinPrime pMax noMore children tail =>
    let here := s!"{path} -> splitMinPrime(p_max={pMax},min={ctx.minPrime})"
    let m := nextOdd ctx.minPrime
    if !(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && ctx.prefixProd > 0 && m >= 3) then
      Except.error s!"{here}: invalid splitMinPrime branch context"
    else if !(allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax) then
      Except.error s!"{here}: missing required unassigned odd prime child in [{m}, {pMax}]"
    else do
      checkSkeletonNodeDetailed noMore (ctx.withFixedSuffix 1) bound specs (here ++ ".no_more")
      checkMinPrimeChildrenDetailed children ctx bound specs m pMax here
      checkSkeletonNodeDetailed tail (ctx.withMinPrime (pMax + 1)) bound specs (here ++ ".tail")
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
        checkChildrenDetailed children ctx bound specs here
where
  checkMinPrimeChildrenDetailed :
      List (Nat × CertTree) → BranchCtx → Nat → List ShardSpec → Nat → Nat → String →
        Except String Unit
    | [], _, _, _, _, _, _ => Except.ok ()
    | (p, child) :: rest, ctx, bound, specs, m, pMax, here =>
      if !(isPrimeBool p && p % 2 == 1 && m <= p && p <= pMax && !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => q == p))) then
        Except.error s!"{here}[p={p}]: invalid min-prime child parameter"
      else do
        checkSkeletonNodeDetailed child (ctx.withMinPrimeChoice p) bound specs s!"{here}[p={p}]"
        checkMinPrimeChildrenDetailed rest ctx bound specs m pMax here
  checkChildrenDetailed :
      List (Nat × CertTree) → BranchCtx → Nat → List ShardSpec → String → Except String Unit
    | [], _, _, _, _ => Except.ok ()
    | (z, child) :: rest, ctx, bound, specs, here => do
      checkSkeletonNodeDetailed child (ctx.withFixedSuffix z) bound specs s!"{here}[z={z}]"
      checkChildrenDetailed rest ctx bound specs here

/-- Top-level diagnostic skeleton checker. -/
def checkSkeletonDetailed (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) : Except String Unit :=
  checkSkeletonNodeDetailed root BranchCtx.root bound specs "root"

/-- Diagnostic single-shard checker. -/
def checkShardTreeDetailed (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (shardId : String) : Except String Unit :=
  checkNodeDetailed tree ctx bound s!"shard({shardId})"

end UALBF.Certificate
