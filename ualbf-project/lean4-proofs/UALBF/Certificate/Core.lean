import UALBF.ManifestConstants
import UALBF.Certificate.Schema

/-!
# UALBF Pure-Kernel Proof-Tree Certificate Core

Contains ONLY the pure Lean 4 `Init` (`Nat`/`Bool`) executable certificate
verifier functions, with ZERO Mathlib imports. All hot-path functions use
direct `Nat` comparisons (`Nat.beq`, `Nat.ble`, `Nat.blt`), `cond` (avoiding
`ite`/`Decidable` typeclass overhead), and binary-tree divisor checks
(`noDivRange`) modeled on `UALBF.QPN.HagisCohenCore` for fast kernel `decide`
reduction.
-/

namespace UALBF.Certificate

/-! ### Part 1: Pure-Init Kernel Primality, Square-Root, and Divisor-Sum Helpers -/

/-- Binary-tree trial-division check verifying no `d'` in `[d, d + 2^k)`
    with `d' * d' ≤ n` divides `n`. -/
def noDivRange (n : Nat) : Nat → Nat → Bool
  | 0, d =>
    cond (Nat.blt n (d * d)) true
      (!(Nat.beq (n % d) 0))
  | k + 1, d =>
    cond (Nat.blt n (d * d)) true
      (cond (noDivRange n k d)
        (noDivRange n k (d + Nat.shiftLeft 1 k))
        false)

/-- Fallback linear trial-division primality helper for `n ≥ 1026^2`. -/
def noDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel' + 1 =>
    cond (Nat.blt n (d * d)) true
      (cond (Nat.beq (n % d) 0) false
        (noDivisorFrom n (d + 1) fuel'))

/-- Total computable primality test for `Nat` using a fast binary-tree divisor
    check for `n < 1026^2` and a total fallback for larger inputs. -/
def isPrimeBool (n : Nat) : Bool :=
  cond (Nat.ble n 1) false
    (cond (Nat.beq n 2) true
      (cond (Nat.blt n (1026 * 1026))
        (noDivRange n 10 2)
        (noDivisorFrom n 2 n)))

/-- Pure-Init binary-search integer square root helper. -/
def isqrtAux (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc =>
    let bit := Nat.shiftLeft 1 k
    let cand := acc + bit
    cond (Nat.ble (cand * cand) n)
      (isqrtAux n k cand)
      (isqrtAux n k acc)

/-- Total computable integer square root `⌊√n⌋` using pure `Init` arithmetic. -/
def isqrtNat (n : Nat) : Nat :=
  let bits := Nat.log2 n / 2 + 1
  isqrtAux n bits 0

/-- Computes `σ(p^k) = 1 + p + p^2 + ... + p^k` via Horner's rule. -/
def sigmaPrimePow (p : Nat) : Nat → Nat
  | 0 => 1
  | k' + 1 => sigmaPrimePow p k' * p + 1

/-- Computes `σ(n) = ∑_{d | n} d` by summing divisors in `[1, n]`. -/
def sigmaNatAux (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | d' + 1, acc =>
    let d := d' + 1
    let acc' := cond (Nat.beq (n % d) 0) (acc + d) acc
    sigmaNatAux n d' acc'

/-- Total computable sum-of-divisors function `σ(n)`. -/
def sigmaNat (n : Nat) : Nat :=
  sigmaNatAux n n 0

/-- Smallest odd integer `≥ n`. -/
def nextOdd (n : Nat) : Nat :=
  cond (Nat.beq (n % 2) 1) n (n + 1)

/-! ### Part 2: Branch Context Arithmetic and Membership Helpers -/

/-- Product of all forced divisors in `higherDivs`. -/
def higherDivProd : List (Nat × Nat) → Nat
  | [] => 1
  | pk :: rest => pk.1 ^ pk.2 * higherDivProd rest

/-- Asymptotic abundancy numerator `∏_{(p,_) ∈ higherDivs} p`. -/
def higherDivNum : List (Nat × Nat) → Nat
  | [] => 1
  | pk :: rest => pk.1 * higherDivNum rest

/-- Asymptotic abundancy denominator `∏_{(p,_) ∈ higherDivs} (p - 1)`. -/
def higherDivDen : List (Nat × Nat) → Nat
  | [] => 1
  | pk :: rest => (pk.1 - 1) * higherDivDen rest

/-- Product `∏_{j=0}^{k-1} (m + 2*j)^2` for distinct odd integers starting at `m`. -/
def oddSqProd (m : Nat) : Nat → Nat
  | 0 => 1
  | k' + 1 =>
    let v := m + 2 * k'
    oddSqProd m k' * (v * v)

/-- Numerator `∏_{j=0}^{k-1} (m + 2*j)` for asymptotic tail abundancy bound. -/
def oddTailNum (m : Nat) : Nat → Nat
  | 0 => 1
  | k' + 1 => oddTailNum m k' * (m + 2 * k')

/-- Denominator `∏_{j=0}^{k-1} (m + 2*j - 1)` for asymptotic tail abundancy bound. -/
def oddTailDen (m : Nat) : Nat → Nat
  | 0 => 1
  | k' + 1 => oddTailDen m k' * (m + 2 * k' - 1)

/-- Total forced divisor `N_L * ∏_{(p,k) ∈ higherDivs} p^k` guaranteed to divide `N`. -/
def BranchCtx.forcedDiv (ctx : BranchCtx) : Nat :=
  ctx.prefixProd * higherDivProd ctx.higherDivs

/-- Pure-Init list membership test for `Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => cond (Nat.beq x y) true (memNat x ys)

/-- Check if prime `p` is already assigned an exact valuation in `ctx`. -/
def BranchCtx.hasExactPrime (ctx : BranchCtx) (p : Nat) : Bool :=
  ctx.exactVals.any (fun pe => Nat.beq pe.1 p)

/-- Check if `(p, e)` is in `ctx.exactVals`. -/
def BranchCtx.hasExactVal (ctx : BranchCtx) (p e : Nat) : Bool :=
  ctx.exactVals.any (fun pe => Nat.beq pe.1 p && Nat.beq pe.2 e)

/-- Check if `(p, k)` is in `ctx.higherDivs`. -/
def BranchCtx.hasHigherDiv (ctx : BranchCtx) (p k : Nat) : Bool :=
  ctx.higherDivs.any (fun pk => Nat.beq pk.1 p && Nat.beq pk.2 k)

/-- Check if prime `p` appears in `ctx.higherDivs` with any exponent. -/
def BranchCtx.hasAnyHigherPrime (ctx : BranchCtx) (p : Nat) : Bool :=
  ctx.higherDivs.any (fun pk => Nat.beq pk.1 p)

/-- Check if prime `p` is guaranteed to divide `N` (either via `exactVals` or `higherDivs`). -/
def BranchCtx.primeDivides (ctx : BranchCtx) (p : Nat) : Bool :=
  ctx.hasExactPrime p || ctx.hasAnyHigherPrime p

/-- Remove any entry for prime `p` from `higherDivs`. -/
def removeHigherPrime (hs : List (Nat × Nat)) (p : Nat) : List (Nat × Nat) :=
  hs.filter (fun pk => !(Nat.beq pk.1 p))

/-- Update `higherDivs` to record `p^k ∣ N`, replacing any prior entry for `p`. -/
def setHigherDiv (hs : List (Nat × Nat)) (p k : Nat) : List (Nat × Nat) :=
  (p, k) :: removeHigherPrime hs p

/-- Check whether every odd prime `q` in `[q0, q0 + steps)` is already decided in `ctx`. -/
def allOddPrimesDecidedLoop (ctx : BranchCtx) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, q =>
    let ok :=
      cond (isPrimeBool q && Nat.beq (q % 2) 1)
        (ctx.hasExactPrime q || ctx.hasAnyHigherPrime q || memNat q ctx.excluded)
        true
    cond ok (allOddPrimesDecidedLoop ctx steps (q + 1)) false

/-- Check whether every odd prime `q` in `[ctx.minPrime, p)` is already decided in `ctx`. -/
def allOddPrimesDecidedBelow (ctx : BranchCtx) (p : Nat) : Bool :=
  cond (Nat.blt p ctx.minPrime) false
    (allOddPrimesDecidedLoop ctx (p - ctx.minPrime) ctx.minPrime)

/-- Advance `minPrime` to `p + 2` when `p` is the smallest undecided odd prime `≥ ctx.minPrime`. -/
def advanceMinPrime (ctx : BranchCtx) (p : Nat) : Nat :=
  cond (allOddPrimesDecidedBelow ctx p) (p + 2) ctx.minPrime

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
    minPrime := cond (Nat.ble ctx.minPrime (p + 2)) (p + 2) ctx.minPrime }

/-- Transition context for the tail branch where all unassigned primes are `≥ newMin`. -/
def BranchCtx.withMinPrime (ctx : BranchCtx) (newMin : Nat) : BranchCtx :=
  { ctx with minPrime := cond (Nat.ble ctx.minPrime newMin) newMin ctx.minPrime }

/-- Transition context for a fixed odd suffix root `z` (`N_R = z^2`). -/
def BranchCtx.withFixedSuffix (ctx : BranchCtx) (z : Nat) : BranchCtx :=
  { ctx with fixedSuffix := some z }

/-! ### Part 3: Discriminant, Terminal, and Range Checks -/

/-- Pure-Init quadratic discriminant obstruction with explicit square-root witness `s`
    ruling out `N = N_L * q^2` for any odd prime `q ≥ m` coprime to `N_L` and not
    excluded, with `N ≤ bound`, without calling `isqrtNat`. -/
def noSinglePrimeSquareWithWit (ctx : BranchCtx) (bound m s : Nat) : Bool :=
  cond (Nat.beq ctx.sigmaPrefix 0) false
    (cond (Nat.ble (2 * ctx.prefixProd) ctx.sigmaPrefix) true
      (let a := 2 * ctx.prefixProd - ctx.sigmaPrefix
       let sp := ctx.sigmaPrefix
       let disc := sp * sp + 4 * a * (sp - 1)
       let s1 := s + 1
       cond (Nat.blt (s * s) disc && Nat.blt disc (s1 * s1)) true
         (cond (Nat.beq (s * s) disc)
           (cond (!(Nat.beq ((sp + s) % (2 * a)) 0)) true
             (let q := (sp + s) / (2 * a)
              Nat.blt q m ||
              Nat.blt bound (ctx.prefixProd * (q * q)) ||
              !(isPrimeBool q && Nat.beq (q % 2) 1) ||
              ctx.hasExactPrime q ||
              memNat q ctx.excluded))
           false)))

/-- Exact quadratic discriminant and divisor-sum test ruling out `N = N_L * q^2`
    for any odd prime `q ≥ m` coprime to `N_L` and not excluded, with `N ≤ bound`. -/
def noSinglePrimeSquareSolution (ctx : BranchCtx) (bound m : Nat) : Bool :=
  cond (Nat.beq ctx.sigmaPrefix 0) false
    (cond (Nat.ble (2 * ctx.prefixProd) ctx.sigmaPrefix) true
      (let a := 2 * ctx.prefixProd - ctx.sigmaPrefix
       let s := ctx.sigmaPrefix
       let disc := s * s + 4 * a * (s - 1)
       let r := isqrtNat disc
       cond (!(Nat.beq (r * r) disc)) true
         (cond (!(Nat.beq ((s + r) % (2 * a)) 0)) true
           (let q := (s + r) / (2 * a)
            Nat.blt q m ||
            Nat.blt bound (ctx.prefixProd * (q * q)) ||
            !(isPrimeBool q && Nat.beq (q % 2) 1) ||
            ctx.hasExactPrime q ||
            memNat q ctx.excluded))))

/-- Check all odd primes `p` in `[pStart, pStart + 2 * fuel)` for the 2-prime terminal rule:
    rules out both `N = N_L * p^2 * q^2` (`q ≥ p + 2`) and `N = N_L * p^4`. -/
def checkTwoPrimeLoop (ctx : BranchCtx) (bound p pMax : Nat) : Nat → Bool
  | 0 => true
  | fuel' + 1 =>
    cond (Nat.blt pMax p) true
      (let okThis :=
         cond (isPrimeBool p && Nat.beq (p % 2) 1 && !ctx.hasExactPrime p && !memNat p ctx.excluded)
           (let p2 := p * p
            let p4 := p2 * p2
            let okP2Q2 := noSinglePrimeSquareSolution (ctx.withExact p 1) bound (p + 2)
            let okP4 :=
              Nat.blt bound (ctx.prefixProd * p4) ||
              !(Nat.beq (ctx.sigmaPrefix * sigmaPrimePow p 4)
                (2 * (ctx.prefixProd * p4) + 1))
            okP2Q2 && okP4)
           true
       cond okThis (checkTwoPrimeLoop ctx bound (p + 2) pMax fuel') false)

/-- Check that every odd prime `p` in `[m, pMax]` not in `exactVals` or `excluded` appears in `ps`. -/
def allUnassignedPrimesPresentLoop (ps : List Nat) (ctx : BranchCtx) (p pMax : Nat) : Nat → Bool
  | 0 => true
  | fuel' + 1 =>
    cond (Nat.blt pMax p) true
      (let okThis :=
         cond (isPrimeBool p && Nat.beq (p % 2) 1 && !ctx.hasExactPrime p && !memNat p ctx.excluded)
           (memNat p ps)
           true
       cond okThis (allUnassignedPrimesPresentLoop ps ctx (p + 2) pMax fuel') false)

/-- Check that every unassigned odd prime `p ∈ [m, pMax]` appears in `ps`. -/
def allUnassignedPrimesPresent (ps : List Nat) (ctx : BranchCtx) (m pMax : Nat) : Bool :=
  cond (Nat.blt pMax m) true
    (allUnassignedPrimesPresentLoop ps ctx m pMax ((pMax - m) / 2 + 1))

/-- Check whether `z` is admissible as an odd suffix root coprime to `N_L`
    and all excluded primes. -/
def isAdmissibleSuffixRoot (ctx : BranchCtx) (z : Nat) : Bool :=
  Nat.ble 1 z &&
  Nat.beq (z % 2) 1 &&
  ctx.exactVals.all (fun pe => !(Nat.beq (z % pe.1) 0)) &&
  ctx.excluded.all (fun p => !(Nat.beq (z % p) 0))

/-- Check that every odd prime `q ≤ limit` not in `ctx.excluded` is listed in `components`. -/
def allUnexcludedOddPrimesLoop (excluded components : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, q =>
    let ok :=
      cond (isPrimeBool q && Nat.beq (q % 2) 1 && !memNat q excluded)
        (memNat q components)
        true
    cond ok (allUnexcludedOddPrimesLoop excluded components steps (q + 1)) false

/-- Check that every odd prime `q ≤ limit` not in `ctx.excluded` is listed in `components`. -/
def allUnexcludedOddPrimesIn (limit : Nat) (excluded components : List Nat) : Bool :=
  allUnexcludedOddPrimesLoop excluded components (limit + 1) 0

/-- List of all primes guaranteed to divide `N` in this branch (`exactVals` plus `higherDivs`). -/
def BranchCtx.assignedPrimes (ctx : BranchCtx) : List Nat :=
  ctx.exactVals.map Prod.fst ++ ctx.higherDivs.map Prod.fst

/-- Numerator `∏ p` of the partial Euler product over `ps`. -/
def eulerProdNum : List Nat → Nat
  | [] => 1
  | p :: ps => p * eulerProdNum ps

/-- Denominator `∏ (p - 1)` of the partial Euler product over `ps`. -/
def eulerProdDen : List Nat → Nat
  | [] => 1
  | p :: ps => (p - 1) * eulerProdDen ps

/-- Partition-matched Euler ceiling `(num, den)` proven for all QPNs in this branch context. -/
def BranchCtx.eulerCeilingRat (ctx : BranchCtx) : Nat × Nat :=
  cond (memNat 3 ctx.excluded && memNat 5 ctx.excluded)
    (UALBF.Manifest.EULER_CEILING_NUM, UALBF.Manifest.EULER_CEILING_DEN)
    (cond (memNat 3 ctx.excluded)
      (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM, UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN)
      (UALBF.Manifest.EULER_CEILING_DIV_3_NUM, UALBF.Manifest.EULER_CEILING_DIV_3_DEN))

/-- Check Touchard mod-24 reachability for all `r ∈ [r0, r0 + steps)`. -/
def touchardMod24Loop (sigmaPrefix : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, r =>
    let m := (sigmaPrefix * r) % 24
    cond (!(Nat.beq m 3) && !(Nat.beq m 19))
      (touchardMod24Loop sigmaPrefix steps (r + 1))
      false

/-- Shared pure-Init rational cross-multiplication check for abundancy starvation / tail bound. -/
def checkAbundancyStarvation (ctx : BranchCtx) (bound kMax : Nat) : Bool :=
  let m := nextOdd ctx.minPrime
  Nat.ble 3 m &&
  Nat.blt bound (ctx.forcedDiv * oddSqProd m (kMax + 1)) &&
  let aNum := ctx.sigmaPrefix * higherDivNum ctx.higherDivs * oddTailNum m kMax
  let aDen := ctx.prefixProd * higherDivDen ctx.higherDivs * oddTailDen m kMax
  Nat.ble aNum (2 * aDen)

/-! ### Part 4: Core Leaf, Tree, and Sharded Checkers -/

/-- Check whether a leaf refutation is valid in the given branch context and bound. -/
def checkLeaf (reason : LeafReason) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match reason with
  | .targetBound =>
    Nat.blt bound ctx.forcedDiv
  | .sieveMod8 p e q =>
    ctx.hasExactVal p e &&
    isPrimeBool q &&
    !(Nat.beq q 2) &&
    (Nat.beq (q % 8) 5 || Nat.beq (q % 8) 7) &&
    Nat.beq (sigmaPrimePow p (2 * e) % q) 0
  | .sieveMod3 p e =>
    ctx.hasExactVal p e &&
    ctx.primeDivides 3 &&
    Nat.beq (sigmaPrimePow p (2 * e) % 3) 0
  | .sieveMod5 p e =>
    ctx.hasExactVal p e &&
    Nat.beq (sigmaPrimePow p (2 * e) % 5) 0
  | .touchardMod24 =>
    match ctx.fixedSuffix with
    | some z =>
      cond (Nat.beq z 1)
        (!(Nat.beq (ctx.sigmaPrefix % 24) 3) && !(Nat.beq (ctx.sigmaPrefix % 24) 19))
        (let sTotal := ctx.sigmaPrefix * sigmaNat (z * z)
         !(Nat.beq (sTotal % 24) 3) && !(Nat.beq (sTotal % 24) 19))
    | none =>
      touchardMod24Loop ctx.sigmaPrefix 24 0
  | .prasadSunitha primeLimit components =>
    memNat 3 ctx.excluded &&
    memNat 5 ctx.excluded &&
    Nat.blt (bound / ctx.prefixProd) ((primeLimit + 1) * (primeLimit + 1)) &&
    Nat.blt components.length UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => memNat pe.1 components) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .eulerCeiling =>
    let ps := ctx.assignedPrimes
    let (cNum, cDen) := ctx.eulerCeilingRat
    Nat.ble (eulerProdDen ps * cNum) (eulerProdNum ps * cDen)
  | .coprime3Omega8 primeLimit components =>
    memNat 3 ctx.excluded &&
    Nat.blt (bound / ctx.prefixProd) ((primeLimit + 1) * (primeLimit + 1)) &&
    Nat.blt components.length UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => memNat pe.1 components) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .div3Omega7 primeLimit components =>
    ctx.primeDivides 3 &&
    Nat.blt (bound / ctx.prefixProd) ((primeLimit + 1) * (primeLimit + 1)) &&
    Nat.blt components.length UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => memNat pe.1 components) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .mod8ExpBound p e =>
    ctx.hasExactVal p e &&
    ((Nat.beq (p % 8) 3 && !(Nat.beq ((2 * e) % 4) 0)) ||
     (Nat.beq (p % 8) 5 && !(Nat.beq ((2 * e) % 8) 0) &&
      !(Nat.beq ((2 * e) % 8) 6)))
  | .suffixCongruence =>
    match ctx.fixedSuffix with
    | some z =>
      Nat.blt 0 ctx.sigmaPrefix &&
      !(Nat.beq ((z * z * (2 * ctx.prefixProd) + 1) % ctx.sigmaPrefix) 0)
    | none => false
  | .directCheck =>
    match ctx.fixedSuffix with
    | some z =>
      let nVal := ctx.prefixProd * (z * z)
      let sVal := cond (Nat.beq z 1) ctx.sigmaPrefix (ctx.sigmaPrefix * sigmaNat (z * z))
      !(Nat.beq sVal (2 * nVal + 1))
    | none => false
  | .abundancyOverflow =>
    Nat.blt (2 * ctx.prefixProd + 1) ctx.sigmaPrefix
  | .abundancyStarvation kMax =>
    checkAbundancyStarvation ctx bound kMax
  | .abundancyTailBound kMax =>
    checkAbundancyStarvation ctx bound kMax
  | .prefixSigmaCoprime d =>
    Nat.blt 1 d &&
    Nat.beq (ctx.prefixProd % d) 0 &&
    Nat.beq (ctx.sigmaPrefix % d) 0
  | .lastPrimeDiscriminant s =>
    let m := nextOdd ctx.minPrime
    let m2 := m * m
    ctx.higherDivs.isEmpty &&
    Nat.ble 3 m &&
    Nat.blt bound (ctx.prefixProd * (m2 * m2)) &&
    !(Nat.beq ctx.sigmaPrefix (2 * ctx.prefixProd + 1)) &&
    noSinglePrimeSquareWithWit ctx bound m s
  | .singlePrimeQuadratic =>
    let m := nextOdd ctx.minPrime
    let m2 := m * m
    ctx.higherDivs.isEmpty &&
    Nat.ble 3 m &&
    Nat.blt bound (ctx.prefixProd * (m2 * m2)) &&
    !(Nat.beq ctx.sigmaPrefix (2 * ctx.prefixProd + 1)) &&
    noSinglePrimeSquareSolution ctx bound m
  | .twoPrimeTerminal pMax =>
    let m := nextOdd ctx.minPrime
    let m2 := m * m
    let pNext := pMax + 1
    let pNext2 := pNext * pNext
    ctx.higherDivs.isEmpty &&
    Nat.ble 3 m &&
    Nat.blt bound (ctx.prefixProd * (m2 * m2 * m2)) &&
    Nat.blt bound (ctx.prefixProd * (pNext2 * pNext2)) &&
    !(Nat.beq ctx.sigmaPrefix (2 * ctx.prefixProd + 1)) &&
    noSinglePrimeSquareSolution ctx bound m &&
    cond (Nat.blt pMax m) true
      (checkTwoPrimeLoop ctx bound m pMax ((pMax - m) / 2 + 1))
  | .unsound _ => false

/-- Check that every admissible suffix root `z ∈ [z0, z0 + steps)` appears in `zs`. -/
def allAdmissiblePresentLoop (zs : List Nat) (ctx : BranchCtx) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, z =>
    let ok := cond (isAdmissibleSuffixRoot ctx z) (memNat z zs) true
    cond ok (allAdmissiblePresentLoop zs ctx steps (z + 1)) false

/-- Check that every admissible suffix root `z ≤ zMax` appears in `zs`. -/
def allAdmissiblePresent (zs : List Nat) (ctx : BranchCtx) (zMax : Nat) : Bool :=
  allAdmissiblePresentLoop zs ctx (zMax + 1) 0

/-- Total recursive proof-tree checker. Monolithic verification unconditionally
    rejects `.shardRef` leaves. -/
def checkNode (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match tree with
  | .leaf reason => checkLeaf reason ctx bound
  | .shardRef _ => false
  | .splitPrimePower p e notDiv exact higher =>
    cond (!(isPrimeBool p && Nat.beq (p % 2) 1 && Nat.ble 1 e &&
            !ctx.hasExactPrime p && !memNat p ctx.excluded))
      false
      (cond (ctx.hasHigherDiv p (2 * e))
        (checkNode exact (ctx.withExact p e) bound &&
         checkNode higher (ctx.withHigher p e) bound)
        (cond (Nat.beq e 1)
          (cond (ctx.hasAnyHigherPrime p) false
            (checkNode notDiv (ctx.withExcluded p) bound &&
             checkNode exact (ctx.withExact p 1) bound &&
             checkNode higher (ctx.withHigher p 1) bound))
          false))
  | .splitMinPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd && Nat.ble 3 m))
      false
      (checkNode noMore (ctx.withFixedSuffix 1) bound &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound m pMax &&
       checkNode tail (ctx.withMinPrime (pMax + 1)) bound)
  | .branchNextPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd && Nat.ble 3 m))
      false
      (checkNode noMore (ctx.withFixedSuffix 1) bound &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound m pMax &&
       checkNode tail (ctx.withMinPrime (pMax + 1)) bound)
  | .splitBipartition zMax children =>
    cond (Nat.beq ctx.prefixProd 0) false
      (Nat.blt (bound / ctx.prefixProd) ((zMax + 1) * (zMax + 1)) &&
       allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
       checkChildren children ctx bound)
where
  checkMinPrimeChildren : List (Nat × CertTree) → BranchCtx → Nat → Nat → Nat → Bool
    | [], _, _, _, _ => true
    | (p, child) :: rest, ctx, bound, m, pMax =>
      isPrimeBool p &&
      Nat.beq (p % 2) 1 &&
      Nat.ble m p &&
      Nat.ble p pMax &&
      !ctx.hasExactPrime p &&
      !memNat p ctx.excluded &&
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

/-! ### Part 5: Sharded Proof-Tree Composition Checkers -/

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
    cond (!(isPrimeBool p && Nat.beq (p % 2) 1 && Nat.ble 1 e &&
            !ctx.hasExactPrime p && !memNat p ctx.excluded))
      false
      (cond (ctx.hasHigherDiv p (2 * e))
        (checkSkeletonNode exact (ctx.withExact p e) bound specs &&
         checkSkeletonNode higher (ctx.withHigher p e) bound specs)
        (cond (Nat.beq e 1)
          (cond (ctx.hasAnyHigherPrime p) false
            (checkSkeletonNode notDiv (ctx.withExcluded p) bound specs &&
             checkSkeletonNode exact (ctx.withExact p 1) bound specs &&
             checkSkeletonNode higher (ctx.withHigher p 1) bound specs))
          false))
  | .splitMinPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd && Nat.ble 3 m))
      false
      (checkSkeletonNode noMore (ctx.withFixedSuffix 1) bound specs &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound specs m pMax &&
       checkSkeletonNode tail (ctx.withMinPrime (pMax + 1)) bound specs)
  | .branchNextPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd && Nat.ble 3 m))
      false
      (checkSkeletonNode noMore (ctx.withFixedSuffix 1) bound specs &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound specs m pMax &&
       checkSkeletonNode tail (ctx.withMinPrime (pMax + 1)) bound specs)
  | .splitBipartition zMax children =>
    cond (Nat.beq ctx.prefixProd 0) false
      (Nat.blt (bound / ctx.prefixProd) ((zMax + 1) * (zMax + 1)) &&
       allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
       checkChildren children ctx bound specs)
where
  checkMinPrimeChildren :
      List (Nat × CertTree) → BranchCtx → Nat → List ShardSpec → Nat → Nat → Bool
    | [], _, _, _, _, _ => true
    | (p, child) :: rest, ctx, bound, specs, m, pMax =>
      isPrimeBool p &&
      Nat.beq (p % 2) 1 &&
      Nat.ble m p &&
      Nat.ble p pMax &&
      !ctx.hasExactPrime p &&
      !memNat p ctx.excluded &&
      checkSkeletonNode child (ctx.withMinPrimeChoice p) bound specs &&
      checkMinPrimeChildren rest ctx bound specs m pMax
  checkChildren : List (Nat × CertTree) → BranchCtx → Nat → List ShardSpec → Bool
    | [], _, _, _ => true
    | (z, child) :: rest, ctx, bound, specs =>
      checkSkeletonNode child (ctx.withFixedSuffix z) bound specs &&
      checkChildren rest ctx bound specs

/-- Check a single shard subtree against its expected `BranchCtx` and `bound`.
    A shard subtree must be self-contained (no nested `.shardRef` leaves). -/
def checkShardTree (shard : CertTree) (expectedCtx : BranchCtx) (bound : Nat) : Bool :=
  checkNode shard expectedCtx bound

/-- Top-level compositional checker for a sharded proof-tree certificate bundle. -/
def checkShardedCert (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree) : Bool :=
  checkSkeletonNode root BranchCtx.root bound specs &&
  specs.all (fun spec =>
    match shards spec.shardId with
    | some shardTree => checkShardTree shardTree spec.expectedCtx bound
    | none => false)

end UALBF.Certificate
