import UALBF.ManifestConstants
import UALBF.Certificate.Schema

/-!
# UALBF Pure-Kernel Proof-Tree Certificate Core

Contains ONLY the pure Lean 4 `Init` (`Nat`/`Bool`) executable verifier functions
with ZERO Mathlib imports, modeled on `UALBF/QPN/HagisCohenCore.lean`.

All hot-path functions use direct `Nat` primitives (`Nat.add`, `Nat.sub`, `Nat.mul`,
`Nat.div`, `Nat.mod`, `Nat.pow`, `Nat.beq`, `Nat.ble`, `Nat.blt`, `Nat.shiftLeft`)
and `cond` (avoiding `ite`/`Decidable` typeclass overhead) with binary-tree divisor
checks for fast kernel reduction via `decide`.
-/

namespace UALBF.Certificate

/-! ### Part 1: Pure-Kernel Primality, Divisor Sum, and Integer Square Root -/

/-- Binary-tree divisor check verifying no `x ∈ [d, d + 2^k)` with `x * x ≤ n`
    divides `n`. Modeled on `UALBF.QPN.HagisCohen.noDivRange`. -/
def noDivRange (n : Nat) : Nat → Nat → Bool
  | 0, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (!(Nat.beq (Nat.mod n d) 0))
  | k + 1, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (noDivRange n k d)
        (noDivRange n k (Nat.add d (Nat.shiftLeft 1 k)))
        false)

/-- Fallback trial-division primality helper checking that no `d` in `[d0, d0 + fuel)`
    with `d * d ≤ n` divides `n`. -/
def noDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel' + 1 =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (Nat.beq (Nat.mod n d) 0) false
        (noDivisorFrom n (Nat.add d 1) fuel'))

/-- Total computable primality test for `Nat` using binary-tree divisor checks
    for `n < 1026 * 1026` and pure `Init` fallback for larger inputs. -/
def isPrimeBool (n : Nat) : Bool :=
  cond (Nat.blt n 2) false
    (cond (Nat.blt n (Nat.mul 1026 1026))
      (noDivRange n 10 2)
      (noDivisorFrom n 2 n))

/-- Computes `σ(p^k) = 1 + p + p^2 + ... + p^k` via Horner's rule. -/
def sigmaPrimePow (p : Nat) : Nat → Nat
  | 0 => 1
  | k' + 1 => Nat.add (Nat.mul (sigmaPrimePow p k') p) 1

/-- Computes `σ(n) = ∑_{d | n} d` by summing divisors in `[1, d]`. -/
def sigmaNatAux (n : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | d' + 1, acc =>
    let d := Nat.add d' 1
    let acc' := cond (Nat.beq (Nat.mod n d) 0) (Nat.add acc d) acc
    sigmaNatAux n d' acc'

/-- Total computable sum-of-divisors function `σ(n)`. -/
def sigmaNat (n : Nat) : Nat :=
  sigmaNatAux n n 0

/-- Doubling upper bound for `⌊√n⌋`: finds `(hi, steps)` with `n < hi * hi`
    and `hi ≤ 1 + 2^steps`. -/
def sqrtUpperAux (n : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (Nat.add n 1, n)
  | fuel + 1, hi, steps =>
    cond (Nat.blt n (Nat.mul hi hi)) (hi, steps)
      (sqrtUpperAux n fuel (Nat.mul hi 2) (Nat.add steps 1))

/-- Binary-search step for computing `⌊√n⌋` on `[lo, hi)`. -/
def natSqrtStep (n lo hi : Nat) : Nat → Nat
  | 0 => lo
  | fuel + 1 =>
    cond (Nat.ble hi (Nat.add lo 1)) lo
      (let mid := Nat.div (Nat.add lo hi) 2
       cond (Nat.ble (Nat.mul mid mid) n)
         (natSqrtStep n mid hi fuel)
         (natSqrtStep n lo mid fuel))

/-- Pure `Init` integer square root `⌊√n⌋` with `O(log n)` kernel reduction. -/
def natSqrt (n : Nat) : Nat :=
  cond (Nat.ble n 1) n
    (let p := sqrtUpperAux n 256 2 1
     natSqrtStep n 1 p.1 p.2)

/-- Smallest odd integer `≥ n`. -/
def nextOdd (n : Nat) : Nat :=
  cond (Nat.beq (Nat.mod n 2) 1) n (Nat.add n 1)

/-! ### Part 1b: Witness-Checked Primality & Multiplicative Suffix Divisor Sum -/

/-- Upper threshold below which deterministic binary-tree trial division is permitted
    without an explicit Pocklington/BLS primality certificate (`1026^2 = 1_052_676`). -/
def TRIAL_DIV_PRIME_THRESHOLD : Nat :=
  Nat.mul 1026 1026

/-- Upper threshold for suffix root `z` below which `sigmaNat (z^2)` is permitted
    without an explicit `FactorizationWitness`. -/
def TRIAL_DIV_SUFFIX_THRESHOLD : Nat :=
  1026

/-- Structurally recursive binary modular exponentiation helper.
    When `e < 2 ^ fuel`, `m > 0`, and `acc < m`, returns `(acc * b ^ e) % m`. -/
def modPowAux (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    cond (Nat.beq e 0) acc
      (let acc' := cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc
       let b' := Nat.mod (Nat.mul b b) m
       modPowAux m fuel b' (Nat.div e 2) acc')

/-- Pure-Init arbitrary-precision modular exponentiation `(b ^ e) % m`. -/
def modPow (b e m : Nat) : Nat :=
  cond (Nat.beq m 0) 0
    (modPowAux m (Nat.add (Nat.log2 e) 1) (Nat.mod b m) e (Nat.mod 1 m))

/-- Product `∏_{(p, e) ∈ fs} p ^ e`. -/
def prodPrimePows : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest => Nat.mul (Nat.pow p e) (prodPrimePows rest)

/-- Check that all exponents in `fs` are `≥ 1` and bases are strictly increasing
    (guaranteeing pairwise distinct primes). -/
def factorsStrictlyIncreasing : Nat → List (Nat × Nat) → Bool
  | _, [] => true
  | prev, (p, e) :: rest =>
    cond (Nat.blt prev p)
      (cond (Nat.ble 1 e)
        (factorsStrictlyIncreasing p rest)
        false)
      false

/-- Compute `σ(z^2) = ∏_{(p, e) ∈ fs} σ(p^(2*e))` from the prime-power factorization of `z`. -/
def sigmaSquareFromFactors : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest =>
    Nat.mul (sigmaPrimePow p (Nat.mul 2 e)) (sigmaSquareFromFactors rest)

/-- Check the BLS non-square condition for `s = r / (2*f)` and `rem = r % (2*f)`. -/
def checkBlsNoSquare (f blsS blsR : Nat) : Bool :=
  cond (Nat.beq blsS 0) true
    (cond (Nat.blt f blsR) true
      (cond (Nat.blt (Nat.mul blsR blsR) (Nat.mul 8 blsS)) true
        (let diff := Nat.sub (Nat.mul blsR blsR) (Nat.mul 8 blsS)
         let t := natSqrt diff
         !(Nat.beq (Nat.mul t t) diff))))

mutual
  /-- Verify a `PrimalityCert` recursively using pure `Init` arithmetic. -/
  def checkPrimalityCert : PrimalityCert → Bool
    | .smallPrime n => isPrimeBool n
    | .pocklington n a f r factors subCerts =>
      cond (Nat.blt 1 n)
        (cond (Nat.beq (Nat.mul f r) (Nat.sub n 1))
          (cond (Nat.blt r f)
            (cond (Nat.beq (prodPrimePows factors) f)
              (cond (Nat.beq (modPow a (Nat.sub n 1) n) 1)
                (checkPocklingtonFactors n a factors subCerts)
                false)
              false)
            false)
          false)
        false
    | .bls n a f r blsS blsR factors subCerts =>
      let twoF := Nat.mul 2 f
      let fCube := Nat.mul (Nat.mul f f) f
      cond (Nat.blt 1 n)
        (cond (Nat.beq (Nat.mul f r) (Nat.sub n 1))
          (cond (Nat.beq (Nat.mod f 2) 0)
            (cond (Nat.beq (Nat.mod r 2) 1)
              (cond (Nat.blt (Nat.sub n 1) fCube)
                (cond (Nat.beq blsS (Nat.div r twoF))
                  (cond (Nat.beq blsR (Nat.mod r twoF))
                    (cond (checkBlsNoSquare f blsS blsR)
                      (cond (Nat.beq (prodPrimePows factors) f)
                        (cond (Nat.beq (modPow a (Nat.sub n 1) n) 1)
                          (checkPocklingtonFactors n a factors subCerts)
                          false)
                        false)
                      false)
                    false)
                  false)
                false)
              false)
            false)
          false)
        false

  /-- Verify every prime factor `(q, e)` of `F` has `e ≥ 1`, a valid recursive `PrimalityCert`
      targeting `q`, and satisfies `a^((n-1)/q) % n ≠ 1` and `gcd(a^((n-1)/q) % n - 1, n) = 1`. -/
  def checkPocklingtonFactors (n a : Nat) : List (Nat × Nat) → List PrimalityCert → Bool
    | [], [] => true
    | (q, e) :: fs, c :: cs =>
      cond (Nat.ble 1 e)
        (cond (Nat.beq c.target q)
          (cond (checkPrimalityCert c)
            (let x := modPow a (Nat.div (Nat.sub n 1) q) n
             cond (!(Nat.beq x 1))
               (cond (Nat.beq (Nat.gcd (Nat.sub x 1) n) 1)
                 (checkPocklingtonFactors n a fs cs)
                 false)
               false)
            false)
          false)
        false
    | _, _ => false
end

/-- Verify that each `(p, _)` in `factors` matches its paired `PrimalityCert` in `certs`. -/
def checkPrimeFactorCerts : List (Nat × Nat) → List PrimalityCert → Bool
  | [], [] => true
  | (p, _) :: fs, c :: cs =>
    cond (Nat.beq c.target p)
      (cond (checkPrimalityCert c)
        (checkPrimeFactorCerts fs cs)
        false)
      false
  | _, _ => false

/-- Fast binary-tree trial division strictly below `TRIAL_DIV_PRIME_THRESHOLD`. -/
def isPrimeSmall (n : Nat) : Bool :=
  cond (Nat.blt n 2) false
    (cond (Nat.blt n TRIAL_DIV_PRIME_THRESHOLD)
      (noDivRange n 10 2)
      false)

/-- Witness-checked primality verifier:
    - With `some cert`: verifies `cert.target == n` and `checkPrimalityCert cert` in polylog time.
    - With `none`: permits fast binary-tree trial division ONLY for `n < 1026^2`; rejects larger `n`. -/
def isPrimeWithWitness (n : Nat) : Option PrimalityCert → Bool
  | some cert => Nat.beq cert.target n && checkPrimalityCert cert
  | none => isPrimeSmall n

/-- Verify a `FactorizationWitness` certifying the complete prime-power factorization of `w.z`. -/
def checkFactorizationWitness (w : FactorizationWitness) : Bool :=
  cond (Nat.blt 0 w.z)
    (cond (factorsStrictlyIncreasing 0 w.factors)
      (cond (Nat.beq (prodPrimePows w.factors) w.z)
        (checkPrimeFactorCerts w.factors w.primeCerts)
        false)
      false)
    false

/-- Witness-checked evaluation of `σ(z^2)`:
    - If `z == 1`: returns `some 1`.
    - If `some w`: verifies `w.z == z` and `checkFactorizationWitness w`, returning
      `some (sigmaSquareFromFactors w.factors)` via multiplicative `sigmaPrimePow`,
      or `none` (fail closed) if the witness is forged or mismatched.
    - If `none`: falls back to `sigmaNat (z^2)` ONLY when `z < TRIAL_DIV_SUFFIX_THRESHOLD`. -/
def sigmaSquareWithWitness (z : Nat) (witness : Option FactorizationWitness) : Option Nat :=
  cond (Nat.beq z 1) (some 1)
    (match witness with
     | some w =>
       cond (Nat.beq w.z z && checkFactorizationWitness w)
         (some (sigmaSquareFromFactors w.factors))
         none
     | none =>
       cond (Nat.blt z TRIAL_DIV_SUFFIX_THRESHOLD)
         (some (sigmaNat (Nat.mul z z)))
         none)

/-! ### Part 2: Pure-Kernel Branch Context & Abundancy Helpers -/

/-- Product of all forced divisors in `higherDivs`. -/
def higherDivProd (hs : List (Nat × Nat)) : Nat :=
  hs.foldl (fun acc pk => Nat.mul acc (Nat.pow pk.1 pk.2)) 1

/-- Asymptotic abundancy numerator `∏_{(p,_) ∈ higherDivs} p`. -/
def higherDivNum (hs : List (Nat × Nat)) : Nat :=
  hs.foldl (fun acc pk => Nat.mul acc pk.1) 1

/-- Asymptotic abundancy denominator `∏_{(p,_) ∈ higherDivs} (p - 1)`. -/
def higherDivDen (hs : List (Nat × Nat)) : Nat :=
  hs.foldl (fun acc pk => Nat.mul acc (Nat.sub pk.1 1)) 1

/-- Product `∏_{j=0}^{k-1} (m + 2*j)^2` for distinct odd integers starting at `m`. -/
def oddSqProd (m : Nat) : Nat → Nat
  | 0 => 1
  | k' + 1 =>
    let t := Nat.add m (Nat.mul 2 k')
    Nat.mul (oddSqProd m k') (Nat.mul t t)

/-- Numerator `∏_{j=0}^{k-1} (m + 2*j)` for asymptotic tail abundancy bound. -/
def oddTailNum (m : Nat) : Nat → Nat
  | 0 => 1
  | k' + 1 => Nat.mul (oddTailNum m k') (Nat.add m (Nat.mul 2 k'))

/-- Denominator `∏_{j=0}^{k-1} (m + 2*j - 1)` for asymptotic tail abundancy bound. -/
def oddTailDen (m : Nat) : Nat → Nat
  | 0 => 1
  | k' + 1 => Nat.mul (oddTailDen m k') (Nat.sub (Nat.add m (Nat.mul 2 k')) 1)

/-- Total forced divisor `N_L * ∏_{(p,k) ∈ higherDivs} p^k` guaranteed to divide `N`. -/
def BranchCtx.forcedDiv (ctx : BranchCtx) : Nat :=
  Nat.mul ctx.prefixProd (higherDivProd ctx.higherDivs)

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

/-- Check whether every odd prime `q` in `[ctx.minPrime, p)` is already decided in `ctx`. -/
def allOddPrimesDecidedBelow (ctx : BranchCtx) (p : Nat) : Bool :=
  cond (Nat.blt p ctx.minPrime) false
    ((List.range (Nat.sub p ctx.minPrime)).all fun d =>
      let q := Nat.add ctx.minPrime d
      cond (isPrimeBool q && Nat.beq (Nat.mod q 2) 1)
        (ctx.hasExactPrime q || ctx.hasAnyHigherPrime q || ctx.excluded.any (fun r => Nat.beq r q))
        true)

/-- Advance `minPrime` to `p + 2` when `p` is the smallest undecided odd prime `≥ ctx.minPrime`. -/
def advanceMinPrime (ctx : BranchCtx) (p : Nat) : Nat :=
  cond (allOddPrimesDecidedBelow ctx p) (Nat.add p 2) ctx.minPrime

/-- Transition context for the `notDiv` branch (`¬ (p ∣ N)`). -/
def BranchCtx.withExcluded (ctx : BranchCtx) (p : Nat) : BranchCtx :=
  { ctx with
    excluded := p :: ctx.excluded
    minPrime := advanceMinPrime ctx p }

/-- Transition context for the `exact` branch (`ExactValuation p (2*e) N`). -/
def BranchCtx.withExact (ctx : BranchCtx) (p e : Nat) : BranchCtx :=
  { ctx with
    exactVals := (p, e) :: ctx.exactVals
    prefixProd := Nat.mul ctx.prefixProd (Nat.pow p (Nat.mul 2 e))
    sigmaPrefix := Nat.mul ctx.sigmaPrefix (sigmaPrimePow p (Nat.mul 2 e))
    higherDivs := removeHigherPrime ctx.higherDivs p
    minPrime := advanceMinPrime ctx p
    fixedSuffix := none }

/-- Transition context for the `higher` branch (`p^(2*e+2) ∣ N`). -/
def BranchCtx.withHigher (ctx : BranchCtx) (p e : Nat) : BranchCtx :=
  { ctx with
    higherDivs := setHigherDiv ctx.higherDivs p (Nat.add (Nat.mul 2 e) 2)
    minPrime := advanceMinPrime ctx p }

/-- Transition context for selecting the smallest unassigned prime `p` (`p^2 ∣ N`,
    all other unassigned primes `≥ p + 2`). -/
def BranchCtx.withMinPrimeChoice (ctx : BranchCtx) (p : Nat) : BranchCtx :=
  { ctx with
    higherDivs := setHigherDiv ctx.higherDivs p 2
    minPrime := max ctx.minPrime (Nat.add p 2) }

/-- Transition context for the tail branch where all unassigned primes are `≥ newMin`. -/
def BranchCtx.withMinPrime (ctx : BranchCtx) (newMin : Nat) : BranchCtx :=
  { ctx with minPrime := max ctx.minPrime newMin }

/-- Transition context for a fixed odd suffix root `z` (`N_R = z^2`). -/
def BranchCtx.withFixedSuffix (ctx : BranchCtx) (z : Nat) : BranchCtx :=
  { ctx with fixedSuffix := some z }

/-! ### Part 3: Quadratic Discriminant & Enumeration Helpers -/

/-- Exact quadratic discriminant and divisor-sum test ruling out `N = N_L * q^2`
    for any odd prime `q ≥ m` coprime to `N_L` and not excluded, with `N ≤ bound`. -/
def noSinglePrimeSquareSolution (ctx : BranchCtx) (bound m : Nat) : Bool :=
  cond (Nat.beq ctx.sigmaPrefix 0) false
    (cond (Nat.ble (Nat.mul 2 ctx.prefixProd) ctx.sigmaPrefix) true
      (let a := Nat.sub (Nat.mul 2 ctx.prefixProd) ctx.sigmaPrefix
       let s := ctx.sigmaPrefix
       let disc := Nat.add (Nat.mul s s) (Nat.mul (Nat.mul 4 a) (Nat.sub s 1))
       let r := natSqrt disc
       cond (!(Nat.beq (Nat.mul r r) disc)) true
         (cond (!(Nat.beq (Nat.mod (Nat.add s r) (Nat.mul 2 a)) 0)) true
           (let q := Nat.div (Nat.add s r) (Nat.mul 2 a)
            Nat.blt q m ||
            Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul q q)) ||
            !(isPrimeBool q && Nat.beq (Nat.mod q 2) 1) ||
            ctx.hasExactPrime q ||
            ctx.excluded.any (fun p => Nat.beq p q)))))

/-- Check all odd primes `p` in `[pStart, pStart + 2 * fuel)` for the 2-prime terminal rule:
    rules out both `N = N_L * p^2 * q^2` (`q ≥ p + 2`) and `N = N_L * p^4`. -/
def checkTwoPrimeLoop (ctx : BranchCtx) (bound p pMax : Nat) : Nat → Bool
  | 0 => true
  | fuel' + 1 =>
    cond (Nat.blt pMax p) true
      (let okThis :=
         cond (isPrimeBool p && Nat.beq (Nat.mod p 2) 1 && !ctx.hasExactPrime p &&
             !(ctx.excluded.any (fun r => Nat.beq r p)))
           (let p2 := Nat.mul p p
            let p4 := Nat.mul p2 p2
            let okP2Q2 := noSinglePrimeSquareSolution (ctx.withExact p 1) bound (Nat.add p 2)
            let okP4 :=
              Nat.blt bound (Nat.mul ctx.prefixProd p4) ||
              !(Nat.beq (Nat.mul ctx.sigmaPrefix (sigmaPrimePow p 4))
                  (Nat.add (Nat.mul 2 (Nat.mul ctx.prefixProd p4)) 1))
            okP2Q2 && okP4)
           true
       okThis && checkTwoPrimeLoop ctx bound (Nat.add p 2) pMax fuel')

/-- Check that every odd prime `p` in `[m, pMax]` not in `exactVals` or `excluded` appears in `ps`. -/
def allUnassignedPrimesPresentLoop (ps : List Nat) (ctx : BranchCtx) (p pMax : Nat) : Nat → Bool
  | 0 => true
  | fuel' + 1 =>
    cond (Nat.blt pMax p) true
      (let okThis :=
         cond (isPrimeBool p && Nat.beq (Nat.mod p 2) 1 && !ctx.hasExactPrime p &&
             !(ctx.excluded.any (fun r => Nat.beq r p)))
           (ps.any (fun p' => Nat.beq p' p))
           true
       okThis && allUnassignedPrimesPresentLoop ps ctx (Nat.add p 2) pMax fuel')

/-- Check that every unassigned odd prime `p ∈ [m, pMax]` appears in `ps`. -/
def allUnassignedPrimesPresent (ps : List Nat) (ctx : BranchCtx) (m pMax : Nat) : Bool :=
  cond (Nat.blt pMax m) true
    (allUnassignedPrimesPresentLoop ps ctx m pMax (Nat.add (Nat.div (Nat.sub pMax m) 2) 1))

/-- Check whether `z` is admissible as an odd suffix root coprime to `N_L`
    and all excluded primes. -/
def isAdmissibleSuffixRoot (ctx : BranchCtx) (z : Nat) : Bool :=
  Nat.ble 1 z &&
  Nat.beq (Nat.mod z 2) 1 &&
  ctx.exactVals.all (fun pe => !(Nat.beq (Nat.mod z pe.1) 0)) &&
  ctx.excluded.all (fun p => !(Nat.beq (Nat.mod z p) 0))

/-- Check that every odd prime `q ≤ limit` not in `ctx.excluded` is listed in `components`. -/
def allUnexcludedOddPrimesIn (limit : Nat) (excluded components : List Nat) : Bool :=
  (List.range (Nat.add limit 1)).all fun q =>
    cond (isPrimeBool q && Nat.beq (Nat.mod q 2) 1 && !(excluded.any (fun p => Nat.beq p q)))
      (components.any (fun c => Nat.beq c q))
      true

/-- List of all primes guaranteed to divide `N` in this branch (`exactVals` plus `higherDivs`). -/
def BranchCtx.assignedPrimes (ctx : BranchCtx) : List Nat :=
  ctx.exactVals.map Prod.fst ++ ctx.higherDivs.map Prod.fst

/-- Numerator `∏ p` of the partial Euler product over `ps`. -/
def eulerProdNum (ps : List Nat) : Nat :=
  ps.foldl (fun acc p => Nat.mul acc p) 1

/-- Denominator `∏ (p - 1)` of the partial Euler product over `ps`. -/
def eulerProdDen (ps : List Nat) : Nat :=
  ps.foldl (fun acc p => Nat.mul acc (Nat.sub p 1)) 1

/-- Partition-matched Euler ceiling `(num, den)` proven for all QPNs in this branch context.
    Dispatches in order of tightness:
    1. `gcd(N, 105) = 1` (`3, 5, 7` excluded) → `EULER_CEILING_COPRIME_105` (`200074/100000`)
    2. `3 ∤ N ∧ 19 ∣ N` → `EULER_CEILING_COPRIME_3_DIV_19` (`200088/100000`)
    3. `gcd(N, 15) = 1` (`3, 5` excluded) → `EULER_CEILING` (`20067/10000`)
    4. `3 ∤ N` → `EULER_CEILING_DIV_5_COPRIME_3` (`20067/10000`)
    5. `33 ∣ N` (`3 ∣ N ∧ 11 ∣ N`) → `EULER_CEILING_DIV_33` (`200171/100000`)
    6. Fallback → `EULER_CEILING_DIV_3` (`20092/10000`) -/
def BranchCtx.eulerCeilingRat (ctx : BranchCtx) : Nat × Nat :=
  cond (ctx.excluded.any (fun p => Nat.beq p 3) &&
        ctx.excluded.any (fun p => Nat.beq p 5) &&
        ctx.excluded.any (fun p => Nat.beq p 7))
    (UALBF.Manifest.EULER_CEILING_COPRIME_105_NUM,
      UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN)
    (cond (ctx.excluded.any (fun p => Nat.beq p 3) && ctx.primeDivides 19)
      (UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM,
        UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN)
      (cond (ctx.excluded.any (fun p => Nat.beq p 3) && ctx.excluded.any (fun p => Nat.beq p 5))
        (UALBF.Manifest.EULER_CEILING_NUM, UALBF.Manifest.EULER_CEILING_DEN)
        (cond (ctx.excluded.any (fun p => Nat.beq p 3))
          (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM,
            UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN)
          (cond (ctx.primeDivides 3 && ctx.primeDivides 11)
            (UALBF.Manifest.EULER_CEILING_DIV_33_NUM,
              UALBF.Manifest.EULER_CEILING_DIV_33_DEN)
            (UALBF.Manifest.EULER_CEILING_DIV_3_NUM,
              UALBF.Manifest.EULER_CEILING_DIV_3_DEN)))))

/-! ### Part 4: Pure-Kernel Leaf & Tree Verifiers -/

/-- Shared abundancy-starvation / tail-bound cross-multiplication check. -/
def checkAbundancyStarvation (ctx : BranchCtx) (bound kMax : Nat) : Bool :=
  let m := nextOdd ctx.minPrime
  Nat.ble 3 m &&
  Nat.blt bound (Nat.mul ctx.forcedDiv (oddSqProd m (Nat.add kMax 1))) &&
  let aNum := Nat.mul (Nat.mul ctx.sigmaPrefix (higherDivNum ctx.higherDivs)) (oddTailNum m kMax)
  let aDen := Nat.mul (Nat.mul ctx.prefixProd (higherDivDen ctx.higherDivs)) (oddTailDen m kMax)
  Nat.ble aNum (Nat.mul 2 aDen)

/-- Shared single-prime quadratic discriminant check. -/
def checkLastPrimeDiscriminant (ctx : BranchCtx) (bound : Nat) : Bool :=
  let m := nextOdd ctx.minPrime
  let m2 := Nat.mul m m
  ctx.higherDivs.isEmpty &&
  Nat.ble 3 m &&
  Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul m2 m2)) &&
  !(Nat.beq ctx.sigmaPrefix (Nat.add (Nat.mul 2 ctx.prefixProd) 1)) &&
  noSinglePrimeSquareSolution ctx bound m

/-- Check whether a residue `r` mod 5 is admissible for `σ(N) % 5`
    (`{1}` when `5 ∣ N`, otherwise `{1, 3, 4}`). -/
def isTargetMod5 (div5 : Bool) (r : Nat) : Bool :=
  cond div5 (Nat.beq r 1) (Nat.beq r 1 || Nat.beq r 3 || Nat.beq r 4)

/-- Count special factors `(p, e) ∈ exactVals` (`p ≡ 1 (mod 4)` and `e` odd,
    i.e., `2e ≡ 2 (mod 4)`). -/
def countSpecialExact (xs : List (Nat × Nat)) : Nat :=
  xs.foldl
    (fun acc pe =>
      cond (Nat.beq (Nat.mod pe.1 4) 1 && Nat.beq (Nat.mod pe.2 2) 1) (Nat.add acc 1) acc)
    0

/-- Smallest natural number `≥ m` congruent to `1 (mod 4)`. -/
def nextMod4Eq1 (m : Nat) : Nat :=
  let r := Nat.mod m 4
  cond (Nat.beq r 1) m
    (cond (Nat.beq r 0) (Nat.add m 1)
      (cond (Nat.beq r 2) (Nat.add m 3) (Nat.add m 2)))

/-- Bounded check verifying no undecided prime `q ≥ q0` with `q ≡ 1 (mod 4)`
    satisfies `forcedDiv * q^2 ≤ bound`. -/
def noMod4Eq1PrimeFitsAux (ctx : BranchCtx) (bound forcedDiv q : Nat) : Nat → Bool
  | 0 => Nat.blt bound (Nat.mul forcedDiv (Nat.mul q q))
  | fuel' + 1 =>
    cond (Nat.blt bound (Nat.mul forcedDiv (Nat.mul q q))) true
      (cond (isPrimeBool q && !ctx.hasExactPrime q && !(ctx.excluded.any (fun r => Nat.beq r q)))
        false
        (noMod4Eq1PrimeFitsAux ctx bound forcedDiv (Nat.add q 4) fuel'))

/-- Bounded check verifying no undecided odd prime `q ≥ q0`
    satisfies `forcedDiv * q^2 ≤ bound`. -/
def noOddPrimeFitsAux (ctx : BranchCtx) (bound forcedDiv q : Nat) : Nat → Bool
  | 0 => Nat.blt bound (Nat.mul forcedDiv (Nat.mul q q))
  | fuel' + 1 =>
    cond (Nat.blt bound (Nat.mul forcedDiv (Nat.mul q q))) true
      (cond (isPrimeBool q && !ctx.hasExactPrime q && !(ctx.excluded.any (fun r => Nat.beq r q)))
        false
        (noOddPrimeFitsAux ctx bound forcedDiv (Nat.add q 2) fuel'))

/-- Check whether a leaf refutation is valid in the given branch context and bound. -/
def checkLeaf (reason : LeafReason) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match reason with
  | .targetBound =>
    Nat.blt bound ctx.forcedDiv
  | .sieveMod8 p e q qCert =>
    ctx.hasExactVal p e &&
    isPrimeWithWitness q qCert &&
    !(Nat.beq q 2) &&
    (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
    Nat.beq (Nat.mod (sigmaPrimePow p (Nat.mul 2 e)) q) 0
  | .sieveMod3 p e =>
    ctx.hasExactVal p e &&
    ctx.primeDivides 3 &&
    Nat.beq (Nat.mod (sigmaPrimePow p (Nat.mul 2 e)) 3) 0
  | .sieveMod5 p e =>
    ctx.hasExactVal p e &&
    Nat.beq (Nat.mod (sigmaPrimePow p (Nat.mul 2 e)) 5) 0
  | .touchardMod24 zWitness =>
    match ctx.fixedSuffix with
    | some z =>
      match sigmaSquareWithWitness z zWitness with
      | some sigZ2 =>
        let sTotal := Nat.mul ctx.sigmaPrefix sigZ2
        !(Nat.beq (Nat.mod sTotal 24) 3) && !(Nat.beq (Nat.mod sTotal 24) 19)
      | none => false
    | none =>
      (List.range 24).all fun r =>
        let m := Nat.mod (Nat.mul ctx.sigmaPrefix r) 24
        !(Nat.beq m 3) && !(Nat.beq m 19)
  | .touchardMod72 zWitness =>
    cond (ctx.primeDivides 3)
      (match ctx.fixedSuffix with
       | some z =>
         match sigmaSquareWithWitness z zWitness with
         | some sigZ2 =>
           !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) 72) 19)
         | none => false
       | none =>
         (List.range 72).all fun r =>
           !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix r) 72) 19))
      (cond (ctx.excluded.any (fun p => Nat.beq p 3))
        (match ctx.fixedSuffix with
         | some z =>
           match sigmaSquareWithWitness z zWitness with
           | some sigZ2 =>
             !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) 24) 3)
           | none => false
         | none =>
           (List.range 24).all fun r =>
             !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix r) 24) 3))
        (match ctx.fixedSuffix with
         | some z =>
           match sigmaSquareWithWitness z zWitness with
           | some sigZ2 =>
             let sTotal := Nat.mul ctx.sigmaPrefix sigZ2
             !(Nat.beq (Nat.mod sTotal 24) 3) && !(Nat.beq (Nat.mod sTotal 24) 19)
           | none => false
         | none =>
           (List.range 24).all fun r =>
             let m := Nat.mod (Nat.mul ctx.sigmaPrefix r) 24
             !(Nat.beq m 3) && !(Nat.beq m 19)))
  | .mod5Reachability zWitness =>
    let div5 := ctx.primeDivides 5
    match ctx.fixedSuffix with
    | some z =>
      match sigmaSquareWithWitness z zWitness with
      | some sigZ2 =>
        !(isTargetMod5 div5 (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) 5))
      | none => false
    | none =>
      (List.range 5).all fun r =>
        !(isTargetMod5 div5 (Nat.mod (Nat.mul ctx.sigmaPrefix r) 5))
  | .specialFactorParity zWitness =>
    match ctx.fixedSuffix with
    | some z =>
      cond (Nat.beq z 1)
        (Nat.beq (Nat.mod (countSpecialExact ctx.exactVals) 2) 0)
        (match sigmaSquareWithWitness z zWitness with
         | some sigZ2 =>
           !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) 4) 3)
         | none => false)
    | none =>
      let q1 := nextMod4Eq1 (max 5 ctx.minPrime)
      ctx.higherDivs.all (fun pk => !(Nat.beq (Nat.mod pk.1 4) 1)) &&
      noMod4Eq1PrimeFitsAux ctx bound ctx.forcedDiv q1 64 &&
      Nat.beq (Nat.mod (countSpecialExact ctx.exactVals) 2) 0
  | .mod16Conservation zWitness =>
    match ctx.fixedSuffix with
    | some z =>
      cond (Nat.beq z 1)
        (!(Nat.beq (Nat.mod ctx.sigmaPrefix 16) 3))
        (match sigmaSquareWithWitness z zWitness with
         | some sigZ2 =>
           !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) 16) 3)
         | none => false)
    | none =>
      !(Nat.beq (Nat.mod ctx.sigmaPrefix 16) 3) &&
      ((ctx.higherDivs.isEmpty &&
        noOddPrimeFitsAux ctx bound ctx.forcedDiv (nextOdd (max 3 ctx.minPrime)) 64) ||
       (Nat.beq (Nat.mod ctx.sigmaPrefix 4) 1 &&
        ctx.higherDivs.all (fun pk => !(Nat.beq (Nat.mod pk.1 4) 1)) &&
        noMod4Eq1PrimeFitsAux ctx bound ctx.forcedDiv (nextMod4Eq1 (max 5 ctx.minPrime)) 64))
  | .prasadSunitha primeLimit components =>
    let pl1 := Nat.add primeLimit 1
    ctx.excluded.any (fun p => Nat.beq p 3) &&
    ctx.excluded.any (fun p => Nat.beq p 5) &&
    Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul pl1 pl1) &&
    Nat.blt components.length UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => components.any (fun c => Nat.beq c pe.1)) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .eulerCeiling =>
    let ps := ctx.assignedPrimes
    let (cNum, cDen) := ctx.eulerCeilingRat
    Nat.ble (Nat.mul (eulerProdDen ps) cNum) (Nat.mul (eulerProdNum ps) cDen)
  | .coprime3Omega8 primeLimit components =>
    let pl1 := Nat.add primeLimit 1
    ctx.excluded.any (fun p => Nat.beq p 3) &&
    Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul pl1 pl1) &&
    Nat.blt components.length UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => components.any (fun c => Nat.beq c pe.1)) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .div3Omega7 primeLimit components =>
    let pl1 := Nat.add primeLimit 1
    ctx.primeDivides 3 &&
    Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul pl1 pl1) &&
    Nat.blt components.length UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND &&
    ctx.exactVals.all (fun pe => components.any (fun c => Nat.beq c pe.1)) &&
    allUnexcludedOddPrimesIn primeLimit ctx.excluded components
  | .mod8ExpBound p e =>
    ctx.hasExactVal p e &&
    ((Nat.beq (Nat.mod p 8) 3 && !(Nat.beq (Nat.mod (Nat.mul 2 e) 4) 0)) ||
     (Nat.beq (Nat.mod p 8) 5 && !(Nat.beq (Nat.mod (Nat.mul 2 e) 8) 0) &&
       !(Nat.beq (Nat.mod (Nat.mul 2 e) 8) 6)) ||
     (Nat.beq (Nat.mod p 8) 1 && !(Nat.beq (Nat.mod (Nat.mul 2 e) 8) 0) &&
       !(Nat.beq (Nat.mod (Nat.mul 2 e) 8) 2)))
  | .suffixCongruence =>
    match ctx.fixedSuffix with
    | some z =>
      Nat.blt 0 ctx.sigmaPrefix &&
      !(Nat.beq (Nat.mod (Nat.add (Nat.mul (Nat.mul z z) (Nat.mul 2 ctx.prefixProd)) 1)
          ctx.sigmaPrefix) 0)
    | none => false
  | .directCheck zWitness =>
    match ctx.fixedSuffix with
    | some z =>
      match sigmaSquareWithWitness z zWitness with
      | some sigZ2 =>
        let zz := Nat.mul z z
        let nVal := Nat.mul ctx.prefixProd zz
        let sVal := Nat.mul ctx.sigmaPrefix sigZ2
        !(Nat.beq sVal (Nat.add (Nat.mul 2 nVal) 1))
      | none => false
    | none => false
  | .abundancyOverflow =>
    Nat.blt (Nat.add (Nat.mul 2 ctx.prefixProd) 1) ctx.sigmaPrefix ||
    (!ctx.higherDivs.isEmpty && Nat.blt (Nat.mul 2 ctx.prefixProd) ctx.sigmaPrefix)
  | .abundancyStarvation kMax =>
    checkAbundancyStarvation ctx bound kMax
  | .abundancyTailBound kMax =>
    checkAbundancyStarvation ctx bound kMax
  | .prefixSigmaCoprime d =>
    Nat.blt 1 d &&
    Nat.beq (Nat.mod ctx.prefixProd d) 0 &&
    Nat.beq (Nat.mod ctx.sigmaPrefix d) 0
  | .lastPrimeDiscriminant =>
    checkLastPrimeDiscriminant ctx bound
  | .singlePrimeQuadratic =>
    checkLastPrimeDiscriminant ctx bound
  | .twoPrimeTerminal pMax =>
    let m := nextOdd ctx.minPrime
    let m2 := Nat.mul m m
    let pNext := Nat.add pMax 1
    let pNext2 := Nat.mul pNext pNext
    ctx.higherDivs.isEmpty &&
    Nat.ble 3 m &&
    Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul (Nat.mul m2 m2) m2)) &&
    Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul pNext2 pNext2)) &&
    !(Nat.beq ctx.sigmaPrefix (Nat.add (Nat.mul 2 ctx.prefixProd) 1)) &&
    noSinglePrimeSquareSolution ctx bound m &&
    cond (Nat.blt pMax m) true
      (checkTwoPrimeLoop ctx bound m pMax (Nat.add (Nat.div (Nat.sub pMax m) 2) 1))
  | .unsound _ => false

/-- Check that every admissible suffix root `z ≤ zMax` appears in `zs`. -/
def allAdmissiblePresent (zs : List Nat) (ctx : BranchCtx) (zMax : Nat) : Bool :=
  (List.range (Nat.add zMax 1)).all fun z =>
    cond (isAdmissibleSuffixRoot ctx z)
      (zs.any (fun z' => Nat.beq z' z))
      true

/-- Total recursive proof-tree checker. Monolithic verification unconditionally
    rejects `.shardRef` leaves. -/
def checkNode (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match tree with
  | .leaf reason => checkLeaf reason ctx bound
  | .shardRef _ => false
  | .splitPrimePower p e notDiv exact higher pCert =>
    cond (!(isPrimeWithWitness p pCert && Nat.beq (Nat.mod p 2) 1 && Nat.ble 1 e &&
        !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => Nat.beq q p)))) false
      (cond (ctx.hasHigherDiv p (Nat.mul 2 e))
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
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkNode noMore (ctx.withFixedSuffix 1) bound &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound m pMax &&
       checkNode tail (ctx.withMinPrime (Nat.add pMax 1)) bound)
  | .branchNextPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkNode noMore (ctx.withFixedSuffix 1) bound &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound m pMax &&
       checkNode tail (ctx.withMinPrime (Nat.add pMax 1)) bound)
  | .splitBipartition zMax children =>
    cond (Nat.beq ctx.prefixProd 0) false
      (let zm1 := Nat.add zMax 1
       Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul zm1 zm1) &&
       allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
       checkChildren children ctx bound)
where
  checkMinPrimeChildren : List (Nat × CertTree) → BranchCtx → Nat → Nat → Nat → Bool
    | [], _, _, _, _ => true
    | (p, child) :: rest, ctx, bound, m, pMax =>
      isPrimeBool p &&
      Nat.beq (Nat.mod p 2) 1 &&
      Nat.ble m p &&
      Nat.ble p pMax &&
      !ctx.hasExactPrime p &&
      !(ctx.excluded.any (fun q => Nat.beq q p)) &&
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

/-! ### Part 5: Pure-Kernel Sharded Proof-Tree Composition Checkers -/

/-- Look up a shard specification by `shardId` via linear scan. -/
def findShardSpec (specs : List ShardSpec) (shardId : String) : Option ShardSpec :=
  specs.find? (fun s => s.shardId == shardId)

/-- Fuel-bounded pure-`Init` binary search over a sorted `Array ShardSpec` in `O(log S)` time. -/
def findShardSpecSortedAux (specs : Array ShardSpec) (shardId : String)
    (lo hi : Nat) : Nat → Option ShardSpec
  | 0 => none
  | fuel + 1 =>
    if _ : lo < hi then
      let mid := Nat.div (Nat.add lo hi) 2
      if hmid : mid < specs.size then
        let spec := specs[mid]'hmid
        if spec.shardId == shardId then
          some spec
        else if decide (spec.shardId < shardId) then
          findShardSpecSortedAux specs shardId (Nat.add mid 1) hi fuel
        else
          findShardSpecSortedAux specs shardId lo mid fuel
      else
        none
    else
      none

/-- Pure-`Init` `O(log S)` binary search for `shardId` in an `Array ShardSpec` sorted by `shardId`. -/
def findShardSpecSorted (specs : Array ShardSpec) (shardId : String) : Option ShardSpec :=
  findShardSpecSortedAux specs shardId 0 specs.size specs.size

/-- Fuel-bounded merge of two `ShardSpec` lists ordered by `shardId`, structurally
    recursive on `fuel` so Lean's kernel reduces it cleanly under `decide`. -/
def mergeShardSpecs : Nat → List ShardSpec → List ShardSpec → List ShardSpec
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if decide (y.shardId < x.shardId) then
      y :: mergeShardSpecs fuel (x :: xs) ys
    else
      x :: mergeShardSpecs fuel xs (y :: ys)

/-- Split a list of `ShardSpec` entries into two halves by alternating elements in `O(S)` time. -/
def splitShardSpecs : List ShardSpec → List ShardSpec × List ShardSpec
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (l, r) := splitShardSpecs rest
    (x :: l, y :: r)

/-- Fuel-bounded pure-`Init` `O(S log S)` merge sort over `List ShardSpec`, structurally
    recursive on `fuel` so Lean's kernel reduces it cleanly under `decide`. -/
def mergeSortShardSpecsAux : Nat → List ShardSpec → List ShardSpec
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let (l, r) := splitShardSpecs xs
    let sl := mergeSortShardSpecsAux fuel l
    let sr := mergeSortShardSpecsAux fuel r
    mergeShardSpecs (Nat.add sl.length sr.length) sl sr

/-- Pure-`Init` total `O(S log S)` sort of `ShardSpec` entries by `shardId` into an `Array`. -/
def sortShardSpecs (specs : List ShardSpec) : Array ShardSpec :=
  (mergeSortShardSpecsAux specs.length specs).toArray

/-- Total recursive skeleton checker over a pre-sorted `Array ShardSpec`,
    accepting `.shardRef shardId` leaves in `O(log S)` time via `findShardSpecSorted`. -/
def checkSkeletonNodeSorted (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) : Bool :=
  match tree with
  | .leaf reason => checkLeaf reason ctx bound
  | .shardRef shardId =>
    match findShardSpecSorted specs shardId with
    | some spec => spec.expectedCtx == ctx
    | none => false
  | .splitPrimePower p e notDiv exact higher pCert =>
    cond (!(isPrimeWithWitness p pCert && Nat.beq (Nat.mod p 2) 1 && Nat.ble 1 e &&
        !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => Nat.beq q p)))) false
      (cond (ctx.hasHigherDiv p (Nat.mul 2 e))
        (checkSkeletonNodeSorted exact (ctx.withExact p e) bound specs &&
         checkSkeletonNodeSorted higher (ctx.withHigher p e) bound specs)
        (cond (Nat.beq e 1)
          (cond (ctx.hasAnyHigherPrime p) false
            (checkSkeletonNodeSorted notDiv (ctx.withExcluded p) bound specs &&
             checkSkeletonNodeSorted exact (ctx.withExact p 1) bound specs &&
             checkSkeletonNodeSorted higher (ctx.withHigher p 1) bound specs))
          false))
  | .splitMinPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkSkeletonNodeSorted noMore (ctx.withFixedSuffix 1) bound specs &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound specs m pMax &&
       checkSkeletonNodeSorted tail (ctx.withMinPrime (Nat.add pMax 1)) bound specs)
  | .branchNextPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkSkeletonNodeSorted noMore (ctx.withFixedSuffix 1) bound specs &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound specs m pMax &&
       checkSkeletonNodeSorted tail (ctx.withMinPrime (Nat.add pMax 1)) bound specs)
  | .splitBipartition zMax children =>
    cond (Nat.beq ctx.prefixProd 0) false
      (let zm1 := Nat.add zMax 1
       Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul zm1 zm1) &&
       allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
       checkChildren children ctx bound specs)
where
  checkMinPrimeChildren :
      List (Nat × CertTree) → BranchCtx → Nat → Array ShardSpec → Nat → Nat → Bool
    | [], _, _, _, _, _ => true
    | (p, child) :: rest, ctx, bound, specs, m, pMax =>
      isPrimeBool p &&
      Nat.beq (Nat.mod p 2) 1 &&
      Nat.ble m p &&
      Nat.ble p pMax &&
      !ctx.hasExactPrime p &&
      !(ctx.excluded.any (fun q => Nat.beq q p)) &&
      checkSkeletonNodeSorted child (ctx.withMinPrimeChoice p) bound specs &&
      checkMinPrimeChildren rest ctx bound specs m pMax
  checkChildren : List (Nat × CertTree) → BranchCtx → Nat → Array ShardSpec → Bool
    | [], _, _, _ => true
    | (z, child) :: rest, ctx, bound, specs =>
      checkSkeletonNodeSorted child (ctx.withFixedSuffix z) bound specs &&
      checkChildren rest ctx bound specs

/-- Total recursive skeleton checker accepting `.shardRef shardId` leaves whose
    expected `BranchCtx` in `specs` matches the current branch context.
    Sorts `specs` once in `O(S log S)` and performs `O(log S)` binary search per leaf. -/
def checkSkeletonNode (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : List ShardSpec) : Bool :=
  checkSkeletonNodeSorted tree ctx bound (sortShardSpecs specs)

/-- Verify a single shard tree under its expected `BranchCtx` (rejects nested `.shardRef`). -/
def checkShardTree (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  checkNode tree ctx bound

/-- Verify a shard tree at hierarchy level `level` over a pre-sorted `Array ShardSpec`.
    - At `level = 0` (leaf shard): rejects all `.shardRef` leaves (identical to `checkNode`).
    - At `level = k + 1` (adaptive sub-skeleton shard): accepts `.shardRef childId` iff
      `findShardSpecSorted specs childId = some childSpec`, `childSpec.expectedCtx == ctx`,
      and `childSpec.level < level` (strictly decreasing level guarantees acyclicity). -/
def checkShardTreeWithSpecs (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) (level : Nat) : Bool :=
  match tree with
  | .leaf reason => checkLeaf reason ctx bound
  | .shardRef shardId =>
    cond (Nat.beq level 0) false
      (match findShardSpecSorted specs shardId with
       | some spec => spec.expectedCtx == ctx && Nat.blt spec.level level
       | none => false)
  | .splitPrimePower p e notDiv exact higher pCert =>
    cond (!(isPrimeWithWitness p pCert && Nat.beq (Nat.mod p 2) 1 && Nat.ble 1 e &&
        !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => Nat.beq q p)))) false
      (cond (ctx.hasHigherDiv p (Nat.mul 2 e))
        (checkShardTreeWithSpecs exact (ctx.withExact p e) bound specs level &&
         checkShardTreeWithSpecs higher (ctx.withHigher p e) bound specs level)
        (cond (Nat.beq e 1)
          (cond (ctx.hasAnyHigherPrime p) false
            (checkShardTreeWithSpecs notDiv (ctx.withExcluded p) bound specs level &&
             checkShardTreeWithSpecs exact (ctx.withExact p 1) bound specs level &&
             checkShardTreeWithSpecs higher (ctx.withHigher p 1) bound specs level))
          false))
  | .splitMinPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkShardTreeWithSpecs noMore (ctx.withFixedSuffix 1) bound specs level &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound specs level m pMax &&
       checkShardTreeWithSpecs tail (ctx.withMinPrime (Nat.add pMax 1)) bound specs level)
  | .branchNextPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkShardTreeWithSpecs noMore (ctx.withFixedSuffix 1) bound specs level &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound specs level m pMax &&
       checkShardTreeWithSpecs tail (ctx.withMinPrime (Nat.add pMax 1)) bound specs level)
  | .splitBipartition zMax children =>
    cond (Nat.beq ctx.prefixProd 0) false
      (let zm1 := Nat.add zMax 1
       Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul zm1 zm1) &&
       allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
       checkChildren children ctx bound specs level)
where
  checkMinPrimeChildren :
      List (Nat × CertTree) → BranchCtx → Nat → Array ShardSpec → Nat → Nat → Nat → Bool
    | [], _, _, _, _, _, _ => true
    | (p, child) :: rest, ctx, bound, specs, level, m, pMax =>
      isPrimeBool p &&
      Nat.beq (Nat.mod p 2) 1 &&
      Nat.ble m p &&
      Nat.ble p pMax &&
      !ctx.hasExactPrime p &&
      !(ctx.excluded.any (fun q => Nat.beq q p)) &&
      checkShardTreeWithSpecs child (ctx.withMinPrimeChoice p) bound specs level &&
      checkMinPrimeChildren rest ctx bound specs level m pMax
  checkChildren : List (Nat × CertTree) → BranchCtx → Nat → Array ShardSpec → Nat → Bool
    | [], _, _, _, _ => true
    | (z, child) :: rest, ctx, bound, specs, level =>
      checkShardTreeWithSpecs child (ctx.withFixedSuffix z) bound specs level &&
      checkChildren rest ctx bound specs level

/-- Top-level total boolean checker for a sharded proof-tree certificate bundle
    (supports both flat `level = 0` bundles and multi-level adaptive skeletons). -/
def checkShardedCert (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree) : Bool :=
  let sortedSpecs := sortShardSpecs specs
  checkSkeletonNode root BranchCtx.root bound specs &&
  specs.all fun spec =>
    match shards spec.shardId with
    | some shardTree =>
      cond (Nat.beq spec.level 0)
        (checkShardTree shardTree spec.expectedCtx bound)
        (checkShardTreeWithSpecs shardTree spec.expectedCtx bound sortedSpecs spec.level)
    | none => false

end UALBF.Certificate
