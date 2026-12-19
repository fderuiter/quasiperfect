import Quasiperfect.Constants
import Quasiperfect.Kernel.Schema
import NumberTheory.ReflectivePrimitives
import NumberTheory.PrimalityCert
/-!
# UALBF Pure-Kernel Certificate Core — Branch Context & Arithmetic Helpers

Zero-Mathlib executable primitives for `BranchCtx` transitions, witness-checked
primality and suffix divisor sums, quadratic discriminant checks, and Euler
ceiling dispatch.
-/

namespace UALBF.Certificate

/-! ### Part 1: Pure-Kernel Primality, Divisor Sum, and Integer Square Root -/

abbrev noDivRange := NumberTheory.ReflectivePrimitives.noDivRange
abbrev noDivisorFrom := NumberTheory.ReflectivePrimitives.noDivisorFrom
abbrev isPrimeBool := NumberTheory.ReflectivePrimitives.isPrimeBool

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

abbrev sqrtUpperAux := NumberTheory.PrimalityCert.sqrtUpperAux
abbrev natSqrtStep := NumberTheory.PrimalityCert.natSqrtStep
abbrev natSqrt := NumberTheory.PrimalityCert.natSqrt

/-- Smallest odd integer `≥ n`. -/
def nextOdd (n : Nat) : Nat :=
  cond (Nat.beq (Nat.mod n 2) 1) n (Nat.add n 1)

/-! ### Part 1b: Witness-Checked Primality & Multiplicative Suffix Divisor Sum -/

/-- Upper threshold for suffix root `z` below which `sigmaNat (z^2)` is permitted
    without an explicit `FactorCert`. -/
def TRIAL_DIV_SUFFIX_THRESHOLD : Nat :=
  1026

abbrev modPowAux := NumberTheory.ReflectivePrimitives.modPowAux
abbrev modPow := NumberTheory.ReflectivePrimitives.modPow
abbrev prodPrimePows := NumberTheory.ReflectivePrimitives.prodPrimePows

abbrev checkBlsNoSquare := NumberTheory.PrimalityCert.checkBlsNoSquare
abbrev checkPrimalityCert := NumberTheory.PrimalityCert.checkPrimalityCert
abbrev checkPocklingtonFactors := NumberTheory.PrimalityCert.checkPocklingtonFactors
abbrev checkPocklingtonFactorsMulti := NumberTheory.PrimalityCert.checkPocklingtonFactorsMulti
abbrev checkPrimeFactorCerts := NumberTheory.PrimalityCert.checkPrimeFactorCerts
abbrev checkFactorCert := NumberTheory.PrimalityCert.checkFactorCert
abbrev sigmaSqOfFactors := NumberTheory.PrimalityCert.sigmaSqOfFactors

abbrev isPrimeSmall := NumberTheory.ReflectivePrimitives.isPrimeSmall

/-- Witness-checked primality verifier:
    - With `some cert`: verifies `cert.target == n` and `checkPrimalityCert cert` in polylog time.
    - With `none`: permits fast binary-tree trial division ONLY for `n < 1026^2`; rejects larger `n`. -/
def isPrimeWithWitness (n : Nat) : Option PrimalityCert → Bool
  | some cert => Nat.beq cert.target n && checkPrimalityCert cert
  | none => isPrimeSmall n

/-- Witness-checked evaluation of `σ(z^2)`:
    - If `z == 1`: returns `some 1`.
    - If `some w`: verifies `w.n == z` and `checkFactorCert w`, returning
      `some (sigmaSqOfFactors w.factors)` via multiplicative `sigmaPP`,
      or `none` (fail closed) if the witness is forged or mismatched.
    - If `none`: falls back to `sigmaNat (z^2)` ONLY when `z < TRIAL_DIV_SUFFIX_THRESHOLD`. -/
def sigmaSquareWithWitness (z : Nat) (witness : Option FactorCert) : Option Nat :=
  cond (Nat.beq z 1) (some 1)
    (match witness with
     | some w =>
       cond (Nat.beq w.n z && checkFactorCert w)
         (some (sigmaSqOfFactors w.factors))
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

/-- Partition-matched Euler ceiling `(num, den)` proven for all QPNs in this branch context. -/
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

end UALBF.Certificate
