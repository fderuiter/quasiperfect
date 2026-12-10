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

/-- Check divisibility of `n` by `d` and `d + 2` (6k ± 1 wheel step).
    Modeled on `UALBF.QPN.HagisCohen.checkDiv6`. -/
def checkDiv6 (n d : Nat) : Bool :=
  cond (Nat.blt n (Nat.mul d d)) false
    (cond (Nat.beq (Nat.mod n d) 0) (Nat.blt d n)
      (cond (Nat.beq (Nat.mod n (Nat.add d 2)) 0) (Nat.blt (Nat.add d 2) n) false))

/-- Binary-tree 6k ± 1 divisor search for compositeness.
    Modeled on `UALBF.QPN.HagisCohen.hasDivTree`. -/
def hasDivTree (n : Nat) : Nat → Nat → Bool
  | 0, d => checkDiv6 n d
  | k + 1, d =>
    cond (Nat.blt n (Nat.mul d d)) false
      (cond (hasDivTree n k d) true
        (hasDivTree n k (Nat.add d (Nat.mul 6 (Nat.shiftLeft 1 k)))))

/-- Pure-kernel compositeness check modeled on `UALBF.QPN.HagisCohen.isComposite`,
    with a fallback to `!(isPrimeBool n)` for large semiprimes `n ≥ 773^2`. -/
def isComposite (n : Nat) : Bool :=
  cond (Nat.ble n 1) true
    (cond (Nat.beq n 2) false
      (cond (Nat.beq (Nat.mod n 2) 0) true
        (cond (Nat.beq n 3) false
          (cond (Nat.beq (Nat.mod n 3) 0) true
            (cond (hasDivTree n 7 5) true
              (cond (Nat.blt n (Nat.mul 773 773)) false
                (!(isPrimeBool n))))))))

/-- Fast small-composite precheck for mod-30 wheel survivors (`7, 11, 13`).
    Modeled on `UALBF.QPN.HagisCohen.isSmallCompWheel`. -/
def isSmallCompWheel (n : Nat) : Bool :=
  cond (Nat.ble n 13) false
    (cond (Nat.beq (Nat.mod n 7) 0) true
      (cond (Nat.beq (Nat.mod n 11) 0) true
        (Nat.beq (Nat.mod n 13) 0)))

/-- Pure-kernel list membership check for `Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => cond (Nat.beq x y) true (memNat x ys)

/-- Verify every integer in `[start, start + steps)` outside `allowed` is composite.
    Modeled on `UALBF.QPN.HagisCohen.checkCompOutside`. -/
def checkCompOutside (allowed : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    cond (cond (memNat x allowed) true (isComposite x))
      (checkCompOutside allowed steps (Nat.add x 1))
      false

/-- Strict abundancy overflow check: `lNum / lDen > 2 + 1 / pMin`.
    Modeled on `UALBF.QPN.HagisCohen.isAbundantNat`. -/
def isAbundantNat (lNum lDen pMin : Nat) : Bool :=
  cond (Nat.blt (Nat.mul 2 lDen) lNum)
    (Nat.blt lDen (Nat.mul (Nat.sub lNum (Nat.mul 2 lDen)) pMin))
    false

/-- Smallest odd integer `≥ n`. -/
def nextOdd (n : Nat) : Nat :=
  cond (Nat.beq (Nat.mod n 2) 1) n (Nat.add n 1)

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

/-- Product `∏_{q ∈ qs} q^2` for prime-filtered starvation magnitude bounds. -/
def prodSqList : List Nat → Nat
  | [] => 1
  | q :: qs => Nat.mul (Nat.mul q q) (prodSqList qs)

/-- Numerator `∏_{q ∈ qs} q` for prime-filtered starvation abundancy bounds. -/
def prodList : List Nat → Nat
  | [] => 1
  | q :: qs => Nat.mul q (prodList qs)

/-- Denominator `∏_{q ∈ qs} (q - 1)` for prime-filtered starvation abundancy bounds. -/
def prodPredList : List Nat → Nat
  | [] => 1
  | q :: qs => Nat.mul (Nat.sub q 1) (prodPredList qs)

/-- Verify `qs` is strictly increasing with every element in `[lo, hi)`. -/
def strictlyIncreasingInRange (lo hi : Nat) : List Nat → Bool
  | [] => true
  | q :: qs =>
    Nat.ble lo q && Nat.blt q hi && strictlyIncreasingInRange (Nat.add q 1) hi qs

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

/-- Check a single candidate `p` for the 2-prime terminal rule using small-composite
    prechecking before `isPrimeBool`: rules out `N = N_L * p^2 * q^2` (`q ≥ p + 2`)
    and `N = N_L * p^4`. -/
def checkTwoPrimeCand (ctx : BranchCtx) (bound p : Nat) : Bool :=
  cond (ctx.hasExactPrime p || ctx.excluded.any (fun r => Nat.beq r p)) true
    (cond (isSmallCompWheel p) true
      (cond (isPrimeBool p)
        (let p2 := Nat.mul p p
         let p4 := Nat.mul p2 p2
         let okP2Q2 := noSinglePrimeSquareSolution (ctx.withExact p 1) bound (Nat.add p 2)
         let okP4 :=
           Nat.blt bound (Nat.mul ctx.prefixProd p4) ||
           !(Nat.beq (Nat.mul ctx.sigmaPrefix (sigmaPrimePow p 4))
               (Nat.add (Nat.mul 2 (Nat.mul ctx.prefixProd p4)) 1))
         okP2Q2 && okP4)
        true))

/-- Check a single mod-30 wheel survivor `x` if it falls within `[lo, hi]`. -/
def checkTwoPrimeWheelCand (ctx : BranchCtx) (bound lo hi x : Nat) : Bool :=
  cond (Nat.blt x lo) true
    (cond (Nat.blt hi x) true
      (checkTwoPrimeCand ctx bound x))

/-- Check the 8 residues coprime to 30 in `[base, base + 30)`.
    Modeled on `UALBF.QPN.HagisCohen.checkWheelBlock`. -/
def checkTwoPrimeWheelBlock (ctx : BranchCtx) (bound lo hi base : Nat) : Bool :=
  cond (checkTwoPrimeWheelCand ctx bound lo hi (Nat.add base 1))
    (cond (checkTwoPrimeWheelCand ctx bound lo hi (Nat.add base 7))
      (cond (checkTwoPrimeWheelCand ctx bound lo hi (Nat.add base 11))
        (cond (checkTwoPrimeWheelCand ctx bound lo hi (Nat.add base 13))
          (cond (checkTwoPrimeWheelCand ctx bound lo hi (Nat.add base 17))
            (cond (checkTwoPrimeWheelCand ctx bound lo hi (Nat.add base 19))
              (cond (checkTwoPrimeWheelCand ctx bound lo hi (Nat.add base 23))
                (checkTwoPrimeWheelCand ctx bound lo hi (Nat.add base 29))
                false) false) false) false) false) false) false

/-- Sweep `blocks` consecutive mod-30 wheel blocks starting at `base`. -/
def sweepTwoPrimeWheelBlocks (ctx : BranchCtx) (bound lo hi : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | blocks + 1, base =>
    cond (Nat.blt hi base) true
      (cond (checkTwoPrimeWheelBlock ctx bound lo hi base)
        (sweepTwoPrimeWheelBlocks ctx bound lo hi blocks (Nat.add base 30))
        false)

/-- Check all unassigned odd primes in `[lo, hi]` for the 2-prime terminal rule
    using mod-30 wheel filtering and small-composite prechecks. -/
def checkTwoPrimeRange (ctx : BranchCtx) (bound lo hi : Nat) : Bool :=
  cond (Nat.blt hi lo) true
    (let ok3 := cond (Nat.ble lo 3 && Nat.ble 3 hi) (checkTwoPrimeCand ctx bound 3) true
     let ok5 := cond (Nat.ble lo 5 && Nat.ble 5 hi) (checkTwoPrimeCand ctx bound 5) true
     let base0 := Nat.mul 30 (Nat.div lo 30)
     let blocks := Nat.add (Nat.div (Nat.sub hi base0) 30) 1
     ok3 && ok5 && sweepTwoPrimeWheelBlocks ctx bound lo hi blocks base0)

/-- Core windowed 2-prime terminal check with explicit lower prime bound `m` and
    abundancy-clamped interval `[pLo, pHi]`. -/
def checkTwoPrimeCore (ctx : BranchCtx) (bound m pLo pHi : Nat) : Bool :=
  let m2 := Nat.mul m m
  let m4 := Nat.mul m2 m2
  let lm := Nat.sub pLo 1
  let lm2 := Nat.mul lm lm
  let pNext := Nat.add pHi 1
  let pNext2 := Nat.mul pNext pNext
  ctx.higherDivs.isEmpty &&
  Nat.ble 3 m &&
  Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul m4 m2)) &&
  !(Nat.beq ctx.sigmaPrefix (Nat.add (Nat.mul 2 ctx.prefixProd) 1)) &&
  noSinglePrimeSquareSolution ctx bound m &&
  (Nat.ble pLo m ||
    isAbundantNat
      (Nat.mul ctx.sigmaPrefix (Nat.add (Nat.add lm2 lm) 1))
      (Nat.mul ctx.prefixProd lm2)
      (Nat.mul ctx.prefixProd m4)) &&
  (Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul pNext2 pNext2)) ||
    (Nat.ble 1 pHi &&
     Nat.ble (Nat.mul ctx.sigmaPrefix pNext2)
       (Nat.mul (Nat.mul 2 ctx.prefixProd) (Nat.mul pHi pHi)))) &&
  checkTwoPrimeRange ctx bound pLo pHi

/-- Auto-windowed 2-prime check for a child context `ctx1` with all remaining primes `≥ m1`
    and `N = ctx1.prefixProd * R'` (`R' > 1`). Used inside `threePrimeTerminal`. -/
def checkTwoPrimeWindowAuto (ctx1 : BranchCtx) (bound m1 : Nat) : Bool :=
  cond (Nat.ble (Nat.mul 2 ctx1.prefixProd) ctx1.sigmaPrefix) true
    (let n1 := ctx1.prefixProd
     let s1 := ctx1.sigmaPrefix
     let d := Nat.sub (Nat.mul 2 n1) s1
     let qHiMag := natSqrt (natSqrt (Nat.div bound n1))
     let qHiAbund :=
       Nat.add (Nat.div (Nat.add s1 (natSqrt (Nat.mul (Nat.mul 2 n1) s1))) d) 1
     let qHi := cond (Nat.blt qHiAbund qHiMag) qHiAbund qHiMag
     let lmCand :=
       Nat.div
         (Nat.add s1 (natSqrt (Nat.add (Nat.mul s1 s1) (Nat.mul (Nat.mul 4 d) s1))))
         (Nat.mul 2 d)
     let m1_2 := Nat.mul m1 m1
     let m1_4 := Nat.mul m1_2 m1_2
     let lm2 := Nat.mul lmCand lmCand
     let qLo :=
       cond (Nat.ble m1 lmCand &&
           isAbundantNat
             (Nat.mul s1 (Nat.add (Nat.add lm2 lmCand) 1))
             (Nat.mul n1 lm2)
             (Nat.mul n1 m1_4))
         (Nat.add lmCand 1)
         m1
     checkTwoPrimeCore ctx1 bound m1 qLo qHi)

/-- Check a single candidate `p` for the 3-prime terminal rule:
    rules out `N_L * p^2 * q^2`, `N_L * p^2 * q^2 * r^2`, `N_L * p^4`,
    `N_L * p^4 * r^2`, and `N_L * p^6`. -/
def checkThreePrimeCand (ctx : BranchCtx) (bound p : Nat) : Bool :=
  cond (ctx.hasExactPrime p || ctx.excluded.any (fun r => Nat.beq r p)) true
    (cond (isSmallCompWheel p) true
      (cond (isPrimeBool p)
        (let p2 := Nat.mul p p
         let p4 := Nat.mul p2 p2
         let p6 := Nat.mul p4 p2
         let pNext := Nat.add p 2
         let okTwoPrime := checkTwoPrimeWindowAuto (ctx.withExact p 1) bound pNext
         let okP4 :=
           Nat.blt bound (Nat.mul ctx.prefixProd p4) ||
           !(Nat.beq (Nat.mul ctx.sigmaPrefix (sigmaPrimePow p 4))
               (Nat.add (Nat.mul 2 (Nat.mul ctx.prefixProd p4)) 1))
         let okP4R2 :=
           Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul p4 (Nat.mul pNext pNext))) ||
           noSinglePrimeSquareSolution (ctx.withExact p 2) bound pNext
         let okP6 :=
           Nat.blt bound (Nat.mul ctx.prefixProd p6) ||
           !(Nat.beq (Nat.mul ctx.sigmaPrefix (sigmaPrimePow p 6))
               (Nat.add (Nat.mul 2 (Nat.mul ctx.prefixProd p6)) 1))
         okTwoPrime && okP4 && okP4R2 && okP6)
        true))

/-- Check a single mod-30 wheel survivor `x` for the 3-prime terminal rule if `x ∈ [lo, hi]`. -/
def checkThreePrimeWheelCand (ctx : BranchCtx) (bound lo hi x : Nat) : Bool :=
  cond (Nat.blt x lo) true
    (cond (Nat.blt hi x) true
      (checkThreePrimeCand ctx bound x))

/-- Check the 8 residues coprime to 30 in `[base, base + 30)` for the 3-prime terminal rule. -/
def checkThreePrimeWheelBlock (ctx : BranchCtx) (bound lo hi base : Nat) : Bool :=
  cond (checkThreePrimeWheelCand ctx bound lo hi (Nat.add base 1))
    (cond (checkThreePrimeWheelCand ctx bound lo hi (Nat.add base 7))
      (cond (checkThreePrimeWheelCand ctx bound lo hi (Nat.add base 11))
        (cond (checkThreePrimeWheelCand ctx bound lo hi (Nat.add base 13))
          (cond (checkThreePrimeWheelCand ctx bound lo hi (Nat.add base 17))
            (cond (checkThreePrimeWheelCand ctx bound lo hi (Nat.add base 19))
              (cond (checkThreePrimeWheelCand ctx bound lo hi (Nat.add base 23))
                (checkThreePrimeWheelCand ctx bound lo hi (Nat.add base 29))
                false) false) false) false) false) false) false

/-- Sweep `blocks` consecutive mod-30 wheel blocks starting at `base` for the 3-prime rule. -/
def sweepThreePrimeWheelBlocks (ctx : BranchCtx) (bound lo hi : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | blocks + 1, base =>
    cond (Nat.blt hi base) true
      (cond (checkThreePrimeWheelBlock ctx bound lo hi base)
        (sweepThreePrimeWheelBlocks ctx bound lo hi blocks (Nat.add base 30))
        false)

/-- Check all unassigned odd primes in `[lo, hi]` for the 3-prime terminal rule
    using mod-30 wheel filtering and small-composite prechecks. -/
def checkThreePrimeRange (ctx : BranchCtx) (bound lo hi : Nat) : Bool :=
  cond (Nat.blt hi lo) true
    (let ok3 := cond (Nat.ble lo 3 && Nat.ble 3 hi) (checkThreePrimeCand ctx bound 3) true
     let ok5 := cond (Nat.ble lo 5 && Nat.ble 5 hi) (checkThreePrimeCand ctx bound 5) true
     let base0 := Nat.mul 30 (Nat.div lo 30)
     let blocks := Nat.add (Nat.div (Nat.sub hi base0) 30) 1
     ok3 && ok5 && sweepThreePrimeWheelBlocks ctx bound lo hi blocks base0)

/-- Core windowed 3-prime terminal check discharging branches with `prefixProd * m^8 > bound`. -/
def checkThreePrimeCore (ctx : BranchCtx) (bound m pLo pHi : Nat) : Bool :=
  let m2 := Nat.mul m m
  let m4 := Nat.mul m2 m2
  let m8 := Nat.mul m4 m4
  let lm := Nat.sub pLo 1
  let lm2 := Nat.mul lm lm
  let pNext := Nat.add pHi 1
  let pNext2 := Nat.mul pNext pNext
  let pNext3 := Nat.mul pNext2 pNext
  let pHi3 := Nat.mul (Nat.mul pHi pHi) pHi
  ctx.higherDivs.isEmpty &&
  Nat.ble 3 m &&
  Nat.blt bound (Nat.mul ctx.prefixProd m8) &&
  !(Nat.beq ctx.sigmaPrefix (Nat.add (Nat.mul 2 ctx.prefixProd) 1)) &&
  noSinglePrimeSquareSolution ctx bound m &&
  (Nat.ble pLo m ||
    isAbundantNat
      (Nat.mul ctx.sigmaPrefix (Nat.add (Nat.add lm2 lm) 1))
      (Nat.mul ctx.prefixProd lm2)
      (Nat.mul ctx.prefixProd m4)) &&
  (Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul pNext2 pNext2)) ||
    (Nat.ble 1 pHi &&
     Nat.ble (Nat.mul ctx.sigmaPrefix pNext3)
       (Nat.mul (Nat.mul 2 ctx.prefixProd) pHi3))) &&
  checkThreePrimeRange ctx bound pLo pHi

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
  cond (ctx.excluded.any (fun p => Nat.beq p 3) && ctx.excluded.any (fun p => Nat.beq p 5))
    (UALBF.Manifest.EULER_CEILING_NUM, UALBF.Manifest.EULER_CEILING_DEN)
    (cond (ctx.excluded.any (fun p => Nat.beq p 3))
      (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM,
        UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN)
      (UALBF.Manifest.EULER_CEILING_DIV_3_NUM, UALBF.Manifest.EULER_CEILING_DIV_3_DEN))

/-! ### Part 4: Pure-Kernel Leaf & Tree Verifiers -/

/-- Shared prime-filtered abundancy-starvation / tail-bound witness check.
    Verifies that every integer in `[m, T)` outside `qs`, `ctx.exactVals`,
    `ctx.higherDivs`, and `ctx.excluded` is composite, that `forcedDiv * ∏ q^2 * T^2 > bound`,
    and that the asymptotic abundancy product over `qs` is `≤ 2`. -/
def checkAbundancyStarvation (ctx : BranchCtx) (bound : Nat) (qs : List Nat) (T : Nat) : Bool :=
  let m := nextOdd ctx.minPrime
  Nat.ble 3 m &&
  Nat.ble m T &&
  strictlyIncreasingInRange m T qs &&
  let allowed := qs ++ ctx.exactVals.map Prod.fst ++ ctx.higherDivs.map Prod.fst ++ ctx.excluded
  checkCompOutside allowed (Nat.sub T m) m &&
  Nat.blt bound (Nat.mul (Nat.mul ctx.forcedDiv (prodSqList qs)) (Nat.mul T T)) &&
  let aNum := Nat.mul (Nat.mul ctx.sigmaPrefix (higherDivNum ctx.higherDivs)) (prodList qs)
  let aDen := Nat.mul (Nat.mul ctx.prefixProd (higherDivDen ctx.higherDivs)) (prodPredList qs)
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

/-- Check whether a leaf refutation is valid in the given branch context and bound. -/
def checkLeaf (reason : LeafReason) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match reason with
  | .targetBound =>
    Nat.blt bound ctx.forcedDiv
  | .sieveMod8 p e q =>
    ctx.hasExactVal p e &&
    isPrimeBool q &&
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
  | .touchardMod24 =>
    match ctx.fixedSuffix with
    | some z =>
      cond (Nat.beq z 1)
        (!(Nat.beq (Nat.mod ctx.sigmaPrefix 24) 3) &&
          !(Nat.beq (Nat.mod ctx.sigmaPrefix 24) 19))
        (let sTotal := Nat.mul ctx.sigmaPrefix (sigmaNat (Nat.mul z z))
         !(Nat.beq (Nat.mod sTotal 24) 3) && !(Nat.beq (Nat.mod sTotal 24) 19))
    | none =>
      (List.range 24).all fun r =>
        let m := Nat.mod (Nat.mul ctx.sigmaPrefix r) 24
        !(Nat.beq m 3) && !(Nat.beq m 19)
  | .touchardMod72 =>
    cond (ctx.primeDivides 3)
      (match ctx.fixedSuffix with
       | some z =>
         let sTotal :=
           cond (Nat.beq z 1) ctx.sigmaPrefix (Nat.mul ctx.sigmaPrefix (sigmaNat (Nat.mul z z)))
         !(Nat.beq (Nat.mod sTotal 72) 19)
       | none =>
         (List.range 72).all fun r =>
           !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix r) 72) 19))
      (cond (ctx.excluded.any (fun p => Nat.beq p 3))
        (match ctx.fixedSuffix with
         | some z =>
           let sTotal :=
             cond (Nat.beq z 1) ctx.sigmaPrefix (Nat.mul ctx.sigmaPrefix (sigmaNat (Nat.mul z z)))
           !(Nat.beq (Nat.mod sTotal 24) 3)
         | none =>
           (List.range 24).all fun r =>
             !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix r) 24) 3))
        (match ctx.fixedSuffix with
         | some z =>
           let sTotal :=
             cond (Nat.beq z 1) ctx.sigmaPrefix (Nat.mul ctx.sigmaPrefix (sigmaNat (Nat.mul z z)))
           !(Nat.beq (Nat.mod sTotal 24) 3) && !(Nat.beq (Nat.mod sTotal 24) 19)
         | none =>
           (List.range 24).all fun r =>
             let m := Nat.mod (Nat.mul ctx.sigmaPrefix r) 24
             !(Nat.beq m 3) && !(Nat.beq m 19)))
  | .mod5Reachability =>
    let div5 := ctx.primeDivides 5
    match ctx.fixedSuffix with
    | some z =>
      let sTotal :=
        cond (Nat.beq z 1) ctx.sigmaPrefix (Nat.mul ctx.sigmaPrefix (sigmaNat (Nat.mul z z)))
      !(isTargetMod5 div5 (Nat.mod sTotal 5))
    | none =>
      (List.range 5).all fun r =>
        !(isTargetMod5 div5 (Nat.mod (Nat.mul ctx.sigmaPrefix r) 5))
  | .specialFactorParity =>
    match ctx.fixedSuffix with
    | some z =>
      cond (Nat.beq z 1)
        (Nat.beq (Nat.mod (countSpecialExact ctx.exactVals) 2) 0)
        (!(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix (sigmaNat (Nat.mul z z))) 4) 3))
    | none =>
      let q1 := nextMod4Eq1 (max 5 ctx.minPrime)
      ctx.higherDivs.all (fun pk => !(Nat.beq (Nat.mod pk.1 4) 1)) &&
      noMod4Eq1PrimeFitsAux ctx bound ctx.forcedDiv q1 64 &&
      Nat.beq (Nat.mod (countSpecialExact ctx.exactVals) 2) 0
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
  | .directCheck =>
    match ctx.fixedSuffix with
    | some z =>
      let zz := Nat.mul z z
      let nVal := Nat.mul ctx.prefixProd zz
      let sVal := cond (Nat.beq z 1) ctx.sigmaPrefix (Nat.mul ctx.sigmaPrefix (sigmaNat zz))
      !(Nat.beq sVal (Nat.add (Nat.mul 2 nVal) 1))
    | none => false
  | .abundancyOverflow =>
    Nat.blt (Nat.add (Nat.mul 2 ctx.prefixProd) 1) ctx.sigmaPrefix ||
    (!ctx.higherDivs.isEmpty && Nat.blt (Nat.mul 2 ctx.prefixProd) ctx.sigmaPrefix)
  | .abundancyStarvation qs T =>
    checkAbundancyStarvation ctx bound qs T
  | .abundancyTailBound qs T =>
    checkAbundancyStarvation ctx bound qs T
  | .prefixSigmaCoprime d =>
    Nat.blt 1 d &&
    Nat.beq (Nat.mod ctx.prefixProd d) 0 &&
    Nat.beq (Nat.mod ctx.sigmaPrefix d) 0
  | .lastPrimeDiscriminant =>
    checkLastPrimeDiscriminant ctx bound
  | .singlePrimeQuadratic =>
    checkLastPrimeDiscriminant ctx bound
  | .twoPrimeTerminal pLo pHi =>
    checkTwoPrimeCore ctx bound (nextOdd ctx.minPrime) pLo pHi
  | .threePrimeTerminal pLo pHi =>
    checkThreePrimeCore ctx bound (nextOdd ctx.minPrime) pLo pHi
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
  | .splitPrimePower p e notDiv exact higher =>
    cond (!(isPrimeBool p && Nat.beq (Nat.mod p 2) 1 && Nat.ble 1 e &&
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
  | .splitPrimePower p e notDiv exact higher =>
    cond (!(isPrimeBool p && Nat.beq (Nat.mod p 2) 1 && Nat.ble 1 e &&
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

/-- Top-level total boolean checker for a sharded proof-tree certificate bundle. -/
def checkShardedCert (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree) : Bool :=
  checkSkeletonNode root BranchCtx.root bound specs &&
  specs.all fun spec =>
    match shards spec.shardId with
    | some shardTree => checkShardTree shardTree spec.expectedCtx bound
    | none => false

end UALBF.Certificate
