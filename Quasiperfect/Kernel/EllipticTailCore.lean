import NumberTheory.PrimalityCert
import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.Core.Leaves
import Quasiperfect.Kernel.RefutationTree.Core
import Quasiperfect.Kernel.ReflectiveCertCore
import Quasiperfect.Kernel.ValuationOrderCore

/-!
# Zero-Mathlib Pure-Kernel Elliptic Infinite-Tail Reflective Checker

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) certificate data types and
executable verifier functions, with ZERO Mathlib imports and ZERO `Lean.Data.Json`
imports so pure-kernel `decide` and `rfl` remain fast, deterministic, and auditable.

Supports one-prime and full two-prime infinite-tail closures for fixed exact prefix
`m₀² ‖ N` (`D = σ(m₀²)`), together with polymorphic `RefutationTree` branch leaf
dispatch against `BranchCtx`:

1. `onePrimeOverflow` / `onePrimeRange` / `onePrimeFull`: one-prime infinite-tail
   closure via `ℤ[√(-2)]` norm-split + cofactor divisibility.
2. `twoPrimeSubcritical`: Euler sub-critical cutoff `q ≥ qMin` in `O(1)`.
3. `twoPrimeSupercritical`: super-critical valuation-floor overflow (modular floors,
   certified 70-prime `improvedPrimeFloorTable`, and relational `33 ∣ N` floor).
4. `twoPrimePair` / `twoPrimeQRange` / `twoPrimePRange` / `twoPrimeFull`: finite
   sub-critical pair refutation (`two_prime_tail_min_pow_bound` + cofactor + norm-split)
   and full ordered two-prime infinite-tail closure.
5. `EllipticTailBranchLeaf` & `checkEllipticTailBranchLeaf`: polymorphic
   `RefutationTree` branch leaf verifier matching active `BranchCtx` exact prefixes.
-/

namespace UALBF.Certificate.EllipticTailCert

open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert
open UALBF.Certificate
open UALBF.QPN.ValuationOrder

/-! ### Part 1: One-Prime Tail Candidate & Binary-Tree Sweep Checkers -/

/-- Check that for every exponent `a ≥ 1` with `p^(2a) ∣ target` (`target = D + p - 1`),
    the `ℤ[√(-2)]` norm-split divisibility `D ∣ 2 * (m0 * p^a)^2 + 1` fails.
    Bounded by `fuel` steps (at each step `p2a` increases by a factor of `p^2 ≥ 9`). -/
def checkOnePrimeExps (m0 D p target p2a pa : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    cond (Nat.beq (Nat.mod target p2a) 0)
      (let mp := Nat.mul m0 pa
       let val := Nat.add (Nat.mul 2 (Nat.mul mp mp)) 1
       cond (Nat.beq (Nat.mod val D) 0)
         false
         (checkOnePrimeExps m0 D p target
           (Nat.mul p2a (Nat.mul p p)) (Nat.mul pa p) fuel))
      true

/-- Check a single odd candidate `p ≥ 3` against `(m0, D)`:
    either `p^2 ∤ D + p - 1`, or `gcd(m0, p) > 1`, or every `a ≥ 1` with
    `p^(2a) ∣ D + p - 1` fails `D ∣ 2 * (m0 * p^a)^2 + 1`. -/
def checkOnePrimeCand (m0 D p : Nat) : Bool :=
  let p2 := Nat.mul p p
  let target := Nat.sub (Nat.add D p) 1
  cond (Nat.beq (Nat.mod target p2) 0)
    (cond (Nat.blt 1 (Nat.gcd m0 p)) true
      (checkOnePrimeExps m0 D p target p2 p 64))
    true

/-- Binary-tree sweep over all odd integers `p ∈ [lo, lo + 2 * 2^depth)` (`lo` odd, `lo ≥ 3`),
    short-circuiting immediately once `D ≤ lo * (lo - 1)`. -/
def checkOnePrimeTree (m0 D : Nat) : Nat → Nat → Bool
  | 0, lo =>
    cond (Nat.ble D (Nat.mul lo (Nat.sub lo 1))) true
      (checkOnePrimeCand m0 D lo)
  | depth + 1, lo =>
    cond (Nat.ble D (Nat.mul lo (Nat.sub lo 1))) true
      (cond (checkOnePrimeTree m0 D depth lo)
        (checkOnePrimeTree m0 D depth (Nat.add lo (Nat.shiftLeft 2 depth)))
        false)

/-! ### Part 2: Two-Prime Super-Critical Floor & Finite Pair Checkers -/

/-- Zero-Mathlib modular valuation floor matching `AnalyticalLowerBound.modPrimeExp`. -/
def modPrimeFloor (div3 : Bool) (p : Nat) : Nat :=
  cond (Nat.beq (Nat.mod p 8) 5) 6
    (cond (div3 && Nat.beq (Nat.mod p 8) 1 && Nat.beq (Nat.mod p 3) 1) 8
      (cond (div3 && Nat.beq (Nat.mod p 15) 1) 6
        (cond (Nat.beq (Nat.mod p 8) 3) 4
          (cond (div3 && Nat.beq (Nat.mod p 3) 1) 4 2))))

/-- Zero-Mathlib lookup of a prime valuation floor in a `PrimeFloorEntry` table, defaulting to `2`. -/
def certifiedFloorLookup (p : Nat) : List PrimeFloorEntry → Nat
  | [] => 2
  | e :: rest => cond (Nat.beq e.p p) e.floor (certifiedFloorLookup p rest)

/-- Combined zero-Mathlib valuation floor for odd prime `p` (`div3 = true` when `3 ∣ m₀`). -/
def minPrimeFloor (div3 : Bool) (p : Nat) : Nat :=
  let m := modPrimeFloor div3 p
  let c := certifiedFloorLookup p improvedPrimeFloorTable
  cond (Nat.ble m c) c m

/-- Check super-critical overflow for `(m0, D, p)`: either the relational `33 ∣ N` floor
    (`3 ∣ m0`, `3^6 ∤ m0`, `p = 11`) refutes `v_3(N) ≥ 12`, or the combined floor
    `e = minPrimeFloor (3 ∣ m0) p` forces `2 * m0^2 * p^e ≤ D * σ(p^e)`. -/
def checkSuperCriticalFloor (m0 D p : Nat) : Bool :=
  let div3 := Nat.beq (Nat.mod m0 3) 0
  cond (div3 && Nat.beq p 11 && !(Nat.beq (Nat.mod m0 729) 0))
    true
    (let e := minPrimeFloor div3 p
     let lhs := Nat.mul (Nat.mul 2 (Nat.mul m0 m0)) (Nat.pow p e)
     let rhs := Nat.mul D (sigmaPrimePow p e)
     Nat.ble lhs rhs)

/-- Check all exponents `a ≥ 1` with `p^(2a) < bound`: for each such `a`, either
    `2 * (m0 * p^a)^2 ≤ D * σ(p^(2a))` (abundancy overflow) or
    `checkOnePrimeCand (m0 * p^a) (D * σ(p^(2a))) q = true`. -/
def checkTwoPrimeBranch (m0 D p q bound p2a pa sigP : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    cond (Nat.blt p2a bound)
      (let m1 := Nat.mul m0 pa
       let D1 := Nat.mul D sigP
       let ok := cond (Nat.ble (Nat.mul 2 (Nat.mul m1 m1)) D1) true
         (checkOnePrimeCand m1 D1 q)
       cond ok
         (let p2 := Nat.mul p p
          let nextP2a := Nat.mul p2a p2
          let nextPa := Nat.mul pa p
          let nextSigP := Nat.add (Nat.mul (Nat.add (Nat.mul sigP p) 1) p) 1
          checkTwoPrimeBranch m0 D p q bound nextP2a nextPa nextSigP fuel)
         false)
      true

/-- Check a single distinct odd prime pair `(p, q)` against `(m0, D)` using
    `two_prime_tail_min_pow_bound`: refutes both `p^(2a) < 3 * D * q` and
    `q^(2b) < 3 * D * p`. -/
def checkTwoPrimePair (m0 D p q : Nat) : Bool :=
  let p2 := Nat.mul p p
  let q2 := Nat.mul q q
  let sigP2 := Nat.add (Nat.add p2 p) 1
  let sigQ2 := Nat.add (Nat.add q2 q) 1
  let bA := Nat.mul (Nat.mul 3 D) q
  let bB := Nat.mul (Nat.mul 3 D) p
  cond (checkTwoPrimeBranch m0 D p q bA p2 p sigP2 64)
    (checkTwoPrimeBranch m0 D q p bB q2 q sigQ2 64)
    false

/-- Binary-tree sweep over odd `q ∈ [qLo, qLo + 2 * 2^depth)` for a fixed sub-critical
    `(m0, D, p)` with `rhs = 2 * m0^2 * (p - 1)` and `gap = rhs - D * p > 0`. -/
def checkTwoPrimeQTree (m0 D p rhs gap : Nat) : Nat → Nat → Bool
  | 0, q =>
    cond (Nat.ble rhs (Nat.mul gap q)) true
      (cond (Nat.blt 1 (Nat.gcd m0 q)) true
        (cond (isPrimeSmall q) (checkTwoPrimePair m0 D p q) true))
  | depth + 1, qLo =>
    cond (Nat.ble rhs (Nat.mul gap qLo)) true
      (cond (checkTwoPrimeQTree m0 D p rhs gap depth qLo)
        (checkTwoPrimeQTree m0 D p rhs gap depth (Nat.add qLo (Nat.shiftLeft 2 depth)))
        false)

/-- Check a single odd candidate `p ≥ 3` for full ordered two-prime closure (`p < q`):
    skips `gcd(m0, p) > 1` or composite `p`, dispatches super-critical `p` to
    `checkSuperCriticalFloor`, and sub-critical `p` to `checkTwoPrimeQTree`. -/
def checkTwoPrimePCand (m0 D m0sq2 qDepth p : Nat) : Bool :=
  cond (Nat.blt 1 (Nat.gcd m0 p)) true
    (cond (isPrimeSmall p)
      (let lhs := Nat.mul D p
       let rhs := Nat.mul m0sq2 (Nat.sub p 1)
       cond (Nat.ble rhs lhs)
         (checkSuperCriticalFloor m0 D p)
         (let gap := Nat.sub rhs lhs
          let qLo := Nat.add p 2
          let qHi := Nat.add qLo (Nat.shiftLeft 2 qDepth)
          cond (Nat.ble rhs (Nat.mul gap qHi))
            (checkTwoPrimeQTree m0 D p rhs gap qDepth qLo)
            false))
      true)

/-- Binary-tree sweep over odd `p ∈ [pLo, pLo + 2 * 2^depth)` for full ordered two-prime
    closure, short-circuiting once `(2 * m0^2 - D) * pLo ≥ 4 * m0^2`. -/
def checkTwoPrimePTree (m0 D m0sq2 gap0 bound4 qDepth : Nat) : Nat → Nat → Bool
  | 0, p =>
    cond (Nat.ble bound4 (Nat.mul gap0 p)) true
      (checkTwoPrimePCand m0 D m0sq2 qDepth p)
  | depth + 1, pLo =>
    cond (Nat.ble bound4 (Nat.mul gap0 pLo)) true
      (cond (checkTwoPrimePTree m0 D m0sq2 gap0 bound4 qDepth depth pLo)
        (checkTwoPrimePTree m0 D m0sq2 gap0 bound4 qDepth depth
          (Nat.add pLo (Nat.shiftLeft 2 depth)))
        false)

/-! ### Part 3: `EllipticTailCert` Schema & Pure-Kernel Checker -/

/-- Machine-checkable pure-kernel certificate for elliptic / `ℤ[√(-2)]` infinite-tail
    refutations of one-prime and full two-prime tails. -/
inductive EllipticTailCert where
  /-- Abundant prefix overflow: `D = σ(m₀²) ≥ 2 * m₀²` refutes all one-prime tails. -/
  | onePrimeOverflow
      (m0 : Nat)
      (D : Nat)
      (m0Cert : FactorCert)
  /-- Sharded one-prime range check over odd `p ∈ [lo, lo + 2 * 2^depth)`. -/
  | onePrimeRange
      (m0 : Nat)
      (D : Nat)
      (m0Cert : FactorCert)
      (lo : Nat)
      (depth : Nat)
  /-- Full single-tree one-prime infinite-tail closure from `lo = 3` through
      `hi = 3 + 2 * 2^depth` with `D ≤ hi * (hi - 1)`. -/
  | onePrimeFull
      (m0 : Nat)
      (D : Nat)
      (m0Cert : FactorCert)
      (depth : Nat)
  /-- Sub-critical two-prime tail closure for all `q ≥ qMin` given fixed `(m₀, p)`. -/
  | twoPrimeSubcritical
      (m0 : Nat)
      (D : Nat)
      (p : Nat)
      (m0Cert : FactorCert)
      (pCert : PrimalityCert)
      (qMin : Nat)
  /-- Super-critical two-prime tail closure for fixed `(m₀, p)` via valuation-floor overflow
      or relational `33 ∣ N` floor. -/
  | twoPrimeSupercritical
      (m0 : Nat)
      (D : Nat)
      (p : Nat)
      (m0Cert : FactorCert)
      (pCert : PrimalityCert)
  /-- Finite pair closure for fixed distinct odd primes `(p, q)` via `two_prime_tail_min_pow_bound`. -/
  | twoPrimePair
      (m0 : Nat)
      (D : Nat)
      (p : Nat)
      (q : Nat)
      (m0Cert : FactorCert)
      (pCert : PrimalityCert)
      (qCert : PrimalityCert)
  /-- Sharded sub-critical `q`-range check over odd `q ∈ [qLo, qLo + 2 * 2^qDepth)` for fixed `p`. -/
  | twoPrimeQRange
      (m0 : Nat)
      (D : Nat)
      (p : Nat)
      (m0Cert : FactorCert)
      (pCert : PrimalityCert)
      (qLo : Nat)
      (qDepth : Nat)
  /-- Sharded `p`-range check over odd `p ∈ [pLo, pLo + 2 * 2^pDepth)` for ordered `p < q`. -/
  | twoPrimePRange
      (m0 : Nat)
      (D : Nat)
      (m0Cert : FactorCert)
      (pLo : Nat)
      (pDepth : Nat)
      (qDepth : Nat)
  /-- Full single-tree two-prime infinite-tail closure for all distinct primes `p ≠ q`. -/
  | twoPrimeFull
      (m0 : Nat)
      (D : Nat)
      (m0Cert : FactorCert)
      (pDepth : Nat)
      (qDepth : Nat)
  | omegaCeiling (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem : Nat)
  | cofactorPowDvd (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem idx : Nat)
  deriving Repr, BEq, Inhabited

/-- Verify that `m0Cert` certifies `m0 > 0` and `D = σ(m₀²)`. -/
def checkPrefixSigmaSq (m0 D : Nat) (m0Cert : FactorCert) : Bool :=
  cond (Nat.blt 0 m0)
    (cond (Nat.beq m0Cert.n m0)
      (cond (checkFactorCert m0Cert)
        (Nat.beq (sigmaSqOfFactors m0Cert.factors) D)
        false)
      false)
    false

/-- Pure-kernel executable verifier for `EllipticTailCert`. -/
def checkEllipticTailCert : EllipticTailCert → Bool
  | .onePrimeOverflow m0 D m0Cert =>
    cond (checkPrefixSigmaSq m0 D m0Cert)
      (Nat.ble (Nat.mul 2 (Nat.mul m0 m0)) D)
      false
  | .onePrimeRange m0 D m0Cert lo depth =>
    cond (checkPrefixSigmaSq m0 D m0Cert)
      (cond (Nat.ble 3 lo)
        (cond (Nat.beq (Nat.mod lo 2) 1)
          (checkOnePrimeTree m0 D depth lo)
          false)
        false)
      false
  | .onePrimeFull m0 D m0Cert depth =>
    let hi := Nat.add 3 (Nat.shiftLeft 2 depth)
    cond (checkPrefixSigmaSq m0 D m0Cert)
      (cond (Nat.ble D (Nat.mul hi (Nat.sub hi 1)))
        (checkOnePrimeTree m0 D depth 3)
        false)
      false
  | .twoPrimeSubcritical m0 D p m0Cert pCert qMin =>
    let lhs := Nat.mul D p
    let rhs := Nat.mul (Nat.mul 2 (Nat.mul m0 m0)) (Nat.sub p 1)
    let gap := Nat.sub rhs lhs
    cond (checkPrefixSigmaSq m0 D m0Cert)
      (cond (Nat.beq pCert.target p)
        (cond (checkPrimalityCert pCert)
          (cond (Nat.beq (Nat.gcd m0 p) 1)
            (cond (Nat.blt lhs rhs)
              (Nat.ble rhs (Nat.mul gap qMin))
              false)
            false)
          false)
        false)
      false
  | .twoPrimeSupercritical m0 D p m0Cert pCert =>
    cond (checkPrefixSigmaSq m0 D m0Cert)
      (cond (Nat.beq pCert.target p)
        (cond (checkPrimalityCert pCert)
          (cond (Nat.beq (Nat.gcd m0 p) 1)
            (checkSuperCriticalFloor m0 D p)
            false)
          false)
        false)
      false
  | .twoPrimePair m0 D p q m0Cert pCert qCert =>
    cond (checkPrefixSigmaSq m0 D m0Cert)
      (cond (Nat.beq pCert.target p)
        (cond (checkPrimalityCert pCert)
          (cond (Nat.beq qCert.target q)
            (cond (checkPrimalityCert qCert)
              (cond (!(Nat.beq p q))
                (cond (Nat.beq (Nat.gcd m0 p) 1)
                  (cond (Nat.beq (Nat.gcd m0 q) 1)
                    (checkTwoPrimePair m0 D p q)
                    false)
                  false)
                false)
              false)
            false)
          false)
        false)
      false
  | .twoPrimeQRange m0 D p m0Cert pCert qLo qDepth =>
    let lhs := Nat.mul D p
    let rhs := Nat.mul (Nat.mul 2 (Nat.mul m0 m0)) (Nat.sub p 1)
    let gap := Nat.sub rhs lhs
    cond (checkPrefixSigmaSq m0 D m0Cert)
      (cond (Nat.beq pCert.target p)
        (cond (checkPrimalityCert pCert)
          (cond (Nat.beq (Nat.gcd m0 p) 1)
            (cond (Nat.blt lhs rhs)
              (cond (Nat.blt p qLo)
                (cond (Nat.beq (Nat.mod qLo 2) 1)
                  (cond (Nat.blt (Nat.add qLo (Nat.shiftLeft 2 qDepth)) 1052676)
                    (checkTwoPrimeQTree m0 D p rhs gap qDepth qLo)
                    false)
                  false)
                false)
              false)
            false)
          false)
        false)
      false
  | .twoPrimePRange m0 D m0Cert pLo pDepth qDepth =>
    let m0sq2 := Nat.mul 2 (Nat.mul m0 m0)
    let gap0 := Nat.sub m0sq2 D
    let bound4 := Nat.mul 4 (Nat.mul m0 m0)
    let pHi := Nat.add pLo (Nat.shiftLeft 2 pDepth)
    let maxQ := Nat.add (Nat.add pHi 2) (Nat.shiftLeft 2 qDepth)
    cond (checkPrefixSigmaSq m0 D m0Cert)
      (cond (Nat.blt D m0sq2)
        (cond (Nat.ble 3 pLo)
          (cond (Nat.beq (Nat.mod pLo 2) 1)
            (cond (Nat.blt maxQ 1052676)
              (checkTwoPrimePTree m0 D m0sq2 gap0 bound4 qDepth pDepth pLo)
              false)
            false)
          false)
        false)
      false
  | .twoPrimeFull m0 D m0Cert pDepth qDepth =>
    let m0sq2 := Nat.mul 2 (Nat.mul m0 m0)
    let gap0 := Nat.sub m0sq2 D
    let bound4 := Nat.mul 4 (Nat.mul m0 m0)
    let pHi := Nat.add 3 (Nat.shiftLeft 2 pDepth)
    let maxQ := Nat.add (Nat.add pHi 2) (Nat.shiftLeft 2 qDepth)
    cond (checkPrefixSigmaSq m0 D m0Cert)
      (cond (Nat.blt D m0sq2)
        (cond (Nat.ble bound4 (Nat.mul gap0 pHi))
          (cond (Nat.blt maxQ 1052676)
            (checkTwoPrimePTree m0 D m0sq2 gap0 bound4 qDepth pDepth 3)
            false)
          false)
        false)
      false
  | .omegaCeiling es rem => UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries es rem
  | .cofactorPowDvd es rem idx => UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries es rem idx

/-! ### Part 4: Polymorphic `RefutationTree` Branch Leaf Dispatch -/

/-- Parameterized `RefutationTree` specialized to `EllipticTailCert` leaves. -/
abbrev EllipticTailTree := UALBF.Kernel.RefutationTree EllipticTailCert

/-- Polymorphic branch-tree leaf type combining standard `LeafReason` leaves with
    active-`BranchCtx` `EllipticTailCert` infinite-tail closures. -/
inductive EllipticTailBranchLeaf where
  | core (reason : LeafReason)
  | ellipticTailOverflow (cert : EllipticTailCert)
  | ellipticTailOnePrime (cert : EllipticTailCert)
  | ellipticTailTwoPrime (onePrimeCert twoPrimeCert : EllipticTailCert)
  deriving Repr, BEq, Inhabited

/-- Polymorphic `RefutationTree` supporting both standard `LeafReason` leaves and
    active-`BranchCtx` elliptic tail closures. -/
abbrev EllipticTailBranchTree := UALBF.Kernel.RefutationTree EllipticTailBranchLeaf

/-- Construct an elliptic-tail one-prime leaf inside an `EllipticTailBranchTree`. -/
def ellipticTailLeaf (cert : EllipticTailCert) : EllipticTailBranchTree :=
  .leaf (.ellipticTailOnePrime cert)

/-- Construct an elliptic-tail overflow leaf inside an `EllipticTailBranchTree`. -/
def ellipticTailOverflowLeaf (cert : EllipticTailCert) : EllipticTailBranchTree :=
  .leaf (.ellipticTailOverflow cert)

/-- Construct an elliptic-tail two-prime leaf inside an `EllipticTailBranchTree`. -/
def ellipticTailTwoPrimeLeaf (oneCert twoCert : EllipticTailCert) : EllipticTailBranchTree :=
  .leaf (.ellipticTailTwoPrime oneCert twoCert)

/-- Pure-kernel branch leaf verifier for `EllipticTailBranchLeaf` against `BranchCtx`. -/
def checkEllipticTailBranchLeaf : EllipticTailBranchLeaf → BranchCtx → Nat → Bool
  | .core reason, ctx, bound => checkLeaf reason ctx bound
  | .ellipticTailOverflow cert, ctx, _ =>
    match cert with
    | .onePrimeOverflow m0 D m0Cert =>
      let m0sq := Nat.mul m0 m0
      cond (Nat.beq ctx.prefixProd m0sq)
        (cond (Nat.beq ctx.sigmaPrefix D)
          (cond (!(Nat.beq D (Nat.add (Nat.mul 2 m0sq) 1)))
            (checkEllipticTailCert (.onePrimeOverflow m0 D m0Cert))
            false)
          false)
        false
    | _ => false
  | .ellipticTailOnePrime cert, ctx, bound =>
    match cert with
    | .onePrimeFull m0 D m0Cert depth =>
      let m0sq := Nat.mul m0 m0
      cond (Nat.beq ctx.prefixProd m0sq)
        (cond (Nat.beq ctx.sigmaPrefix D)
          (cond ctx.higherDivs.isEmpty
            (cond ctx.fixedSuffix.isNone
              (cond (!(Nat.beq D (Nat.add (Nat.mul 2 m0sq) 1)))
                (cond (Nat.blt bound (Nat.mul ctx.prefixProd (oddSqProd ctx.minPrime 2)))
                  (checkEllipticTailCert (.onePrimeFull m0 D m0Cert depth))
                  false)
                false)
              false)
            false)
          false)
        false
    | _ => false
  | .ellipticTailTwoPrime oneCert twoCert, ctx, bound =>
    match oneCert, twoCert with
    | .onePrimeFull m0 D m0Cert depth1, .twoPrimeFull m0' D' m0Cert' pDepth qDepth =>
      let m0sq := Nat.mul m0 m0
      cond (Nat.beq m0 m0')
        (cond (Nat.beq D D')
          (cond (Nat.beq ctx.prefixProd m0sq)
            (cond (Nat.beq ctx.sigmaPrefix D)
              (cond ctx.higherDivs.isEmpty
                (cond ctx.fixedSuffix.isNone
                  (cond (!(Nat.beq D (Nat.add (Nat.mul 2 m0sq) 1)))
                    (cond (Nat.blt bound (Nat.mul ctx.prefixProd (oddSqProd ctx.minPrime 3)))
                      (cond (checkEllipticTailCert (.onePrimeFull m0 D m0Cert depth1))
                        (checkEllipticTailCert (.twoPrimeFull m0' D' m0Cert' pDepth qDepth))
                        false)
                      false)
                    false)
                  false)
                false)
              false)
            false)
          false)
        false
    | _, _ => false

end UALBF.Certificate.EllipticTailCert
