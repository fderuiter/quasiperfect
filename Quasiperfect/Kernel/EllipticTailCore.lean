import NumberTheory.PrimalityCert
import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.RefutationTree.Core

/-!
# Zero-Mathlib Pure-Kernel Elliptic Infinite-Tail Reflective Checker

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) certificate data types and
executable verifier functions, with ZERO Mathlib imports and ZERO `Lean.Data.Json`
imports so pure-kernel `decide` and `rfl` remain fast, deterministic, and auditable.

Supports four certificate branches for fixed exact prefix `m₀² ‖ N` (`D = σ(m₀²)`):

1. `onePrimeOverflow`: certifies `D = σ(m₀²)` and `2 * m₀² ≤ D`, immediately refuting
   every one-prime infinite tail `N = m₀² * p^(2a)` (`a ≥ 1`, `gcd(m₀, p) = 1`) in `O(1)`.
2. `onePrimeRange`: certifies `D = σ(m₀²)` and verifies every odd `p ∈ [lo, lo + 2 * 2^depth)`
   satisfies either `D ≤ p * (p - 1)`, `p² ∤ D + p - 1`, `gcd(m₀, p) > 1`, or
   `D ∤ 2 * (m₀ * p^a)² + 1` for every `a ≥ 1` with `p^(2a) ∣ D + p - 1` (used for
   sharded Layer 3 pure-kernel `decide` sweeps).
3. `onePrimeFull`: single-tree full one-prime infinite-tail closure from `lo = 3` through
   `hi = 3 + 2 * 2^depth` with `D ≤ hi * (hi - 1)`.
4. `twoPrimeSubcritical`: certifies `D = σ(m₀²)`, `p` prime, `gcd(m₀, p) = 1`, the Euler
   sub-critical condition `D * p < 2 * m₀² * (p - 1)`, and
   `2 * m₀² * (p - 1) ≤ (2 * m₀² * (p - 1) - D * p) * qMin`, refuting all two-prime tails
   `N = m₀² * p^(2a) * q^(2b)` with `q ≥ qMin` in `O(1)`.
-/

namespace UALBF.Certificate.EllipticTailCert

open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert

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

/-! ### Part 2: `EllipticTailCert` Schema & Pure-Kernel Checker -/

/-- Machine-checkable pure-kernel certificate for elliptic / `ℤ[√(-2)]` infinite-tail
    refutations of one-prime and sub-critical two-prime tails. -/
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

/-- Parameterized `RefutationTree` specialized to `EllipticTailCert` leaves. -/
abbrev EllipticTailTree := UALBF.Kernel.RefutationTree EllipticTailCert

end UALBF.Certificate.EllipticTailCert
