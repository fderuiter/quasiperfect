import Quasiperfect.Kernel.Core
/-!
# UALBF Pure-Kernel Primality, Compositeness, and Sidecar Witness Core

Pure Lean 4 `Init` (`Nat`/`Bool`) schemas and executable boolean checkers for:
1. Recursive Pocklington and Brillhart–Lehmer–Selfridge (BLS) primality certificates.
2. Arbitrary-precision divisor and Miller–Rabin compositeness witnesses.
3. Sidecar resolution witness entries (`unresolved_candidate` and `overflow`).

This module has ZERO Mathlib imports so pure kernel `decide` remains fast,
deterministic, and auditable.
-/

namespace UALBF.Certificate

/-! ### Part 1: Pure-Init Compositeness & Sidecar Helpers -/

abbrev stripTwosAux := UALBF.Pure.PrimalityCert.stripTwosAux
abbrev stripTwos := UALBF.Pure.PrimalityCert.stripTwos
abbrev CompositenessKind := UALBF.Pure.PrimalityCert.CompositenessKind
abbrev CompositenessWitness := UALBF.Pure.PrimalityCert.CompositenessWitness
abbrev mrNoNeg1 := UALBF.Pure.PrimalityCert.mrNoNeg1
abbrev checkCompositenessWitness := UALBF.Pure.PrimalityCert.checkCompositenessWitness

/-! ### Part 4: Sidecar Resolution Witness Schema & Checker -/

/-- Machine-checkable witness discharging an `unresolved_candidate` sidecar record
    by providing the complete prime factorization of `z`, recursive primality certificates
    for every prime factor of `z`, and proving `σ(z^2) ≠ required_s_r`. -/
structure UnresolvedResolutionWitness where
  nL : Nat
  z : Nat
  requiredSR : Nat
  factors : List (Nat × Nat)
  primeCerts : List PrimalityCert
  computedSR : Nat
  deriving Repr, BEq, Inhabited

/-- Machine-checkable witness discharging an `overflow` sidecar record by proving
    exact `p^pow` and `σ(p^pow)` values and verifying that either the 512-bit limit
    (`≥ 2^511`) or `thresholdBound` is exceeded. -/
structure OverflowWitness where
  p : Nat
  pow : Nat
  pPow : Nat
  sigmaPPow : Nat
  thresholdBound : Nat
  deriving Repr, BEq, Inhabited

/-- Union of sidecar resolution witness entries. -/
inductive SidecarResolutionEntry where
  | unresolved (w : UnresolvedResolutionWitness)
  | overflow (w : OverflowWitness)
  deriving Repr, BEq, Inhabited

/-- Check an `UnresolvedResolutionWitness`. -/
def checkUnresolvedResolution (w : UnresolvedResolutionWitness) : Bool :=
  cond (Nat.blt 0 w.z)
    (cond (factorsStrictlyIncreasing 0 w.factors)
      (cond (Nat.beq (prodPrimePows w.factors) w.z)
        (cond (checkPrimeFactorCerts w.factors w.primeCerts)
          (cond (Nat.beq (sigmaSquareFromFactors w.factors) w.computedSR)
            (!(Nat.beq w.computedSR w.requiredSR))
            false)
          false)
        false)
      false)
    false

/-- 512-bit unsigned overflow threshold: `x.bits() >= 512 ↔ x ≥ 2^511`. -/
def overflowBitThreshold : Nat :=
  Nat.shiftLeft 1 511

/-- Check an `OverflowWitness` against an externally supplied `targetBound`.
    Rejects witnesses whose JSON `thresholdBound` falls below `targetBound`, and requires
    `p^pow ≥ 2^511`, `σ(p^pow) ≥ 2^511`, or `targetBound < p^pow`. -/
def checkOverflowWitness (targetBound : Nat) (w : OverflowWitness) : Bool :=
  cond (Nat.blt 1 w.p)
    (cond (Nat.ble 1 w.pow)
      (cond (Nat.beq w.pPow (Nat.pow w.p w.pow))
        (cond (Nat.beq w.sigmaPPow (sigmaPrimePow w.p w.pow))
          (cond (Nat.ble targetBound w.thresholdBound)
            (cond (Nat.ble overflowBitThreshold w.pPow) true
              (cond (Nat.ble overflowBitThreshold w.sigmaPPow) true
                (Nat.blt targetBound w.pPow)))
            false)
          false)
        false)
      false)
    false

/-- Check a single sidecar resolution witness entry against `targetBound`. -/
def checkSidecarResolution (targetBound : Nat) : SidecarResolutionEntry → Bool
  | .unresolved w => checkUnresolvedResolution w
  | .overflow w => checkOverflowWitness targetBound w

/-- Check a list of sidecar resolution witness entries against `targetBound`. -/
def checkSidecarResolutionBundle (targetBound : Nat) : List SidecarResolutionEntry → Bool
  | [] => true
  | e :: rest =>
    cond (checkSidecarResolution targetBound e)
      (checkSidecarResolutionBundle targetBound rest)
      false

end UALBF.Certificate
