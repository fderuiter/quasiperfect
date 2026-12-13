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

/-- Factor out powers of 2 from `d`: returns `(s, d')` preserving `2^s * d = 2^s' * d'`. -/
def stripTwosAux : Nat → Nat → Nat → Nat × Nat
  | 0, s, d => (s, d)
  | fuel + 1, s, d =>
    cond (Nat.beq (Nat.mod d 2) 0)
      (stripTwosAux fuel (Nat.add s 1) (Nat.div d 2))
      (s, d)

/-- Strip factors of 2 from `n`: returns `(s, d)` with `2^s * d = n`. -/
def stripTwos (n : Nat) : Nat × Nat :=
  cond (Nat.beq n 0) (0, 0)
    (stripTwosAux (Nat.add (Nat.log2 n) 1) 0 n)

/-! ### Part 3: Arbitrary-Precision Compositeness Witness Schema & Checker -/

/-- Kind of compositeness witness refuting primality of `candidate`. -/
inductive CompositenessKind where
  | divisor
  | millerRabin
  deriving Repr, BEq, Inhabited

/-- Arbitrary-precision compositeness witness (`candidate` is composite, witnessed by `witness`). -/
structure CompositenessWitness where
  candidate : Nat
  kind : CompositenessKind
  witness : Nat
  deriving Repr, BEq, Inhabited

/-- Check that `x, x^2, ..., x^(2^(steps-1))` modulo `n` never equals `n - 1`. -/
def mrNoNeg1 (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    cond (Nat.beq x (Nat.sub n 1)) false
      (mrNoNeg1 n steps (Nat.mod (Nat.mul x x) n))

/-- Verify an arbitrary-precision compositeness witness. -/
def checkCompositenessWitness (w : CompositenessWitness) : Bool :=
  match w.kind with
  | .divisor =>
    cond (Nat.blt 1 w.witness)
      (cond (Nat.blt w.witness w.candidate)
        (Nat.beq (Nat.mod w.candidate w.witness) 0)
        false)
      false
  | .millerRabin =>
    cond (Nat.blt 2 w.candidate)
      (cond (Nat.beq (Nat.mod w.candidate 2) 1)
        (cond (Nat.blt 1 w.witness)
          (cond (Nat.blt w.witness w.candidate)
            (let sd := stripTwos (Nat.sub w.candidate 1)
             let s := sd.1
             let d := sd.2
             let x0 := modPow w.witness d w.candidate
             cond (Nat.ble 1 s)
               (cond (!(Nat.beq x0 1))
                 (mrNoNeg1 w.candidate s x0)
                 false)
               false)
            false)
          false)
        false)
      false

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
