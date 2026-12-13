import Mathlib.Data.Nat.Basic
import NumberTheory.Constants
import NumberTheory.Attributes
namespace UALBF.Fixed64

/-- 64.64 fixed-point arithmetic scaling function.
    Given a bound and a prime p, calculates `ceil(bound * (p / (p - 1)))`.
    This uses exact integer arithmetic matching Rust's `(bound * p + p - 2) / (p - 1)`. -/
def scaleBoundCeil (bound : Nat) (p : Nat) : Nat :=
  if p <= 1 then bound
  else (bound * p + p - 2) / (p - 1)

/-- Formal machine-checked proof that `scaleBoundCeil` operates as a conservative mathematical upper bound.
    It guarantees that `(p - 1) * scaleBoundCeil bound p >= bound * p` for all `p > 1`,
    eliminating the Fixed-Point Scaling Conservatism TCB assumption. -/
@[ualbf_core_theorem]
theorem scaleBoundCeil_conservative (bound p : Nat) (hp : p > 1) :
    bound * p ≤ (p - 1) * scaleBoundCeil bound p := by
  unfold scaleBoundCeil
  have hp_gt_1 : ¬(p ≤ 1) := by omega
  simp [hp_gt_1]
  let X := bound * p + p - 2
  let Y := p - 1
  have hY : Y > 0 := by omega
  let Q := X / Y
  let R := X % Y
  have _h_div : X = Y * Q + R := (Nat.div_add_mod X Y).symm
  have _h_mod_lt : R ≤ Y - 1 := by
    have := Nat.mod_lt X hY
    omega
  have _h_X_eq : X = bound * p + Y - 1 := by omega
  have h_goal_rw : (p - 1) * ((bound * p + p - 2) / (p - 1)) = Y * Q := rfl
  rw [h_goal_rw]
  omega

/-- Computes the Rust-equivalent static suffix bound using 64.64 fixed point math.
    Uses the static manifest definitions to avoid complex dynamic prime generation. -/
def getStaticSuffixBound (k : UInt32) : Nat :=
  if h : k.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size then
    UALBF.Manifest.STATIC_SUFFIX_BOUNDS[k.toNat]
  else
    UALBF.Manifest.STATIC_SUFFIX_BOUNDS.back!

/-- Computes the offset-indexed static suffix bound using 64.64 fixed point math
    for odd suffixes whose prime factors are all `≥ oddPrime offset`. -/
def getStaticSuffixBoundFrom (offset k : UInt32) : Nat :=
  if h_off : offset.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.size then
    let row := UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET[offset.toNat]
    if h_k : k.toNat < row.size then
      row[k.toNat]
    else
      row.back!
  else
    getStaticSuffixBound k

/-- Q64.64 fixed-point upper bound on `1 + 1 / max(max_p, 2)`, matching
    `SearchBackbone::new` in `rust-engine/src/backbone.rs`:
    `2^64 + ceil(2^64 / max(max_p, 2))`. -/
def omittedTailMultiplierFP (max_p : Nat) : Nat :=
  let p_sieve := max max_p 2
  let one_fp := 2 ^ 64
  one_fp + (one_fp + p_sieve - 1) / p_sieve

/-- Conservative ceiling guarantee for `omittedTailMultiplierFP`:
    `2^64 * (max max_p 2 + 1) ≤ max max_p 2 * omittedTailMultiplierFP max_p`. -/
theorem omittedTailMultiplierFP_conservative (max_p : Nat) :
    2 ^ 64 * (max max_p 2 + 1) ≤ max max_p 2 * omittedTailMultiplierFP max_p := by
  unfold omittedTailMultiplierFP
  let p := max max_p 2
  have hp : p ≥ 2 := Nat.le_max_right max_p 2
  have hp_pos : p > 0 := by omega
  let X := 2 ^ 64 + p - 1
  let Q := X / p
  let R := X % p
  have h_div : X = p * Q + R := (Nat.div_add_mod X p).symm
  have h_mod : R ≤ p - 1 := by
    have := Nat.mod_lt X hp_pos
    omega
  have h_frac : 2 ^ 64 ≤ p * Q := by omega
  have h_mul : p * (2 ^ 64 + Q) = p * 2 ^ 64 + p * Q := Nat.mul_add p (2 ^ 64) Q
  have h_lhs : 2 ^ 64 * (p + 1) = p * 2 ^ 64 + 2 ^ 64 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
  change 2 ^ 64 * (p + 1) ≤ p * (2 ^ 64 + Q)
  omega

/-- Q64.64 ceiling multiplication `ceil((a * b) / 2^64)`, matching the inner loop
    step of `compute_pure_tail_best_achievable_fp` in `lean_callbacks.rs`. -/
def mulFP64Ceil (a b : Nat) : Nat :=
  (a * b + (2 ^ 64 - 1)) / 2 ^ 64

/-- Conservative ceiling guarantee for `mulFP64Ceil`:
    `a * b ≤ 2^64 * mulFP64Ceil a b`. -/
theorem mulFP64Ceil_conservative (a b : Nat) :
    a * b ≤ 2 ^ 64 * mulFP64Ceil a b := by
  unfold mulFP64Ceil
  let Y := 2 ^ 64
  have hY : Y > 0 := by decide
  let X := a * b + (Y - 1)
  let Q := X / Y
  let R := X % Y
  have h_div : X = Y * Q + R := (Nat.div_add_mod X Y).symm
  have h_mod : R ≤ Y - 1 := by
    have := Nat.mod_lt X hY
    omega
  change a * b ≤ Y * Q
  omega

/-- Unbounded Q64.64 fixed-point upper bound obtained by iterating `mulFP64Ceil`
    `k` times starting from `1.0` (`2^64`). -/
def omittedTailBoundFP (max_p : Nat) : Nat → Nat
  | 0 => 2 ^ 64
  | k + 1 => mulFP64Ceil (omittedTailBoundFP max_p k) (omittedTailMultiplierFP max_p)

/-- Saturated Q64.64 fixed-point upper bound matching `compute_pure_tail_best_achievable_fp`
    in `rust-engine/src/dfs_tree/lean_callbacks.rs`, clamping at `u128::MAX = 2^128 - 1`. -/
def omittedTailBoundFPSat (max_p k : Nat) : Nat :=
  min (omittedTailBoundFP max_p k) (2 ^ 128 - 1)

end UALBF.Fixed64
