import Mathlib.Data.Finset.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import NumberTheory.Attributes
/-!
# Generalized Per-Bucket Rational Rankin Bounds (Layer 1)

Provides the generalized rational Rankin term bound `inv_pred_le_rankin_prod_gen`
parameterized by rational exponent `a / b`, cutoff `P_cut ≤ p`, and prefactor
`C_num / C_den`.

Strictly Layer 1: zero `IsQuasiperfect` dependencies.
Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace NumberTheory.RationalBounds

/-- Monotonicity of `(p - 1)^b / (p + 1)^a` for `1 ≤ a < b` and `3 ≤ P_cut ≤ p`:
    if `C_den^b * (P_cut + 1)^a ≤ C_num^b * (P_cut - 1)^b`, then the same inequality
    holds for every `p ≥ P_cut`. -/
lemma pred_pow_ge_mul_succ_pow_of_ge {a b P_cut p C_num C_den : ℕ}
    (hab : a < b) (hP_ge : 3 ≤ P_cut) (hp : P_cut ≤ p)
    (hC_spec : C_den ^ b * (P_cut + 1) ^ a ≤ C_num ^ b * (P_cut - 1) ^ b) :
    C_den ^ b * (p + 1) ^ a ≤ C_num ^ b * (p - 1) ^ b := by
  have hP1 : 0 < P_cut - 1 := by omega
  have hcross : (P_cut - 1) * (p + 1) ≤ (p - 1) * (P_cut + 1) := by
    have : 1 ≤ P_cut := by omega
    have : 1 ≤ p := by omega
    zify [‹1 ≤ P_cut›, ‹1 ≤ p›]
    nlinarith
  have hcross_a : (P_cut - 1) ^ a * (p + 1) ^ a ≤ (p - 1) ^ a * (P_cut + 1) ^ a := by
    simpa [mul_pow] using Nat.pow_le_pow_left hcross a
  have hrem : (P_cut - 1) ^ (b - a) ≤ (p - 1) ^ (b - a) :=
    Nat.pow_le_pow_left (by omega) (b - a)
  have hsplit : a + (b - a) = b := by omega
  have hmono : (P_cut - 1) ^ b * (p + 1) ^ a ≤ (p - 1) ^ b * (P_cut + 1) ^ a := by
    have hmul := Nat.mul_le_mul hcross_a hrem
    have hL : (P_cut - 1) ^ a * (p + 1) ^ a * (P_cut - 1) ^ (b - a) =
        (P_cut - 1) ^ b * (p + 1) ^ a := by
      calc (P_cut - 1) ^ a * (p + 1) ^ a * (P_cut - 1) ^ (b - a)
          = ((P_cut - 1) ^ a * (P_cut - 1) ^ (b - a)) * (p + 1) ^ a := by ring
        _ = (P_cut - 1) ^ b * (p + 1) ^ a := by rw [← pow_add, hsplit]
    have hR : (p - 1) ^ a * (P_cut + 1) ^ a * (p - 1) ^ (b - a) =
        (p - 1) ^ b * (P_cut + 1) ^ a := by
      calc (p - 1) ^ a * (P_cut + 1) ^ a * (p - 1) ^ (b - a)
          = ((p - 1) ^ a * (p - 1) ^ (b - a)) * (P_cut + 1) ^ a := by ring
        _ = (p - 1) ^ b * (P_cut + 1) ^ a := by rw [← pow_add, hsplit]
    rw [hL, hR] at hmul
    exact hmul
  have hstep : (P_cut - 1) ^ b * (C_den ^ b * (p + 1) ^ a) ≤
      (P_cut - 1) ^ b * (C_num ^ b * (p - 1) ^ b) := by
    calc (P_cut - 1) ^ b * (C_den ^ b * (p + 1) ^ a)
        = C_den ^ b * ((P_cut - 1) ^ b * (p + 1) ^ a) := by ring
      _ ≤ C_den ^ b * ((p - 1) ^ b * (P_cut + 1) ^ a) := Nat.mul_le_mul_left _ hmono
      _ = (C_den ^ b * (P_cut + 1) ^ a) * (p - 1) ^ b := by ring
      _ ≤ (C_num ^ b * (P_cut - 1) ^ b) * (p - 1) ^ b := Nat.mul_le_mul_right _ hC_spec
      _ = (P_cut - 1) ^ b * (C_num ^ b * (p - 1) ^ b) := by ring
  exact Nat.le_of_mul_le_mul_left hstep (Nat.pow_pos hP1)

/-- Generalized exact rational Rankin term bound parameterized by rational exponent `a / b`,
    cutoff `P_cut ≤ p`, and prefactor `C_num / C_den`: if `1 ≤ a < b`, `3 ≤ P_cut ≤ p`,
    `3 ≤ r`, `C_den^b * (P_cut + 1)^a ≤ C_num^b * (P_cut - 1)^b`, `0 < s < (p + 1)^(r - 1)`,
    `s = ∏ q ∈ D, q^(e q)`, and `1 ≤ q^a * (ρ q)^(b * (r - 1))` for all `q ∈ D`, then
    `1 / (p - 1) ≤ (C_num / C_den) * ∏ q ∈ D, (ρ q)^(e q)`. -/
@[ualbf_core_theorem]
theorem inv_pred_le_rankin_prod_gen {p r s a b P_cut C_num C_den : ℕ}
    {D : Finset ℕ} {e : ℕ → ℕ} {ρ : ℕ → ℚ}
    (ha : 1 ≤ a) (hab : a < b) (hP_ge : 3 ≤ P_cut) (hp : P_cut ≤ p) (hr : 3 ≤ r)
    (hC_num : 0 < C_num) (hC_den : 0 < C_den)
    (hC_spec : C_den ^ b * (P_cut + 1) ^ a ≤ C_num ^ b * (P_cut - 1) ^ b)
    (hs_pos : 0 < s) (hs_lt : s < (p + 1) ^ (r - 1))
    (hs_eq : s = ∏ q ∈ D, q ^ (e q))
    (hρ0 : ∀ q ∈ D, 0 ≤ ρ q)
    (hρ_spec : ∀ q ∈ D, (1 : ℚ) ≤ (q : ℚ) ^ a * (ρ q) ^ (b * (r - 1))) :
    (1 : ℚ) / ((p : ℚ) - 1) ≤ ((C_num : ℚ) / (C_den : ℚ)) * ∏ q ∈ D, (ρ q) ^ (e q) := by
  set d : ℕ := b * (r - 1)
  have hd_ne : d ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hp_sub_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast le_trans hP_ge hp
    linarith
  have hlhs_nn : (0 : ℚ) ≤ 1 / ((p : ℚ) - 1) := by positivity
  have hprod_nn : (0 : ℚ) ≤ ∏ q ∈ D, (ρ q) ^ (e q) :=
    Finset.prod_nonneg (fun q hq => pow_nonneg (hρ0 q hq) (e q))
  have hrhs_nn : (0 : ℚ) ≤ ((C_num : ℚ) / (C_den : ℚ)) * ∏ q ∈ D, (ρ q) ^ (e q) := by positivity
  rw [← pow_le_pow_iff_left₀ hlhs_nn hrhs_nn hd_ne]
  have hpow_p : C_den ^ b * (p + 1) ^ a ≤ C_num ^ b * (p - 1) ^ b :=
    pred_pow_ge_mul_succ_pow_of_ge hab hP_ge hp hC_spec
  have hpow_nat : C_den ^ d * s ^ a ≤ C_num ^ d * (p - 1) ^ d := by
    have h1 := Nat.pow_le_pow_left hpow_p (r - 1)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h1
    have hsa : s ^ a ≤ (p + 1) ^ (a * (r - 1)) := by
      rw [mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hs_lt.le a
    exact le_trans (Nat.mul_le_mul_left _ hsa) h1
  have hpow_q : (C_den : ℚ) ^ d * (s : ℚ) ^ a ≤ (C_num : ℚ) ^ d * ((p : ℚ) - 1) ^ d := by
    have hp1 : 1 ≤ p := by omega
    have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hpow_nat
  have hmul_ge1 : (1 : ℚ) ≤ (s : ℚ) ^ a * (∏ q ∈ D, (ρ q) ^ (e q)) ^ d := by
    have hs_cast : (s : ℚ) = ∏ q ∈ D, (q : ℚ) ^ (e q) := by rw [hs_eq]; push_cast; rfl
    rw [hs_cast, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    rw [show (1 : ℚ) = ∏ _q ∈ D, (1 : ℚ) by simp]
    apply Finset.prod_le_prod (fun _ _ => by norm_num)
    intro q hq
    rw [← pow_mul, ← pow_mul, mul_comm (e q) a, mul_comm (e q) d, pow_mul, pow_mul, ← mul_pow]
    exact one_le_pow₀ (hρ_spec q hq)
  have hCnum_pos : (0 : ℚ) < (C_num : ℚ) ^ d := by positivity
  have hCden_pos : (0 : ℚ) < (C_den : ℚ) ^ d := by positivity
  have hsa_pos : (0 : ℚ) < (s : ℚ) ^ a := by positivity
  calc ((1 : ℚ) / ((p : ℚ) - 1)) ^ d
      = 1 / ((p : ℚ) - 1) ^ d := by rw [div_pow, one_pow]
    _ ≤ (C_num : ℚ) ^ d / ((C_den : ℚ) ^ d * (s : ℚ) ^ a) := by
        rw [div_le_div_iff₀ (by positivity) (mul_pos hCden_pos hsa_pos)]
        linarith
    _ ≤ (C_num : ℚ) ^ d * ((s : ℚ) ^ a * (∏ q ∈ D, (ρ q) ^ (e q)) ^ d) /
          ((C_den : ℚ) ^ d * (s : ℚ) ^ a) := by
        apply div_le_div_of_nonneg_right _ (mul_pos hCden_pos hsa_pos).le
        exact le_mul_of_one_le_right hCnum_pos.le hmul_ge1
    _ = (((C_num : ℚ) / (C_den : ℚ)) * ∏ q ∈ D, (ρ q) ^ (e q)) ^ d := by
        rw [mul_pow, div_pow]
        have hs_ne : (s : ℚ) ^ a ≠ 0 := ne_of_gt hsa_pos
        have hd_ne' : (C_den : ℚ) ^ d ≠ 0 := ne_of_gt hCden_pos
        field_simp

end NumberTheory.RationalBounds
