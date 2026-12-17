import NumberTheory.ProductMinimization.LowerEuler

/-!
# Dual Upper-Euler-Product-Coupled Lagrangian Minimization

Standalone Layer 1 (Pure) submodule providing dual upper-Euler-product-coupled
Lagrangian product-minimization lemmas over `ℕ` and `ℚ` for `∏ p ∈ S, p / (p - 1) ≤ U`.
Contains ZERO `IsQuasiperfect` or QPN-specific hypotheses.
-/

namespace NumberTheory.ProductMinimization

open Finset

/-! ### Dual Upper-Euler-Product-Coupled Lagrangian Minimization -/

/-- Exact dual Lagrangian identity: for any finite set `S` of integers `≥ 2`,
    `∏ p ∈ S, w p = (∏ p ∈ S, (p - 1) / p) ^ a * ∏ p ∈ S, (w p * (p / (p - 1)) ^ a)`. -/
lemma prod_weight_eq_inv_euler_pow_mul_upper_lagrangian {S : Finset ℕ} (w : ℕ → ℕ) (a : ℕ)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p) :
    (∏ p ∈ S, (w p : ℚ)) =
      (∏ p ∈ S, (((p : ℚ) - 1) / (p : ℚ))) ^ a *
        ∏ p ∈ S, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p hp
  have hp_ne : (p : ℚ) ≠ 0 := by linarith
  have hpm1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hcancel :
      ((((p : ℚ) - 1) / (p : ℚ)) ^ a) * (((p : ℚ) / ((p : ℚ) - 1)) ^ a) = 1 := by
    rw [← mul_pow]
    have h1 : (((p : ℚ) - 1) / (p : ℚ)) * ((p : ℚ) / ((p : ℚ) - 1)) = 1 := by
      field_simp [hp_ne, hpm1_ne]
    rw [h1, one_pow]
  calc (w p : ℚ)
      = (w p : ℚ) * 1 := (mul_one _).symm
    _ = (w p : ℚ) * (((((p : ℚ) - 1) / (p : ℚ)) ^ a) * (((p : ℚ) / ((p : ℚ) - 1)) ^ a)) := by
        rw [hcancel]
    _ = (((p : ℚ) - 1) / (p : ℚ)) ^ a * ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) := by
        ring

/-- Nonnegativity of the dual upper-Euler Lagrangian weight
    `(w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a` for `p ≥ 2`. -/
lemma upper_lagrangian_weight_nonneg (w : ℕ → ℕ) (a : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (0 : ℚ) ≤ (w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hfrac : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hfrac a)

/-- Dual upper-Euler-product-coupled product minimization with cardinality lower bound:
    if `0 < U`, `∏ p ∈ S, p / (p - 1) ≤ U`, `W.card ≤ S.card`, `1 ≤ M`,
    `g(p) = w(p) * (p / (p - 1)) ^ a ≤ M` on `W`, and `g(p) ≥ M` on `S \ W`, then
    `(1 / U) ^ a * ∏ p ∈ W, g(p) ≤ ∏ p ∈ S, w(p)`. -/
theorem prod_weight_ge_of_euler_upper_and_card {W S : Finset ℕ} {w : ℕ → ℕ} {a : ℕ} {U M : ℚ}
    (hU_pos : 0 < U)
    (hM : 1 ≤ M)
    (hcard : W.card ≤ S.card)
    (hS_ge2 : ∀ p ∈ S, 2 ≤ p)
    (hW_ge2 : ∀ p ∈ W, 2 ≤ p)
    (hEuler : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ U)
    (hW_le : ∀ p ∈ W, (w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a ≤ M)
    (hS_ge : ∀ p ∈ S, p ∉ W → M ≤ (w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) :
    (1 / U) ^ a * ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) ≤
      ∏ p ∈ S, (w p : ℚ) := by
  rw [prod_weight_eq_inv_euler_pow_mul_upper_lagrangian w a hS_ge2]
  have hE_pos : (0 : ℚ) < ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS_ge2 p hp
    exact div_pos (by linarith) (by linarith)
  have hinv_eq :
      ∏ p ∈ S, (((p : ℚ) - 1) / (p : ℚ)) =
        1 / ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [inv_div]
  have hinv_le : (1 / U) ≤ ∏ p ∈ S, (((p : ℚ) - 1) / (p : ℚ)) := by
    rw [hinv_eq]
    exact one_div_le_one_div_of_le hE_pos hEuler
  have hinvU_nonneg : (0 : ℚ) ≤ 1 / U := div_nonneg zero_le_one (le_of_lt hU_pos)
  have hpow : (1 / U) ^ a ≤ (∏ p ∈ S, (((p : ℚ) - 1) / (p : ℚ))) ^ a :=
    pow_le_pow_left₀ hinvU_nonneg hinv_le a
  have hprod :
      ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) ≤
        ∏ p ∈ S, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) :=
    prod_ge_of_winner_set_rat hM hcard
      (fun p hp => upper_lagrangian_weight_nonneg w a (hW_ge2 p hp))
      hW_le hS_ge
  have hW_prod_nonneg :
      (0 : ℚ) ≤ ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) :=
    Finset.prod_nonneg fun p hp => upper_lagrangian_weight_nonneg w a (hW_ge2 p hp)
  exact mul_le_mul hpow hprod hW_prod_nonneg (pow_nonneg (le_trans hinvU_nonneg hinv_le) a)

/-- Bernoulli's inequality for `0 ≤ x ≤ 1`: `1 - n * x ≤ (1 - x) ^ n`. -/
private lemma bernoulli_sub_le_pow {x : ℚ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℚ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h_sub_nonneg : (0 : ℚ) ≤ 1 - x := by linarith
    calc 1 - ((n + 1 : ℕ) : ℚ) * x
        = (1 - (n : ℚ) * x) * (1 - x) - (n : ℚ) * x ^ 2 := by push_cast; ring
      _ ≤ (1 - (n : ℚ) * x) * (1 - x) := by
          have hterm : (0 : ℚ) ≤ (n : ℚ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x)
          linarith
      _ ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right ih h_sub_nonneg

/-- One-step monotonicity of `p ^ 2 * (p / (p - 1)) ^ a` for `p ≥ a / 2 + 2`. -/
private lemma sq_mul_div_pred_pow_step {p a : ℕ} (hp : a / 2 + 2 ≤ p) :
    ((p ^ 2 : ℕ) : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a ≤
      (((p + 1) ^ 2 : ℕ) : ℚ) * (((p + 1 : ℕ) : ℚ) / (((p + 1 : ℕ) : ℚ) - 1)) ^ a := by
  have hp2_nat : 2 ≤ p := by omega
  have ha_le : a ≤ 2 * p - 3 := by omega
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp2_nat
  have hp_pos : (0 : ℚ) < (p : ℚ) := by linarith
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hp1_pos : (0 : ℚ) < (p : ℚ) + 1 := by linarith
  have hp2_pos : (0 : ℚ) < (p : ℚ) ^ 2 := pow_pos hp_pos 2
  have hp1_sq_pos : (0 : ℚ) < ((p : ℚ) + 1) ^ 2 := pow_pos hp1_pos 2
  have ha_q : (a : ℚ) ≤ 2 * (p : ℚ) - 3 := by
    have h1 : (a : ℚ) ≤ ((2 * p - 3 : ℕ) : ℚ) := by exact_mod_cast ha_le
    rw [Nat.cast_sub (by omega : 3 ≤ 2 * p)] at h1
    push_cast at h1
    linarith
  have h_bern : (1 : ℚ) - (a : ℚ) / (p : ℚ) ^ 2 ≤ (1 - 1 / (p : ℚ) ^ 2) ^ a := by
    have hx_le1 : (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 := by
      rw [div_le_one hp2_pos]
      nlinarith
    have hb := bernoulli_sub_le_pow hx_le1 a
    have hlhs : (1 : ℚ) - (a : ℚ) * (1 / (p : ℚ) ^ 2) = 1 - (a : ℚ) / (p : ℚ) ^ 2 := by ring
    rwa [hlhs] at hb
  have h_quad : (p : ℚ) ^ 2 / ((p : ℚ) + 1) ^ 2 ≤ 1 - (a : ℚ) / (p : ℚ) ^ 2 := by
    have h_alg : (a : ℚ) * ((p : ℚ) + 1) ^ 2 ≤ (p : ℚ) ^ 2 * (2 * (p : ℚ) + 1) := by
      nlinarith
    have h_diff : (a : ℚ) / (p : ℚ) ^ 2 ≤ (2 * (p : ℚ) + 1) / ((p : ℚ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hp2_pos hp1_sq_pos]
      linarith
    have h_id : (1 : ℚ) - (p : ℚ) ^ 2 / ((p : ℚ) + 1) ^ 2 =
        (2 * (p : ℚ) + 1) / ((p : ℚ) + 1) ^ 2 := by
      field_simp [ne_of_gt hp1_sq_pos]
      ring
    linarith
  have h_ratio_le : (p : ℚ) ^ 2 / ((p : ℚ) + 1) ^ 2 ≤ (1 - 1 / (p : ℚ) ^ 2) ^ a :=
    le_trans h_quad h_bern
  have h_factor_id :
      ((1 : ℚ) - 1 / (p : ℚ) ^ 2) * ((p : ℚ) / ((p : ℚ) - 1)) = ((p : ℚ) + 1) / (p : ℚ) := by
    field_simp [ne_of_gt hp_pos, ne_of_gt hpm1_pos]
    ring
  have h_pow_pos : (0 : ℚ) < ((p : ℚ) / ((p : ℚ) - 1)) ^ a :=
    pow_pos (div_pos hp_pos hpm1_pos) a
  have h_mul := mul_le_mul_of_nonneg_right h_ratio_le (mul_nonneg (le_of_lt hp1_sq_pos) (le_of_lt h_pow_pos))
  have hlhs_eq :
      ((p : ℚ) ^ 2 / ((p : ℚ) + 1) ^ 2) * (((p : ℚ) + 1) ^ 2 * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) =
        ((p ^ 2 : ℕ) : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
    push_cast
    field_simp [ne_of_gt hp1_sq_pos]
  have hrhs_eq :
      ((1 : ℚ) - 1 / (p : ℚ) ^ 2) ^ a * (((p : ℚ) + 1) ^ 2 * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) =
        (((p + 1) ^ 2 : ℕ) : ℚ) * (((p + 1 : ℕ) : ℚ) / (((p + 1 : ℕ) : ℚ) - 1)) ^ a := by
    have hsub : (((p + 1 : ℕ) : ℚ) - 1) = (p : ℚ) := by push_cast; ring
    rw [hsub]
    calc ((1 : ℚ) - 1 / (p : ℚ) ^ 2) ^ a * (((p : ℚ) + 1) ^ 2 * ((p : ℚ) / ((p : ℚ) - 1)) ^ a)
        = ((p : ℚ) + 1) ^ 2 * (((1 : ℚ) - 1 / (p : ℚ) ^ 2) * ((p : ℚ) / ((p : ℚ) - 1))) ^ a := by
          rw [mul_pow]; ring
      _ = ((p : ℚ) + 1) ^ 2 * (((p : ℚ) + 1) / (p : ℚ)) ^ a := by rw [h_factor_id]
      _ = (((p + 1) ^ 2 : ℕ) : ℚ) * (((p + 1 : ℕ) : ℚ) / (p : ℚ)) ^ a := by push_cast; rfl
  rw [hlhs_eq, hrhs_eq] at h_mul
  exact h_mul

/-- Monotonicity of `p ^ 2 * (p / (p - 1)) ^ a` for `a / 2 + 2 ≤ p₀ ≤ p`. -/
lemma sq_mul_div_pred_pow_mono {p₀ p : ℕ} (a : ℕ) (hp₀ : a / 2 + 2 ≤ p₀) (hle : p₀ ≤ p) :
    ((p₀ ^ 2 : ℕ) : ℚ) * ((p₀ : ℚ) / ((p₀ : ℚ) - 1)) ^ a ≤
      ((p ^ 2 : ℕ) : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero => simp
  | succ k ih =>
    calc ((p₀ ^ 2 : ℕ) : ℚ) * ((p₀ : ℚ) / ((p₀ : ℚ) - 1)) ^ a
        ≤ (((p₀ + k) ^ 2 : ℕ) : ℚ) * (((p₀ + k : ℕ) : ℚ) / (((p₀ + k : ℕ) : ℚ) - 1)) ^ a :=
          ih (by omega)
      _ ≤ (((p₀ + k + 1) ^ 2 : ℕ) : ℚ) *
            (((p₀ + k + 1 : ℕ) : ℚ) / (((p₀ + k + 1 : ℕ) : ℚ) - 1)) ^ a :=
          sq_mul_div_pred_pow_step (by omega)

/-- Exact `Nat` cross-multiplication bridge for `w * (p / (p - 1)) ^ a ≤ M`. -/
lemma upper_lagrangian_le_of_nat {w p a M : ℕ} (hp : 2 ≤ p)
    (h : w * p ^ a ≤ M * (p - 1) ^ a) :
    (w : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a ≤ (M : ℚ) := by
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpm1_pow_pos : (0 : ℚ) < ((p : ℚ) - 1) ^ a := pow_pos hpm1_pos a
  have hcast_sub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hq : (w : ℚ) * (p : ℚ) ^ a ≤ (M : ℚ) * ((p : ℚ) - 1) ^ a := by
    have h' : ((w * p ^ a : ℕ) : ℚ) ≤ ((M * (p - 1) ^ a : ℕ) : ℚ) := by exact_mod_cast h
    simpa [Nat.cast_mul, Nat.cast_pow, hcast_sub] using h'
  rw [div_pow, ← mul_div_assoc, div_le_iff₀ hpm1_pow_pos]
  exact hq

/-- Exact `Nat` cross-multiplication bridge for `M ≤ w * (p / (p - 1)) ^ a`. -/
lemma upper_lagrangian_ge_of_nat {w p a M : ℕ} (hp : 2 ≤ p)
    (h : M * (p - 1) ^ a ≤ w * p ^ a) :
    (M : ℚ) ≤ (w : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
  have hpm1_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hpm1_pow_pos : (0 : ℚ) < ((p : ℚ) - 1) ^ a := pow_pos hpm1_pos a
  have hcast_sub : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  have hq : (M : ℚ) * ((p : ℚ) - 1) ^ a ≤ (w : ℚ) * (p : ℚ) ^ a := by
    have h' : ((M * (p - 1) ^ a : ℕ) : ℚ) ≤ ((w * p ^ a : ℕ) : ℚ) := by exact_mod_cast h
    simpa [Nat.cast_mul, Nat.cast_pow, hcast_sub] using h'
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ hpm1_pow_pos]
  exact hq

/-- Exact `Nat` cross-multiplication bridge for the dual upper-Euler final lower bound:
    from `B * U_num ^ a * (∏ p ∈ W, (p - 1) ^ a) ≤ c * U_den ^ a * (∏ p ∈ W, w p * p ^ a)`
    deduces `(B : ℚ) ≤ (c : ℚ) * ((1 / (U_num / U_den)) ^ a * ∏ p ∈ W, (w p * (p / (p - 1)) ^ a))`. -/
lemma nat_le_upper_lagrangian_prod {W : Finset ℕ} {w : ℕ → ℕ} {B c U_num U_den a : ℕ}
    (hU_num : 0 < U_num)
    (hU_den : 0 < U_den)
    (hW_ge2 : ∀ p ∈ W, 2 ≤ p)
    (h_nat :
      B * U_num ^ a * (∏ p ∈ W, (p - 1) ^ a) ≤
        c * U_den ^ a * (∏ p ∈ W, w p * p ^ a)) :
    (B : ℚ) ≤
      (c : ℚ) * ((1 / ((U_num : ℚ) / (U_den : ℚ))) ^ a *
        ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a)) := by
  have hU_num_pos : (0 : ℚ) < (U_num : ℚ) := by exact_mod_cast hU_num
  have hU_den_pos : (0 : ℚ) < (U_den : ℚ) := by exact_mod_cast hU_den
  have hU_num_pow_pos : (0 : ℚ) < (U_num : ℚ) ^ a := pow_pos hU_num_pos a
  have hP_pos : (0 : ℚ) < ∏ p ∈ W, ((p : ℚ) - 1) ^ a := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hW_ge2 p hp
    exact pow_pos (by linarith) a
  have hprod_eq :
      ∏ p ∈ W, ((w p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) =
        (∏ p ∈ W, ((w p : ℚ) * (p : ℚ) ^ a)) / (∏ p ∈ W, ((p : ℚ) - 1) ^ a) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p _
    rw [div_pow, mul_div_assoc]
  have hcast_num :
      ((∏ p ∈ W, w p * p ^ a : ℕ) : ℚ) =
        ∏ p ∈ W, ((w p : ℚ) * (p : ℚ) ^ a) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p _
    rw [Nat.cast_mul, Nat.cast_pow]
  have hcast_den :
      ((∏ p ∈ W, (p - 1) ^ a : ℕ) : ℚ) = ∏ p ∈ W, ((p : ℚ) - 1) ^ a := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := hW_ge2 p hp; omega
    rw [Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
  have hq :
      (B : ℚ) * ((U_num : ℚ) ^ a * ∏ p ∈ W, ((p : ℚ) - 1) ^ a) ≤
        (c : ℚ) * (U_den : ℚ) ^ a * ∏ p ∈ W, ((w p : ℚ) * (p : ℚ) ^ a) := by
    have h' :
        ((B * U_num ^ a * (∏ p ∈ W, (p - 1) ^ a) : ℕ) : ℚ) ≤
          ((c * U_den ^ a * (∏ p ∈ W, w p * p ^ a) : ℕ) : ℚ) := by
      exact_mod_cast h_nat
    simp only [Nat.cast_mul, Nat.cast_pow, hcast_num, hcast_den] at h'
    linarith
  have hinv_u : (1 : ℚ) / ((U_num : ℚ) / (U_den : ℚ)) = (U_den : ℚ) / (U_num : ℚ) := by
    field_simp [ne_of_gt hU_num_pos, ne_of_gt hU_den_pos]
  rw [hinv_u, hprod_eq, div_pow]
  have hden_pos : (0 : ℚ) < (U_num : ℚ) ^ a * ∏ p ∈ W, ((p : ℚ) - 1) ^ a :=
    mul_pos hU_num_pow_pos hP_pos
  have hrhs :
      (c : ℚ) * (((U_den : ℚ) ^ a / (U_num : ℚ) ^ a) *
        ((∏ p ∈ W, ((w p : ℚ) * (p : ℚ) ^ a)) / (∏ p ∈ W, ((p : ℚ) - 1) ^ a))) =
      ((c : ℚ) * (U_den : ℚ) ^ a * ∏ p ∈ W, ((w p : ℚ) * (p : ℚ) ^ a)) /
        ((U_num : ℚ) ^ a * ∏ p ∈ W, ((p : ℚ) - 1) ^ a) := by
    ring
  rw [hrhs, le_div_iff₀ hden_pos]
  exact hq

end NumberTheory.ProductMinimization
