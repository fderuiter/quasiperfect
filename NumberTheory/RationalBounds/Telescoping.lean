import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import NumberTheory.Attributes

/-!
# Telescoping Rational Bounds & Correction Factor Assembly
-/

namespace NumberTheory.RationalBounds

open Finset

/-! ### Anti-Monotonicity of x/(x-1) -/

/-- x/(x-1) is anti-monotone: if 1 < a ≤ b then b/(b-1) ≤ a/(a-1). -/
lemma div_pred_antitone {a b : ℚ} (ha : 1 < a) (hab : a ≤ b) :
    b / (b - 1) ≤ a / (a - 1) := by
  have ha_sub : (0 : ℚ) < a - 1 := by linarith
  have hb_sub : (0 : ℚ) < b - 1 := by linarith
  rw [div_le_div_iff₀ hb_sub ha_sub]
  nlinarith

/-- For `p ≥ 2` and `k ≤ v`,
    `p^(v+1) / (p^(v+1) - 1) ≤ p^(k+1) / (p^(k+1) - 1)`, since `x / (x - 1)` is decreasing. -/
lemma cube_reciprocal_mono (p : ℕ) (hp : p ≥ 2) (v k : ℕ) (hv : k ≤ v) :
    (p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1) ≤ (p : ℚ) ^ (k + 1) / ((p : ℚ) ^ (k + 1) - 1) := by
  have hpk_gt1 : (1 : ℚ) < (p : ℚ) ^ (k + 1) := by
    calc (1 : ℚ) < (2 : ℚ) := by norm_num
      _ ≤ (p : ℚ) := by exact_mod_cast hp
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (k + 1) := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
  have h_le : (p : ℚ) ^ (k + 1) ≤ (p : ℚ) ^ (v + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
  exact div_pred_antitone hpk_gt1 h_le

/-! ### Reciprocal Cube Comparison -/

/-- For p ≥ 2: 1/(p³-1) < 2/p³.
    Since p³ ≥ 8, we have p³-1 > p³/2, hence 1/(p³-1) < 2/p³. -/
lemma reciprocal_cube_comparison (p : ℕ) (hp : p ≥ 2) :
    (1 : ℚ) / ((p : ℚ) ^ 3 - 1) < 2 / (p : ℚ) ^ 3 := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by positivity
  have hp3_pos : (0 : ℚ) < (p : ℚ) ^ 3 := pow_pos hp_pos 3
  have _hp3_ge8 : (8 : ℚ) ≤ (p : ℚ) ^ 3 := by
    calc (8 : ℚ) = (2 : ℚ) ^ 3 := by norm_num
      _ ≤ (p : ℚ) ^ 3 := by
          apply pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2)
          exact_mod_cast hp
  have h_denom_pos : (0 : ℚ) < (p : ℚ) ^ 3 - 1 := by linarith
  rw [div_lt_div_iff₀ h_denom_pos hp3_pos]
  -- Goal: 1 * p³ < 2 * (p³ - 1), i.e. p³ < 2p³ - 2, i.e. 2 < p³
  linarith

/-! ### Telescoping Sum of Cube Reciprocals -/

/-- 1/n³ ≤ ½(1/(n-1)² - 1/n²) for n ≥ 2.
    Cross-multiply: need 2(n-1)² ≤ n(2n-1), i.e. 2 ≤ 3n. -/
lemma inv_cube_le_half_telescope (n : ℕ) (hn : n ≥ 2) :
    (1 : ℚ) / (n : ℚ) ^ 3 ≤ (1 : ℚ) / 2 * (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hn_sub : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hn3_pos : (0 : ℚ) < (n : ℚ) ^ 3 := pow_pos hn_pos 3
  have _hn2_ne : (n : ℚ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hn_pos)
  have _hnsub2_ne : ((n : ℚ) - 1) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hn_sub)
  -- Reduce RHS to a single fraction
  have h_rhs : 1 / 2 * (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) =
      (2 * (n : ℚ) - 1) / (2 * ((n : ℚ) - 1) ^ 2 * (n : ℚ) ^ 2) := by
    field_simp

    ring
  rw [h_rhs]
  -- Now show 1/n³ ≤ (2n-1)/(2(n-1)²n²)
  -- Cross-multiply (both denoms positive): 2(n-1)²n² ≤ n³(2n-1)
  -- Factor: 2(n-1)² ≤ n(2n-1), i.e. 2n²-4n+2 ≤ 2n²-n, i.e. 2 ≤ 3n
  rw [div_le_div_iff₀ hn3_pos (by positivity)]
  -- Goal: 1 * (2 * (↑n - 1)² * ↑n²) ≤ (2 * ↑n - 1) * ↑n³
  nlinarith [sq_nonneg ((n : ℚ) - 1), show (n : ℚ) ≥ 2 from by exact_mod_cast hn]

/-- 1/(n-1)² - 1/n² is nonneg for n ≥ 2. -/
lemma sq_inv_sub_nonneg (n : ℕ) (hn : n ≥ 2) :
    (0 : ℚ) ≤ 1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2 := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hn_sub : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  rw [div_sub_div _ _ (ne_of_gt (sq_pos_of_pos hn_sub)) (ne_of_gt (sq_pos_of_pos hn_pos))]
  apply div_nonneg
  · nlinarith [sq_nonneg ((n : ℚ) - 1)]
  · exact mul_nonneg (le_of_lt (sq_pos_of_pos hn_sub)) (le_of_lt (sq_pos_of_pos hn_pos))

/-- Telescoping on Finset.range for squared reciprocals. -/
private lemma telescoping_sq_range (K : ℕ) (_hK : K ≥ 2) (m : ℕ) :
    ∑ i ∈ Finset.range m, (1 / ((K : ℚ) - 1 + (i : ℚ)) ^ 2 - 1 / ((K : ℚ) + (i : ℚ)) ^ 2) =
    1 / ((K : ℚ) - 1) ^ 2 - 1 / ((K : ℚ) - 1 + (m : ℚ)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have _h_eq : ((K : ℚ) + (m : ℚ)) ^ 2 = ((K : ℚ) - 1 + ((m : ℚ) + 1)) ^ 2 := by
      ring
    rw [_h_eq]
    have _h_succ : ((m : ℚ) + 1) = ((m + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [_h_succ]
    push_cast
    ring

/-- Telescoping sum of 1/(n-1)² - 1/n² over Finset.Icc K M. -/
lemma telescoping_sq_inv_Icc (K M : ℕ) (_hK : K ≥ 2) (hM : M ≥ K) :
    ∑ n ∈ Finset.Icc K M, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) =
    1 / ((K : ℚ) - 1) ^ 2 - 1 / (M : ℚ) ^ 2 := by
  rw [show Finset.Icc K M = (Finset.range (M - K + 1)).image (fun i => i + K) from by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨hx1, hx2⟩; exact ⟨x - K, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, by omega⟩]
  rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  have _h_eq : ∀ i ∈ Finset.range (M - K + 1),
      (1 / (((i + K : ℕ) : ℚ) - 1) ^ 2 - 1 / ((i + K : ℕ) : ℚ) ^ 2) =
      (1 / ((K : ℚ) - 1 + (i : ℚ)) ^ 2 - 1 / ((K : ℚ) + (i : ℚ)) ^ 2) := by
    intro i _
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [Finset.sum_congr rfl _h_eq, telescoping_sq_range K _hK (M - K + 1)]
  congr 1
  congr 1
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : K ≤ M)]
  ring

/-- For any finite set `S` of naturals all `≥ K` with `K ≥ 2`, the sum of `1 / n^3`
    over `S` is at most `1 / (2 * (K - 1)^2)`. Uses `inv_cube_le_half_telescope`
    and `telescoping_sq_inv_Icc`. -/
lemma finite_sum_inv_cube_sq_le (S : Finset ℕ) (K : ℕ) (hK : K ≥ 2)
    (hS : ∀ n ∈ S, n ≥ K) :
    ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 3 ≤ 1 / (2 * ((K : ℚ) - 1) ^ 2) := by
  by_cases hS_empty : S = ∅
  · rw [hS_empty, Finset.sum_empty]
    positivity
  have h_step1 : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 3 ≤
      ∑ n ∈ S, (1 : ℚ) / 2 * (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) :=
    Finset.sum_le_sum (fun n hn => inv_cube_le_half_telescope n (le_trans hK (hS n hn)))
  have h_step2 : ∑ n ∈ S, (1 : ℚ) / 2 * (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) =
      1 / 2 * ∑ n ∈ S, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) := by
    rw [← Finset.mul_sum]
  have hS_nonempty : S.Nonempty := Finset.nonempty_of_ne_empty hS_empty
  set M := S.max' hS_nonempty with _hM_def
  have hM_mem : M ∈ S := S.max'_mem hS_nonempty
  have hM_ge_K : M ≥ K := hS M hM_mem
  have h_subset : S ⊆ Finset.Icc K M := fun n hn =>
    Finset.mem_Icc.mpr ⟨hS n hn, S.le_max' n hn⟩
  have h_step5 : ∑ n ∈ S, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) ≤
      ∑ n ∈ Finset.Icc K M, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg h_subset
      (fun n hn_Icc _ => sq_inv_sub_nonneg n
        (le_trans hK (Finset.mem_Icc.mp hn_Icc).1))
  have h_step6 : ∑ n ∈ Finset.Icc K M, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) =
      1 / ((K : ℚ) - 1) ^ 2 - 1 / (M : ℚ) ^ 2 :=
    telescoping_sq_inv_Icc K M hK hM_ge_K
  have h_step7 : 1 / ((K : ℚ) - 1) ^ 2 - 1 / (M : ℚ) ^ 2 ≤ 1 / ((K : ℚ) - 1) ^ 2 := by
    linarith [div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (sq_nonneg (M : ℚ))]
  calc ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 3
      ≤ 1 / 2 * ∑ n ∈ S, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) := by linarith [h_step1, h_step2]
    _ ≤ 1 / 2 * (1 / ((K : ℚ) - 1) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [h_step5, h_step6, h_step7]
    _ = 1 / (2 * ((K : ℚ) - 1) ^ 2) := by rw [one_div_mul_one_div]

/-! ### Weierstrass Product Inequality -/

/-- For xᵢ ≥ 0 with ∑ xᵢ < 1: ∏(1 + xᵢ) ≤ 1/(1 - ∑ xᵢ).
    By Finset induction; key step: x_{k+1} · S_k + x_{k+1}² ≥ 0. -/
lemma prod_one_plus_le_inv {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (x : ι → ℚ) (hx : ∀ i ∈ S, 0 ≤ x i)
    (hsum : ∑ i ∈ S, x i < 1) :
    ∏ i ∈ S, (1 + x i) ≤ 1 / (1 - ∑ i ∈ S, x i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have _hxa_nn : 0 ≤ x a := hx a (Finset.mem_insert_self a s')
    have _hx' : ∀ i ∈ s', 0 ≤ x i :=
      fun i hi => hx i (Finset.mem_insert_of_mem hi)
    set S' := ∑ i ∈ s', x i
    have _hS'_nn : 0 ≤ S' := Finset.sum_nonneg (fun i hi => _hx' i hi)
    have _hsum_eq : ∑ i ∈ insert a s', x i = x a + S' := Finset.sum_insert ha
    have _h_sum' : S' < 1 := by linarith [_hsum_eq ▸ hsum]
    have _ih_applied := ih _hx' _h_sum'
    have _h1_sub_S' : 0 < 1 - S' := by linarith
    have _h1_sub_sum : 0 < 1 - (x a + S') := by linarith [_hsum_eq ▸ hsum]
    have _h1 : (1 + x a) * ∏ i ∈ s', (1 + x i) ≤ (1 + x a) * (1 / (1 - S')) :=
      mul_le_mul_of_nonneg_left _ih_applied (by linarith)
    have _h2 : (1 + x a) * (1 / (1 - S')) ≤ 1 / (1 - (x a + S')) := by
      rw [mul_one_div, div_le_div_iff₀ _h1_sub_S' _h1_sub_sum]
      nlinarith [mul_nonneg _hxa_nn _hS'_nn, sq_nonneg (x a)]
    linarith

/-! ### Parametric Correction Factor Assembly -/

/-- For any `K ≥ 3` and any finite set `S` of naturals all `≥ K`,
    `∏ p ∈ S, p^3 / (p^3 - 1) < (K - 1)^2 / ((K - 1)^2 - 1)`. -/
lemma cube_correction_factor_lt (K : ℕ) (hK : K ≥ 3) (S : Finset ℕ) (hS : ∀ p ∈ S, p ≥ K) :
    ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) <
      ((K : ℚ) - 1) ^ 2 / (((K : ℚ) - 1) ^ 2 - 1) := by
  have hK_q : (3 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
  have hKm1_sq_gt1 : (1 : ℚ) < ((K : ℚ) - 1) ^ 2 := by nlinarith
  have hKm1_sq_pos : (0 : ℚ) < ((K : ℚ) - 1) ^ 2 := by linarith
  have hKm1_sub_pos : (0 : ℚ) < ((K : ℚ) - 1) ^ 2 - 1 := by linarith
  by_cases hS_empty : S = ∅
  · rw [hS_empty, Finset.prod_empty, one_lt_div hKm1_sub_pos]
    linarith
  have h_rewrite : ∀ p ∈ S, (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) = 1 + 1 / ((p : ℚ) ^ 3 - 1) := by
    intro p hp
    have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
      calc (1 : ℚ) < (2 : ℚ) ^ 3 := by norm_num
        _ ≤ (p : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by have := hS p hp; omega : 2 ≤ p)) 3
    have _h_sub_pos : (0 : ℚ) < (p : ℚ) ^ 3 - 1 := by linarith
    field_simp
    ring
  rw [Finset.prod_congr rfl h_rewrite]
  have h_sum_bound : ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) < 1 / ((K : ℚ) - 1) ^ 2 := by
    have h_each_lt : ∀ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) < 2 / (p : ℚ) ^ 3 :=
      fun p hp => reciprocal_cube_comparison p (by have := hS p hp; omega)
    have h_2sum_eq : ∀ p ∈ S, (2 : ℚ) / (p : ℚ) ^ 3 = 2 * (1 / (p : ℚ) ^ 3) :=
      fun p _ => by ring
    have h_sum_lt : ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) <
        ∑ p ∈ S, 2 * (1 / (p : ℚ) ^ 3) := by
      apply Finset.sum_lt_sum
      · intro p hp; exact le_of_lt (by rw [← h_2sum_eq p hp]; exact h_each_lt p hp)
      · obtain ⟨q, hq⟩ := Finset.nonempty_of_ne_empty hS_empty
        exact ⟨q, hq, by rw [← h_2sum_eq q hq]; exact h_each_lt q hq⟩
    have h_factor : ∑ p ∈ S, 2 * (1 / (p : ℚ) ^ 3) = 2 * ∑ p ∈ S, 1 / (p : ℚ) ^ 3 :=
      (Finset.mul_sum S (fun p => 1 / (p : ℚ) ^ 3) 2).symm
    have h_cube_bound := finite_sum_inv_cube_sq_le S K (by omega) hS
    have h_two_mul : 2 * (1 / (2 * ((K : ℚ) - 1) ^ 2)) = 1 / ((K : ℚ) - 1) ^ 2 := by
      field_simp [ne_of_gt hKm1_sq_pos]
    linarith [h_sum_lt, h_factor, h_cube_bound, h_two_mul]
  have h_inv_lt1 : 1 / ((K : ℚ) - 1) ^ 2 < 1 := by
    rw [div_lt_one hKm1_sq_pos]; exact hKm1_sq_gt1
  have h_sum_lt_1 : ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) < 1 := lt_trans h_sum_bound h_inv_lt1
  have h_nn : ∀ p ∈ S, (0 : ℚ) ≤ 1 / ((p : ℚ) ^ 3 - 1) := by
    intro p hp
    apply div_nonneg (by norm_num : (0 : ℚ) ≤ 1)
    have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
      calc (1 : ℚ) < (2 : ℚ) ^ 3 := by norm_num
        _ ≤ (p : ℚ) ^ 3 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by have := hS p hp; omega : 2 ≤ p)) 3
    linarith [hp3_gt1]
  have h_prod := prod_one_plus_le_inv S (fun p => 1 / ((p : ℚ) ^ 3 - 1)) h_nn h_sum_lt_1
  have h_denom_gt : 1 - 1 / ((K : ℚ) - 1) ^ 2 < 1 - ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) := by
    linarith [h_sum_bound]
  have h_denom_pos : (0 : ℚ) < 1 - 1 / ((K : ℚ) - 1) ^ 2 := by linarith [h_inv_lt1]
  have h_inv_lt : 1 / (1 - ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1)) <
      1 / (1 - 1 / ((K : ℚ) - 1) ^ 2) :=
    one_div_lt_one_div_of_lt h_denom_pos h_denom_gt
  have h_rhs_eq : 1 / (1 - 1 / ((K : ℚ) - 1) ^ 2) =
      ((K : ℚ) - 1) ^ 2 / (((K : ℚ) - 1) ^ 2 - 1) := by
    have h1 : (1 : ℚ) - 1 / ((K : ℚ) - 1) ^ 2 = (((K : ℚ) - 1) ^ 2 - 1) / ((K : ℚ) - 1) ^ 2 := by
      rw [sub_div, div_self (ne_of_gt hKm1_sq_pos)]
    rw [h1, one_div_div]
  linarith [h_prod, h_inv_lt, h_rhs_eq]

/-- Parametric correction factor telescoping bound: for `K ≥ 3`, exponent lower bound `k ≥ 2`,
    and any finite set `S` of naturals `p ≥ K` with `v p ≥ k`,
    `∏ p ∈ S, p^(v p + 1) / (p^(v p + 1) - 1) < (K - 1)^2 / ((K - 1)^2 - 1)`. -/
lemma correction_factor_telescoping (K k : ℕ) (hK : K ≥ 3) (hk : k ≥ 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ≥ K)
    (v : ℕ → ℕ) (hv : ∀ p ∈ S, v p ≥ k) :
    ∏ p ∈ S, ((p ^ (v p + 1) : ℚ) / (p ^ (v p + 1) - 1)) <
      ((K : ℚ) - 1) ^ 2 / (((K : ℚ) - 1) ^ 2 - 1) := by
  have h_bound : ∏ p ∈ S, ((p ^ (v p + 1) : ℚ) / (p ^ (v p + 1) - 1)) ≤
      ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have hp_pos : (0 : ℚ) < (p : ℚ) := by
        have := hS p hp
        exact_mod_cast (by omega : 0 < p)
      have h_pow_pos : (0 : ℚ) < (p : ℚ) ^ (v p + 1) := pow_pos hp_pos _
      have _h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (v p + 1) := by
        have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by have := hS p hp; omega : 1 < p)
        calc (1 : ℚ) < (p : ℚ) := hp_gt1
          _ = (p : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℚ) ^ (v p + 1) := pow_le_pow_right₀ (le_of_lt hp_gt1) (by omega)
      exact le_of_lt (div_pos h_pow_pos (by linarith))
    · intro p hp
      exact cube_reciprocal_mono p (by have := hS p hp; omega) (v p) 2 (by have := hv p hp; omega)
  calc ∏ p ∈ S, ((p ^ (v p + 1) : ℚ) / (p ^ (v p + 1) - 1))
      ≤ ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) := h_bound
    _ < ((K : ℚ) - 1) ^ 2 / (((K : ℚ) - 1) ^ 2 - 1) := cube_correction_factor_lt K hK S hS

/-! ### Absolute Correction Factor Bound -/

/-- For `K ≥ 2`, `p ≥ K`, and `v ≥ k`,
    `p^(v+1) / (p^(v+1) - 1) ≤ K^(k+1) / (K^(k+1) - 1)`. -/
lemma correction_factor_le_cube {K p v k : ℕ} (hK : K ≥ 2) (hp : p ≥ K) (hv : v ≥ k) :
    (p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1) ≤ (K : ℚ) ^ (k + 1) / ((K : ℚ) ^ (k + 1) - 1) := by
  have hK_ge1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast (by omega : 1 ≤ K)
  have hK_gt1 : (1 : ℚ) < (K : ℚ) ^ (k + 1) := by
    calc (1 : ℚ) < (2 : ℚ) := by norm_num
      _ ≤ (K : ℚ) := by exact_mod_cast hK
      _ = (K : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (K : ℚ) ^ (k + 1) := pow_le_pow_right₀ hK_ge1 (by omega)
  have h_pvp1_ge : (K : ℚ) ^ (k + 1) ≤ (p : ℚ) ^ (v + 1) := by
    calc (K : ℚ) ^ (k + 1)
        ≤ (K : ℚ) ^ (v + 1) := pow_le_pow_right₀ hK_ge1 (by omega)
      _ ≤ (p : ℚ) ^ (v + 1) := pow_le_pow_left₀ (by linarith) (by exact_mod_cast hp) _
  exact div_pred_antitone hK_gt1 h_pvp1_ge


end NumberTheory.RationalBounds
