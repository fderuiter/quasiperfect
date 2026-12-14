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
import NumberTheory.Constants
import NumberTheory.Attributes
/-!
# Pure Rational Bounds

Standalone pure-ℚ module providing correction factor bounds for the
abundancy analysis. No QPN hypothesis — purely algebraic over ℚ.

## Contents
- **Anti-monotonicity**: `div_pred_antitone` — x/(x-1) is decreasing
- **Cube reduction**: p^{v+1}/(p^{v+1}-1) ≤ p³/(p³-1) for p ≥ 7, v ≥ 2
- **Reciprocal comparison**: 1/(p³-1) < 2/p³ for p ≥ 2
- **Telescoping sums**: ∑ 1/n³ ≤ 1/72 via squared-reciprocal telescope
- **Weierstrass product**: ∏(1+xᵢ) ≤ 1/(1-∑xᵢ)
- **Correction factor assembly**: C < 36/35
- **Weierstrass inverse**: ∏ 1/(1-xᵢ) ≤ 1/(1-∑xᵢ)
- **Tail bound**: correction factor over primes ≥ 62 is ≤ 7442/7441
-/

namespace UALBF.Pure.RationalBounds

open Finset


/-! ### Anti-Monotonicity of x/(x-1) -/

/-- x/(x-1) is anti-monotone: if 1 < a ≤ b then b/(b-1) ≤ a/(a-1). -/
lemma div_pred_antitone {a b : ℚ} (ha : 1 < a) (hab : a ≤ b) :
    b / (b - 1) ≤ a / (a - 1) := by
  have ha_sub : (0 : ℚ) < a - 1 := by linarith
  have hb_sub : (0 : ℚ) < b - 1 := by linarith
  rw [div_le_div_iff₀ hb_sub ha_sub]
  nlinarith

/-- For p ≥ 7 and v ≥ 2:
    p^{v+1}/(p^{v+1}-1) ≤ p³/(p³-1), since x/(x-1) is decreasing. -/
lemma cube_reciprocal_mono (p : ℕ) (hp : p ≥ 7) (v : ℕ) (hv : v ≥ 2) :
    (p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1) ≤ (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) := by
  have _hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
    calc (1 : ℚ) < (7 : ℚ) ^ 3 := by norm_num
      _ ≤ (p : ℚ) ^ 3 := by
          apply pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 7)
          exact_mod_cast hp
  have h_le : (p : ℚ) ^ 3 ≤ (p : ℚ) ^ (v + 1) := by
    apply pow_le_pow_right₀
    · exact_mod_cast (by omega : 1 ≤ p)
    · omega
  exact div_pred_antitone _hp3_gt1 h_le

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
private lemma inv_cube_le_half_telescope (n : ℕ) (hn : n ≥ 2) :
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
private lemma sq_inv_sub_nonneg (n : ℕ) (hn : n ≥ 2) :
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
private lemma telescoping_sq_inv_Icc (K M : ℕ) (_hK : K ≥ 2) (hM : M ≥ K) :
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

/-- ∑_{n∈S} 1/n³ ≤ 1/72 for any finite set S of distinct naturals all ≥ 7. -/
lemma finset_sum_cube_reciprocal_bound (S : Finset ℕ) (hS : ∀ n ∈ S, n ≥ 7) :
    ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 3 ≤ 1 / 72 := by
  by_cases hS_empty : S = ∅
  · rw [hS_empty, Finset.sum_empty]; norm_num
  have h_step1 : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 3 ≤
      ∑ n ∈ S, (1 : ℚ) / 2 * (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) :=
    Finset.sum_le_sum (fun n hn => inv_cube_le_half_telescope n (le_trans (by norm_num : 2 ≤ 7) (hS n hn)))
  have h_step2 : ∑ n ∈ S, (1 : ℚ) / 2 * (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) =
      1 / 2 * ∑ n ∈ S, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) := by
    rw [← Finset.mul_sum]
  have hS_nonempty : S.Nonempty := Finset.nonempty_of_ne_empty hS_empty
  set M := S.max' hS_nonempty with _hM_def
  have hM_mem : M ∈ S := S.max'_mem hS_nonempty
  have hM_ge_7 : M ≥ 7 := hS M hM_mem
  have h_subset : S ⊆ Finset.Icc 7 M := fun n hn =>
    Finset.mem_Icc.mpr ⟨hS n hn, S.le_max' n hn⟩
  have h_step5 : ∑ n ∈ S, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) ≤
      ∑ n ∈ Finset.Icc 7 M, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg h_subset
      (fun n hn_Icc _ => sq_inv_sub_nonneg n
        (le_trans (by norm_num : 2 ≤ 7) (Finset.mem_Icc.mp hn_Icc).1))
  have h_step6 : ∑ n ∈ Finset.Icc 7 M, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) =
      1 / ((7 : ℚ) - 1) ^ 2 - 1 / (M : ℚ) ^ 2 :=
    telescoping_sq_inv_Icc 7 M (by norm_num) hM_ge_7
  have h_step7 : 1 / ((7 : ℚ) - 1) ^ 2 - 1 / (M : ℚ) ^ 2 ≤ 1 / 36 := by
    have : 1 / ((7 : ℚ) - 1) ^ 2 = 1 / 36 := by norm_num
    rw [this]
    linarith [div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (sq_nonneg (M : ℚ))]
  calc ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 3
      ≤ 1 / 2 * ∑ n ∈ S, (1 / ((n : ℚ) - 1) ^ 2 - 1 / (n : ℚ) ^ 2) := by linarith [h_step1, h_step2]
    _ ≤ 1 / 2 * (1 / 36) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [h_step5, h_step6, h_step7]
    _ = 1 / 72 := by norm_num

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

/-! ### Correction Factor Assembly: C < 36/35 -/

/-- For any finite set S of primes ≥ 7:
    ∏_{p∈S} p³/(p³-1) < 36/35. -/
lemma cube_correction_factor_lt (S : Finset ℕ) (hS : ∀ p ∈ S, p ≥ 7) :
    ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) < 36 / 35 := by
  by_cases hS_empty : S = ∅
  · rw [hS_empty, Finset.prod_empty]; norm_num
  have h_rewrite : ∀ p ∈ S, (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) = 1 + 1 / ((p : ℚ) ^ 3 - 1) := by
    intro p hp
    have _hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
      calc (1 : ℚ) < (7 : ℚ) ^ 3 := by norm_num
        _ ≤ (p : ℚ) ^ 3 := by
            apply pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 7)
            exact_mod_cast (hS p hp)
    have _h_sub_pos : (0 : ℚ) < (p : ℚ) ^ 3 - 1 := by linarith
    field_simp
    ring
  rw [Finset.prod_congr rfl h_rewrite]
  -- Show ∑ 1/(p³-1) < 1/36
  have h_sum_bound : ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) < 1 / 36 := by
    have _h_each_le : ∀ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) ≤ 2 / (p : ℚ) ^ 3 :=
      fun p hp => le_of_lt (reciprocal_cube_comparison p (le_trans (by norm_num : 2 ≤ 7) (hS p hp)))
    have h_each_lt : ∀ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) < 2 / (p : ℚ) ^ 3 :=
      fun p hp => reciprocal_cube_comparison p (le_trans (by norm_num : 2 ≤ 7) (hS p hp))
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
    have h_cube_bound := finset_sum_cube_reciprocal_bound S hS
    linarith [h_sum_lt, h_factor, h_cube_bound]
  have h_sum_lt_1 : ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) < 1 := by linarith [h_sum_bound]
  have h_nn : ∀ p ∈ S, (0 : ℚ) ≤ 1 / ((p : ℚ) ^ 3 - 1) := by
    intro p hp
    apply div_nonneg (by norm_num : (0 : ℚ) ≤ 1)
    have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
      calc (1 : ℚ) < (7 : ℚ) ^ 3 := by norm_num
        _ ≤ (p : ℚ) ^ 3 := by
            apply pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 7)
            exact_mod_cast (hS p hp)
    linarith [hp3_gt1]
  have h_prod := prod_one_plus_le_inv S (fun p => 1 / ((p : ℚ) ^ 3 - 1)) h_nn h_sum_lt_1
  have h_denom_gt : 35 / 36 < 1 - ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) := by linarith [h_sum_bound]
  have h_denom_pos : (0 : ℚ) < 1 - ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1) := by linarith [h_sum_bound]
  have h_inv_lt : 1 / (1 - ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) ^ 3 - 1)) < 36 / 35 := by
    rw [div_lt_div_iff₀ h_denom_pos (by norm_num : (0 : ℚ) < 35)]
    nlinarith [h_denom_gt]
  linarith [h_prod, h_inv_lt]

/-- The correction factor ∏ p^{v+1}/(p^{v+1}-1) < 36/35
    for primes ≥ 7 with exponents ≥ 2. -/
lemma correction_factor_telescoping (S : Finset ℕ)
    (hS_ge7 : ∀ p ∈ S, p ≥ 7)
    (v : ℕ → ℕ) (hv : ∀ p ∈ S, v p ≥ 2) :
    ∏ p ∈ S, ((p ^ (v p + 1) : ℚ) / (p ^ (v p + 1) - 1)) < 36 / 35 := by
  have h_bound : ∏ p ∈ S, ((p ^ (v p + 1) : ℚ) / (p ^ (v p + 1) - 1)) ≤
      ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have hp_pos : (0 : ℚ) < (p : ℚ) := by
        have := hS_ge7 p hp
        exact_mod_cast (by omega : 0 < p)
      have h_pow_pos : (0 : ℚ) < (p : ℚ) ^ (v p + 1) := pow_pos hp_pos _
      have _h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (v p + 1) := by
        have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (by have := hS_ge7 p hp; omega : 1 < p)
        calc (1 : ℚ) < (p : ℚ) := hp_gt1
          _ = (p : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℚ) ^ (v p + 1) := by
              apply pow_le_pow_right₀
              · exact le_of_lt (by linarith)
              · omega
      exact le_of_lt (div_pos h_pow_pos (by linarith))
    · intro p hp
      exact cube_reciprocal_mono p (hS_ge7 p hp) (v p) (hv p hp)
  calc ∏ p ∈ S, ((p ^ (v p + 1) : ℚ) / (p ^ (v p + 1) - 1))
      ≤ ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) := h_bound
    _ < 36 / 35 := cube_correction_factor_lt S hS_ge7

/-! ### Absolute Correction Factor Bound: ≤ 343/342 -/

/-- For p ≥ 7 and v ≥ 2, the correction factor p^{v+1}/(p^{v+1}-1) ≤ 343/342. -/

lemma correction_factor_le_cube {p v : ℕ} (hp : p ≥ 7) (hv : v ≥ 2) :
    (p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1) ≤ 343 / 342 := by
  have _hp_ge : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have hv1_ge : v + 1 ≥ 3 := by omega
  -- p^(v+1) ≥ 7^3 = 343
  have h_pvp1_ge : (343 : ℚ) ≤ (p : ℚ) ^ (v + 1) := by
    calc (343 : ℚ) = (7 : ℚ) ^ 3 := by norm_num
      _ ≤ (7 : ℚ) ^ (v + 1) := by
          exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 7) hv1_ge
      _ ≤ (p : ℚ) ^ (v + 1) := by
          exact pow_le_pow_left₀ (by linarith : (0 : ℚ) ≤ 7) _hp_ge _
  -- Now 343 ≤ p^(v+1), so p^(v+1)/(p^(v+1)-1) ≤ 343/(343-1) = 343/342
  have _h_343_pos : (0 : ℚ) < 343 := by norm_num
  have _h_pvp1_pos : (0 : ℚ) < (p : ℚ) ^ (v + 1) := by linarith
  -- Use div_pred_antitone but the output has (343 - 1), we need to show 343 - 1 = 342
  have _h_eq : (343 : ℚ) - 1 = 342 := by norm_num
  have h_result := div_pred_antitone (by norm_num : (1 : ℚ) < 343) h_pvp1_ge
  rwa [_h_eq] at h_result

/-! ### Head product: primes 7 through 61 -/

/-- Product of p^3/(p^3-1) for the 15 primes 7,11,...,61 is < 10048/10000.
    The exact product ≈ 1.004716..., and 10048/10000 = 1.0048. -/

lemma head_product_bound :
    (343 : ℚ) / 342 * (1331 / 1330) * (2197 / 2196) * (4913 / 4912) *
    (6859 / 6858) * (12167 / 12166) * (24389 / 24388) * (29791 / 29790) *
    (50653 / 50652) * (68921 / 68920) * (79507 / 79506) * (103823 / 103822) *
    (148877 / 148876) * (205379 / 205378) * (226981 / 226980) < 10048 / (UALBF.Manifest.EULER_CEILING_DEN : ℚ) := by
  norm_num [UALBF.Manifest.EULER_CEILING_DEN]

/-! ### Weierstrass Inverse Product Inequality -/

/-- For 0 < x_i < 1 with sum x_i < 1:
    prod 1/(1-x_i) ≤ 1/(1 - sum x_i).
    Proof by Finset induction; the key step uses x_{n+1} * S_n ≥ 0. -/

lemma prod_inv_one_sub_le (s : Finset ℕ) (x : ℕ → ℚ)
    (hx_pos : ∀ i ∈ s, 0 < x i) (hx_lt : ∀ i ∈ s, x i < 1)
    (h_sum : ∑ i ∈ s, x i < 1) :
    ∏ i ∈ s, (1 / (1 - x i)) ≤ 1 / (1 - ∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have _hxa_pos : 0 < x a := hx_pos a (Finset.mem_insert_self a s')
    have _hxa_lt : x a < 1 := hx_lt a (Finset.mem_insert_self a s')
    have _hx_pos' : ∀ i ∈ s', 0 < x i :=
      fun i hi => hx_pos i (Finset.mem_insert_of_mem hi)
    have _hx_lt' : ∀ i ∈ s', x i < 1 :=
      fun i hi => hx_lt i (Finset.mem_insert_of_mem hi)
    have _h_sum_eq : ∑ i ∈ insert a s', x i = x a + ∑ i ∈ s', x i :=
      Finset.sum_insert ha
    have _h_sum' : ∑ i ∈ s', x i < 1 := by linarith
    have _ih_applied := ih _hx_pos' _hx_lt' _h_sum'
    set S' := ∑ i ∈ s', x i
    have _hS'_pos : 0 ≤ S' := Finset.sum_nonneg (fun i hi => le_of_lt (_hx_pos' i hi))
    have _h1_sub_xa : 0 < 1 - x a := by linarith
    have h1_sub_S' : 0 < 1 - S' := by linarith
    have h1_sub_sum : 0 < 1 - (x a + S') := by linarith
    have h_step1 : (1 / (1 - x a)) * (∏ i ∈ s', 1 / (1 - x i)) ≤
        (1 / (1 - x a)) * (1 / (1 - S')) :=
      mul_le_mul_of_nonneg_left _ih_applied (le_of_lt (div_pos one_pos _h1_sub_xa))
    have h_step2 : (1 / (1 - x a)) * (1 / (1 - S')) = 1 / ((1 - x a) * (1 - S')) := by
      rw [_root_.div_mul_div_comm, one_mul]
    have _h_step3 : 1 - (x a + S') ≤ (1 - x a) * (1 - S') := by
      nlinarith [mul_nonneg (le_of_lt _hxa_pos) _hS'_pos]
    have _h_denom_pos : 0 < (1 - x a) * (1 - S') := mul_pos _h1_sub_xa h1_sub_S'
    have h_step4 : 1 / ((1 - x a) * (1 - S')) ≤ 1 / (1 - (x a + S')) := by
      rw [div_le_div_iff₀ _h_denom_pos h1_sub_sum]
      nlinarith [mul_nonneg (le_of_lt _hxa_pos) _hS'_pos]
    linarith [h_step1, h_step2, h_step4]

/-! ### Per-Element Bound: 1/n³ ≤ 1/(n(n-1)) -/

/-- For n ≥ 2: 1/n^3 ≤ 1/(n*(n-1)).
    This follows from n*(n-1) ≤ n^3 for n ≥ 1. -/
lemma inv_cube_le_inv_mul_pred (n : ℕ) (hn : n ≥ 2) :
    (1 : ℚ) / (n : ℚ) ^ 3 ≤ 1 / ((n : ℚ) * ((n : ℚ) - 1)) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hn_sub : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have h_denom1 : (0 : ℚ) < (n : ℚ) * ((n : ℚ) - 1) := mul_pos hn_pos hn_sub
  have h_denom2 : (0 : ℚ) < (n : ℚ) ^ 3 := pow_pos hn_pos 3
  rw [div_le_div_iff₀ h_denom2 h_denom1]
  simp only [one_mul]
  nlinarith [sq_nonneg ((n : ℚ) - 1)]

/-- 1/(n*(n-1)) = 1/(n-1) - 1/n (partial fractions). -/
lemma inv_mul_pred_eq_sub (n : ℕ) (hn : n ≥ 2) :
    (1 : ℚ) / ((n : ℚ) * ((n : ℚ) - 1)) = 1 / ((n : ℚ) - 1) - 1 / (n : ℚ) := by
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hn_sub : (0 : ℚ) < (n : ℚ) - 1 := by
    have : (1 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  field_simp
  ring

/-- Telescoping ∑_{i less than n} (1/(K-1+i) - 1/(K+i)) = 1/(K-1) - 1/(K-1+n). -/

private lemma telescoping_inv_range (K n : ℕ) (_hK : K ≥ 2) :
    ∑ i ∈ Finset.range n, ((1 : ℚ) / ((K : ℚ) - 1 + i) - 1 / ((K : ℚ) + i)) =
    1 / ((K : ℚ) - 1) - 1 / ((K : ℚ) - 1 + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have _hK_pos : (0 : ℚ) < (K : ℚ) - 1 := by
      have : (2 : ℚ) ≤ (K : ℚ) := by exact_mod_cast _hK
      linarith
    have _hn_nn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    have _h1 : (0 : ℚ) < (K : ℚ) - 1 + ↑n := by linarith
    have _h2 : (0 : ℚ) < (K : ℚ) + ↑n := by linarith
    have _h3 : (0 : ℚ) < (K : ℚ) - 1 + (↑n + 1) := by linarith
    field_simp
    push_cast
    ring

/-- Sum of (1/(n-1) - 1/n) over Finset.Icc K M equals 1/(K-1) - 1/M. -/
private lemma telescoping_inv_Icc (K M : ℕ) (_hK : K ≥ 2) (hM : M ≥ K) :
    ∑ n ∈ Finset.Icc K M, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)) =
    1 / ((K : ℚ) - 1) - 1 / (M : ℚ) := by
  -- Reindex via image
  rw [show Finset.Icc K M = (Finset.range (M - K + 1)).image (fun i => i + K) from by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨hx1, hx2⟩; exact ⟨x - K, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, by omega⟩]
  rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  -- Rewrite each term
  have _h_eq : ∀ i ∈ Finset.range (M - K + 1),
      ((1 : ℚ) / (((i + K : ℕ) : ℚ) - 1) - 1 / ((i + K : ℕ) : ℚ)) =
      (1 / ((K : ℚ) - 1 + (i : ℚ)) - 1 / ((K : ℚ) + (i : ℚ))) := by
    intro i _
    congr 1 <;> (congr 1; push_cast; ring)
  rw [Finset.sum_congr rfl _h_eq, telescoping_inv_range K (M - K + 1) _hK]
  congr 1
  show 1 / ((K : ℚ) - 1 + ↑(M - K + 1)) = 1 / (M : ℚ)
  congr 1
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : K ≤ M)]
  ring

/-- The partial fraction term 1/(n-1) - 1/n is nonneg for n ≥ 2. -/
private lemma inv_sub_inv_nonneg (n : ℕ) (hn : n ≥ 2) :
    (0 : ℚ) ≤ 1 / ((n : ℚ) - 1) - 1 / (n : ℚ) := by
  rw [← inv_mul_pred_eq_sub n hn]
  apply div_nonneg (by norm_num : (0 : ℚ) ≤ 1)
  apply mul_nonneg
  · positivity
  · have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith

/-- For any finite set S of naturals all ≥ K with K ≥ 2, the sum of 1/n^3
    over S is at most 1/(K-1). Uses 1/n^3 ≤ 1/(n(n-1)) = 1/(n-1) - 1/n,
    then embeds S into Finset.Icc K (max S) and telescopes. -/
lemma finite_sum_inv_cube_le (S : Finset ℕ) (K : ℕ) (_hK : K ≥ 2)
    (hS : ∀ n ∈ S, n ≥ K) :
    ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 3 ≤ 1 / ((K : ℚ) - 1) := by
  -- Handle empty set
  by_cases hS_empty : S = ∅
  · rw [hS_empty]
    simp only [sum_empty]
    apply div_nonneg (by norm_num)
    have : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast (by omega : 1 ≤ K)
    linarith
  -- Step 1: Bound each 1/n^3 ≤ 1/(n(n-1))
  have h_step1 : ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 3 ≤
      ∑ n ∈ S, (1 : ℚ) / ((n : ℚ) * ((n : ℚ) - 1)) :=
    Finset.sum_le_sum (fun n hn => inv_cube_le_inv_mul_pred n (le_trans _hK (hS n hn)))
  -- Step 2: Rewrite 1/(n(n-1)) = 1/(n-1) - 1/n
  have h_step2 : ∑ n ∈ S, (1 : ℚ) / ((n : ℚ) * ((n : ℚ) - 1)) =
      ∑ n ∈ S, (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) :=
    Finset.sum_congr rfl (fun n hn => inv_mul_pred_eq_sub n (le_trans _hK (hS n hn)))
  -- Step 3: Get M = max element of S
  have hS_nonempty : S.Nonempty := Finset.nonempty_of_ne_empty hS_empty
  set M := S.max' hS_nonempty with _hM_def
  have hM_mem : M ∈ S := Finset.max'_mem S hS_nonempty
  have hM_ge_K : M ≥ K := hS M hM_mem
  -- Step 4: S ⊆ Finset.Icc K M
  have h_subset : S ⊆ Finset.Icc K M := fun n hn =>
    Finset.mem_Icc.mpr ⟨hS n hn, Finset.le_max' S n hn⟩
  -- Step 5: Bound by sum over Icc K M (all terms nonneg)
  have h_step5 : ∑ n ∈ S, (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) ≤
      ∑ n ∈ Finset.Icc K M, (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg h_subset
      (fun n hn_Icc _ => inv_sub_inv_nonneg n
        (le_trans _hK (Finset.mem_Icc.mp hn_Icc).1))
  -- Step 6: Telescoping
  have h_step6 : ∑ n ∈ Finset.Icc K M, (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) =
      1 / ((K : ℚ) - 1) - 1 / (M : ℚ) :=
    telescoping_inv_Icc K M _hK hM_ge_K
  -- Step 7: 1/(K-1) - 1/M ≤ 1/(K-1)
  have h_step7 : 1 / ((K : ℚ) - 1) - 1 / (M : ℚ) ≤ 1 / ((K : ℚ) - 1) := by
    linarith [div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (Nat.cast_nonneg M)]
  -- Chain everything
  calc ∑ n ∈ S, (1 : ℚ) / (n : ℚ) ^ 3
      ≤ ∑ n ∈ S, 1 / ((n : ℚ) * ((n : ℚ) - 1)) := h_step1
    _ = ∑ n ∈ S, (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) := h_step2
    _ ≤ ∑ n ∈ Finset.Icc K M, (1 / ((n : ℚ) - 1) - 1 / (n : ℚ)) := h_step5
    _ = 1 / ((K : ℚ) - 1) - 1 / (M : ℚ) := h_step6
    _ ≤ 1 / ((K : ℚ) - 1) := h_step7

/-- For any finite set S of naturals all ≥ K with K ≥ 2, the sum of 1/n^3
    over S is at most 1 / (2 * (K - 1)^2). Uses `inv_cube_le_half_telescope`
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

/-! ### Mod-6 Prime Tail Bounds (Layer 1) -/

/-- Mod-6 pair telescoping inequality: for all `j ≥ 2`,
    `1 / (6j - 1)^3 + 1 / (6j + 1)^3 ≤ (1 / 6) * (1 / (6(j - 1))^2 - 1 / (6j)^2)`.
    Shifting `j = u + 2` (`u ≥ 0`) yields a degree-6 polynomial numerator with strictly
    positive coefficients. -/
@[ualbf_core_theorem]
theorem mod6_pair_inv_cube_le_telescope (j : ℕ) (hj : j ≥ 2) :
    (1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3 + 1 / (6 * (j : ℚ) + 1) ^ 3 ≤
      (1 : ℚ) / 6 * (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) := by
  set u : ℚ := (j : ℚ) - 2
  have hu : (0 : ℚ) ≤ u := by
    have hjq : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
    linarith
  have hj_eq : (j : ℚ) = u + 2 := by ring
  have h1 : (0 : ℚ) < 6 * (j : ℚ) - 1 := by rw [hj_eq]; linarith
  have h2 : (0 : ℚ) < 6 * (j : ℚ) + 1 := by rw [hj_eq]; linarith
  have h3 : (0 : ℚ) < 6 * ((j : ℚ) - 1) := by rw [hj_eq]; linarith
  have h4 : (0 : ℚ) < 6 * (j : ℚ) := by rw [hj_eq]; linarith
  rw [← sub_nonneg]
  have h_eq :
      (1 : ℚ) / 6 * (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) -
        (1 / (6 * (j : ℚ) - 1) ^ 3 + 1 / (6 * (j : ℚ) + 1) ^ 3) =
      (5724429 + 18695662 * u + 25304292 * u ^ 2 + 18188280 * u ^ 3 +
        7328880 * u ^ 4 + 1570752 * u ^ 5 + 139968 * u ^ 6) /
      (216 * ((j : ℚ) - 1) ^ 2 * (j : ℚ) ^ 2 *
        (6 * (j : ℚ) - 1) ^ 3 * (6 * (j : ℚ) + 1) ^ 3) := by
    have h1' : (6 * (j : ℚ) - 1) ≠ 0 := ne_of_gt h1
    have h2' : (6 * (j : ℚ) + 1) ≠ 0 := ne_of_gt h2
    have h3' : ((j : ℚ) - 1) ≠ 0 := by linarith
    have h4' : (j : ℚ) ≠ 0 := by linarith
    field_simp [h1', h2', h3', h4']
    rw [hj_eq]
    ring
  rw [h_eq]
  apply div_nonneg
  · positivity
  · have hj_sub_pos : (0 : ℚ) < (j : ℚ) - 1 := by linarith
    have hj_pos : (0 : ℚ) < (j : ℚ) := by linarith
    positivity

/-- Every prime `p ≥ 5` satisfies `p ≡ 1` or `5 (mod 6)`, hence `p = 6j - 1` or `6j + 1`
    for `j = (p + 1) / 6 ≥ 1`. -/
lemma prime_ge_5_mod6 (p : ℕ) (hp : Nat.Prime p) (hp5 : p ≥ 5) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ (2 ∣ p) := by
    intro h2p
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  have h3 : ¬ (3 ∣ p) := by
    intro h3p
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
    omega
  omega

/-- Telescoping sum over `Finset.Icc K M` for `1 / (6(j - 1))^2 - 1 / (6j)^2`. -/
private lemma telescoping_mod6_sq_inv_Icc (K M : ℕ) (hK : K ≥ 2) (hKM : K ≤ M) :
    ∑ j ∈ Finset.Icc K M, (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) =
      1 / (6 * ((K : ℚ) - 1)) ^ 2 - 1 / (6 * (M : ℚ)) ^ 2 := by
  have h_scale :
      ∑ j ∈ Finset.Icc K M, (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) =
        (1 / 36 : ℚ) * ∑ j ∈ Finset.Icc K M, (1 / ((j : ℚ) - 1) ^ 2 - 1 / (j : ℚ) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow, div_mul_eq_div_div]
    ring
  rw [h_scale, telescoping_sq_inv_Icc K M hK hKM]
  simp only [mul_pow, div_mul_eq_div_div]
  ring

/-- For any finite set `S` of primes all `≥ 6 * K + 5` with `K ≥ 1`,
    `∑ p ∈ S, 1 / p^3 ≤ 1 / (6 * (6 * K)^2)`. -/
theorem finite_sum_prime_inv_cube_mod6_le (S : Finset ℕ) (K : ℕ) (hK : K ≥ 1)
    (hS_ge : ∀ p ∈ S, p ≥ 6 * K + 5)
    (hS_prime : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 3 ≤ 1 / (6 * (6 * (K : ℚ)) ^ 2) := by
  by_cases hS_empty : S = ∅
  · rw [hS_empty, Finset.sum_empty]
    positivity
  have hS_nonempty : S.Nonempty := Finset.nonempty_of_ne_empty hS_empty
  set M_p := S.max' hS_nonempty
  set M := (M_p + 1) / 6
  have hM_p_ge : M_p ≥ 6 * K + 5 := hS_ge M_p (S.max'_mem hS_nonempty)
  have hM_ge : M ≥ K + 1 := by omega
  set J := Finset.Icc (K + 1) M
  set S_minus := J.image (fun j => 6 * j - 1)
  set S_plus := J.image (fun j => 6 * j + 1)
  have h_sub : S ⊆ S_minus ∪ S_plus := by
    intro p hp
    have hp_ge := hS_ge p hp
    have hp_le : p ≤ M_p := S.le_max' p hp
    have hp_mod := prime_ge_5_mod6 p (hS_prime p hp) (by omega)
    rw [Finset.mem_union]
    rcases hp_mod with h1 | h5
    · right
      rw [Finset.mem_image]
      refine ⟨p / 6, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · left
      rw [Finset.mem_image]
      refine ⟨p / 6 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have h_disj : Disjoint S_minus S_plus := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨j1, hj1, rfl⟩
    rcases hx2 with ⟨j2, hj2, h_eq⟩
    have hj1_ge : j1 ≥ 1 := by
      have := (Finset.mem_Icc.mp hj1).1
      omega
    omega
  have h_step1 : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 3 ≤
      ∑ p ∈ S_minus ∪ S_plus, (1 : ℚ) / (p : ℚ) ^ 3 :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity)
  have h_step2 : ∑ p ∈ S_minus ∪ S_plus, (1 : ℚ) / (p : ℚ) ^ 3 =
      (∑ p ∈ S_minus, (1 : ℚ) / (p : ℚ) ^ 3) + (∑ p ∈ S_plus, (1 : ℚ) / (p : ℚ) ^ 3) :=
    Finset.sum_union h_disj
  have h_inj_minus : Set.InjOn (fun j : ℕ => 6 * j - 1) (J : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha1 : a ≥ 1 := by have := (Finset.mem_Icc.mp ha).1; omega
    have hb1 : b ≥ 1 := by have := (Finset.mem_Icc.mp hb).1; omega
    omega
  have h_inj_plus : Set.InjOn (fun j : ℕ => 6 * j + 1) (J : Set ℕ) := by
    intro a _ b _ hab
    dsimp only at hab
    omega
  have h_sum_minus : ∑ p ∈ S_minus, (1 : ℚ) / (p : ℚ) ^ 3 =
      ∑ j ∈ J, (1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3 := by
    rw [Finset.sum_image (fun a ha b hb hab => h_inj_minus ha hb hab)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ 6 * j := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [Nat.cast_sub hj1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have h_sum_plus : ∑ p ∈ S_plus, (1 : ℚ) / (p : ℚ) ^ 3 =
      ∑ j ∈ J, (1 : ℚ) / (6 * (j : ℚ) + 1) ^ 3 := by
    rw [Finset.sum_image (fun a ha b hb hab => h_inj_plus ha hb hab)]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rfl
  have h_pair_sum :
      (∑ j ∈ J, (1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3) +
        (∑ j ∈ J, (1 : ℚ) / (6 * (j : ℚ) + 1) ^ 3) =
      ∑ j ∈ J, ((1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3 + 1 / (6 * (j : ℚ) + 1) ^ 3) :=
    (Finset.sum_add_distrib).symm
  have h_tele_le :
      ∑ j ∈ J, ((1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3 + 1 / (6 * (j : ℚ) + 1) ^ 3) ≤
      ∑ j ∈ J, (1 : ℚ) / 6 * (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) :=
    Finset.sum_le_sum (fun j hj =>
      mod6_pair_inv_cube_le_telescope j (by have := (Finset.mem_Icc.mp hj).1; omega))
  have h_tele_eq :
      ∑ j ∈ J, (1 : ℚ) / 6 * (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) =
      (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2 - 1 / (6 * (M : ℚ)) ^ 2) := by
    rw [← Finset.mul_sum, telescoping_mod6_sq_inv_Icc (K + 1) M (by omega) hM_ge]
    have hK_eq : ((K + 1 : ℕ) : ℚ) - 1 = (K : ℚ) := by push_cast; ring
    rw [hK_eq]
  have h_drop :
      (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2 - 1 / (6 * (M : ℚ)) ^ 2) ≤
      1 / (6 * (6 * (K : ℚ)) ^ 2) := by
    have hM_nonneg : (0 : ℚ) ≤ 1 / (6 * (M : ℚ)) ^ 2 := by positivity
    have h1 : (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2 - 1 / (6 * (M : ℚ)) ^ 2) ≤
        (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2) := by linarith
    have h2 : (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2) = 1 / (6 * (6 * (K : ℚ)) ^ 2) := by
      rw [one_div_mul_one_div]
    linarith
  calc ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 3
      ≤ ∑ p ∈ S_minus ∪ S_plus, (1 : ℚ) / (p : ℚ) ^ 3 := h_step1
    _ = (∑ p ∈ S_minus, (1 : ℚ) / (p : ℚ) ^ 3) + (∑ p ∈ S_plus, (1 : ℚ) / (p : ℚ) ^ 3) := h_step2
    _ = ∑ j ∈ J, ((1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3 + 1 / (6 * (j : ℚ) + 1) ^ 3) := by
        rw [h_sum_minus, h_sum_plus, h_pair_sum]
    _ ≤ (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2 - 1 / (6 * (M : ℚ)) ^ 2) := by
        linarith [h_tele_le, h_tele_eq]
    _ ≤ 1 / (6 * (6 * (K : ℚ)) ^ 2) := h_drop

/-- Mod-6 tail correction product bound: for any finite set `S` of primes `p ≥ 6 * K + 5`
    with `K ≥ 1`, `∏ p ∈ S, p^3 / (p^3 - 1) ≤ (6 * (6 * K)^2) / (6 * (6 * K)^2 - 1)`. -/
@[ualbf_core_theorem]
theorem tail_correction_bound_mod6 (K : ℕ) (hK : K ≥ 1) (S : Finset ℕ)
    (hS_ge : ∀ p ∈ S, p ≥ 6 * K + 5)
    (hS_prime : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) ≤
      (6 * (6 * (K : ℚ)) ^ 2) / (6 * (6 * (K : ℚ)) ^ 2 - 1) := by
  have h_rewrite : ∀ p ∈ S, (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) = 1 / (1 - 1 / (p : ℚ) ^ 3) := by
    intro p hp
    have hp_ge := hS_ge p hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show p > 0 by omega)
    have hp3_pos : (0 : ℚ) < (p : ℚ) ^ 3 := pow_pos hp_pos 3
    have hp3_ne : (p : ℚ) ^ 3 ≠ 0 := ne_of_gt hp3_pos
    have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
      calc (1 : ℚ) < (2 : ℚ) ^ 3 := by norm_num
        _ ≤ (p : ℚ) ^ 3 := by
          apply pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2)
          exact_mod_cast (by omega : 2 ≤ p)
    field_simp
  rw [Finset.prod_congr rfl h_rewrite]
  set x : ℕ → ℚ := fun p => 1 / (p : ℚ) ^ 3 with hx_def
  have hx_pos : ∀ p ∈ S, 0 < x p := by
    intro p hp
    simp only [hx_def]
    have hp_ge := hS_ge p hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show p > 0 by omega)
    exact div_pos one_pos (pow_pos hp_pos 3)
  have hx_lt : ∀ p ∈ S, x p < 1 := by
    intro p hp
    simp only [hx_def]
    have hp_ge := hS_ge p hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show p > 0 by omega)
    have hp3_pos : (0 : ℚ) < (p : ℚ) ^ 3 := pow_pos hp_pos 3
    rw [div_lt_one₀ hp3_pos]
    calc (1 : ℚ) < (2 : ℚ) ^ 3 := by norm_num
      _ ≤ (p : ℚ) ^ 3 := by
        apply pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2)
        exact_mod_cast (by omega : 2 ≤ p)
  have h_sum_bound : ∑ p ∈ S, x p ≤ 1 / (6 * (6 * (K : ℚ)) ^ 2) :=
    finite_sum_prime_inv_cube_mod6_le S K hK hS_ge hS_prime
  have hK_ge1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
  have hD_gt1 : (1 : ℚ) < 6 * (6 * (K : ℚ)) ^ 2 := by nlinarith
  have hD_pos : (0 : ℚ) < 6 * (6 * (K : ℚ)) ^ 2 := by linarith
  have h_inv_lt : 1 / (6 * (6 * (K : ℚ)) ^ 2) < 1 := by
    rw [div_lt_one₀ hD_pos]
    exact hD_gt1
  have h_sum_lt : ∑ p ∈ S, x p < 1 := lt_of_le_of_lt h_sum_bound h_inv_lt
  have h_weierstrass := prod_inv_one_sub_le S x hx_pos hx_lt h_sum_lt
  have h_denom_bound : 1 - 1 / (6 * (6 * (K : ℚ)) ^ 2) ≤ 1 - ∑ p ∈ S, x p := by
    linarith [h_sum_bound]
  have h_denom_pos : (0 : ℚ) < 1 - 1 / (6 * (6 * (K : ℚ)) ^ 2) := by linarith [h_inv_lt]
  have h_final : 1 / (1 - ∑ p ∈ S, x p) ≤ 1 / (1 - 1 / (6 * (6 * (K : ℚ)) ^ 2)) :=
    div_le_div_of_nonneg_left one_pos.le h_denom_pos h_denom_bound
  have h_eq :
      1 / (1 - 1 / (6 * (6 * (K : ℚ)) ^ 2)) =
        (6 * (6 * (K : ℚ)) ^ 2) / (6 * (6 * (K : ℚ)) ^ 2 - 1) := by
    have hD_ne : 6 * (6 * (K : ℚ)) ^ 2 ≠ 0 := ne_of_gt hD_pos
    have hD_sub_ne : 6 * (6 * (K : ℚ)) ^ 2 - 1 ≠ 0 := by linarith
    field_simp
  linarith [h_weierstrass, h_final, h_eq]

/-! ### Tail Correction Factor: Primes ≥ 62 -/

/-- The correction factor over any finite set of primes ≥ T + 1 (with `T ≥ 61`)
    is bounded by `(6 * (6 * K)^2) / (6 * (6 * K)^2 - 1)` where `K = (T - 1) / 6`.
    Uses `tail_correction_bound_mod6`, exploiting the `Nat.Prime` hypothesis since every
    prime `p ≥ 5` satisfies `p ≡ 1` or `5 (mod 6)`. At `T = 61` (`K = 10`), this gives
    `21600 / 21599` (tightening the all-integer bound `7442 / 7441`). -/
@[ualbf_core_theorem]
lemma tail_correction_bound_generic (T : ℕ) (hT : T ≥ 60 + 1) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ≥ T + 1)
    (hS_prime : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) ≤
      (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) := by
  apply tail_correction_bound_mod6 ((T - 1) / 6) (by omega) S _ hS_prime
  intro p hp
  have hp_ge := hS p hp
  have hp_mod := prime_ge_5_mod6 p (hS_prime p hp) (by omega)
  omega

/--
  The algebraic typeclass parameterizing the prime split threshold.
-/
class PrimeSplit (T : ℕ) where
  hT_ge : T ≥ (60 + 1)

instance (T : ℕ) [Fact (T ≥ (60 + 1))] : PrimeSplit T where
  hT_ge := Fact.out

/--
  The decidable typeclass verifying head products at compile-time.
-/
class VerifyHeadProduct (T : ℕ) : Prop where
  verified : (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 T), ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1))) < 10048 / (UALBF.Manifest.EULER_CEILING_DEN : ℚ)

instance (T : ℕ) [h2 : Fact ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 T), ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1))) < 10048 / (UALBF.Manifest.EULER_CEILING_DEN : ℚ))] : VerifyHeadProduct T where
  verified := h2.out

/-- At `T = 61`, the mod-6 prime tail correction factor over any finite set of primes `≥ 62`
    is at most `21600 / 21599` (tightened from the all-integer bound `7442 / 7441`). -/
@[ualbf_core_theorem]
lemma tail_correction_bound (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ≥ 62)
    (hS_prime : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) ≤ 21600 / 21599 := by
  have h_generic :=
    tail_correction_bound_generic UALBF.Manifest.PRIME_SPLIT_THRESHOLD (by decide) S hS hS_prime
  have h_eq : UALBF.Manifest.PRIME_SPLIT_THRESHOLD = (60 + 1) := rfl
  have h_bound_eq :
      (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        21600 / 21599 := by norm_num
  rw [h_eq] at h_generic
  rw [h_bound_eq] at h_generic
  exact h_generic

/-! ### Geometric Tail-Sum Bounds over ℚ -/

/-- Exact geometric partial sum identity: `(1 - r) * ∑_{k < n} r ^ k = 1 - r ^ n`. -/
lemma one_sub_mul_geom_sum_range (r : ℚ) (n : ℕ) :
    (1 - r) * (∑ k ∈ Finset.range n, r ^ k) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- For `0 ≤ r < 1` and any `n : ℕ`, `∑_{k < n} r ^ k ≤ 1 / (1 - r)`. -/
@[ualbf_core_theorem]
theorem geom_sum_range_le_inv {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have hpos : (0 : ℚ) < 1 - r := by linarith
  rw [le_div_iff₀ hpos, mul_comm, one_sub_mul_geom_sum_range]
  have hrn : (0 : ℚ) ≤ r ^ n := pow_nonneg hr0 n
  linarith

/-- For any finite set `S` and a map `f : ι → ℕ` that is injective on `S`,
    `∑ i ∈ S, r ^ (f i) ≤ 1 / (1 - r)` whenever `0 ≤ r < 1`. -/
@[ualbf_core_theorem]
theorem sum_pow_le_inv_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S)
    {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ i ∈ S, r ^ (f i) ≤ 1 / (1 - r) := by
  have h_img : ∑ i ∈ S, r ^ (f i) = ∑ k ∈ S.image f, r ^ k := by
    rw [Finset.sum_image (fun a ha b hb hab => hf ha hb hab)]
  rw [h_img]
  set M := (S.image f).sup id
  have h_sub : S.image f ⊆ Finset.range (M + 1) := by
    intro k hk
    rw [Finset.mem_range]
    have hle : k ≤ M := Finset.le_sup (f := id) hk
    omega
  have h_le : ∑ k ∈ S.image f, r ^ k ≤ ∑ k ∈ Finset.range (M + 1), r ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun k _ _ => pow_nonneg hr0 k)
  exact le_trans h_le (geom_sum_range_le_inv hr0 hr1 (M + 1))

/-- Two-variable geometric tail bound: for any finite set `S` and `f : ι → ℕ × ℕ`
    injective on `S`, `∑ i ∈ S, r₁ ^ (f i).1 * r₂ ^ (f i).2 ≤ (1 / (1 - r₁)) * (1 / (1 - r₂))`
    whenever `0 ≤ r₁ < 1` and `0 ≤ r₂ < 1`. -/
@[ualbf_core_theorem]
theorem sum_pow_mul_pow_le_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ × ℕ) (hf : Set.InjOn f S)
    {r₁ r₂ : ℚ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1) :
    ∑ i ∈ S, r₁ ^ (f i).1 * r₂ ^ (f i).2 ≤ (1 / (1 - r₁)) * (1 / (1 - r₂)) := by
  have h_img : ∑ i ∈ S, r₁ ^ (f i).1 * r₂ ^ (f i).2 =
      ∑ p ∈ S.image f, r₁ ^ p.1 * r₂ ^ p.2 := by
    rw [Finset.sum_image (fun a ha b hb hab => hf ha hb hab)]
  rw [h_img]
  set M₁ := (S.image f).sup Prod.fst
  set M₂ := (S.image f).sup Prod.snd
  have h_sub : S.image f ⊆ Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have h1 : p.1 ≤ M₁ := Finset.le_sup (f := Prod.fst) hp
    have h2 : p.2 ≤ M₂ := Finset.le_sup (f := Prod.snd) hp
    exact ⟨by omega, by omega⟩
  have h_le : ∑ p ∈ S.image f, r₁ ^ p.1 * r₂ ^ p.2 ≤
      ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1), r₁ ^ p.1 * r₂ ^ p.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub
      (fun p _ _ => mul_nonneg (pow_nonneg hr₁0 p.1) (pow_nonneg hr₂0 p.2))
  have h_prod : ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1), r₁ ^ p.1 * r₂ ^ p.2 =
      (∑ k₁ ∈ Finset.range (M₁ + 1), r₁ ^ k₁) * (∑ k₂ ∈ Finset.range (M₂ + 1), r₂ ^ k₂) := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [h_prod] at h_le
  have h1 := geom_sum_range_le_inv hr₁0 hr₁1 (M₁ + 1)
  have h2 := geom_sum_range_le_inv hr₂0 hr₂1 (M₂ + 1)
  have h1_nn : (0 : ℚ) ≤ ∑ k₁ ∈ Finset.range (M₁ + 1), r₁ ^ k₁ :=
    Finset.sum_nonneg (fun k _ => pow_nonneg hr₁0 k)
  have h2_nn : (0 : ℚ) ≤ 1 / (1 - r₂) := by
    have : (0 : ℚ) < 1 - r₂ := by linarith
    positivity
  exact le_trans h_le (mul_le_mul h1 h2 (Finset.sum_nonneg (fun k _ => pow_nonneg hr₂0 k))
    (le_trans h1_nn h1))

/-- Specialized geometric tail bound for `r = 1 / 4` (`1 / (1 - 1/4) = 4 / 3`). -/
theorem sum_inv_four_pow_le_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S) :
    ∑ i ∈ S, ((1 : ℚ) / 4) ^ (f i) ≤ 4 / 3 := by
  have h := sum_pow_le_inv_of_injOn S f hf (r := (1 : ℚ) / 4) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Specialized geometric tail bound for `r = 1 / 16` (`1 / (1 - 1/16) = 16 / 15`). -/
theorem sum_inv_sixteen_pow_le_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S) :
    ∑ i ∈ S, ((1 : ℚ) / 16) ^ (f i) ≤ 16 / 15 := by
  have h := sum_pow_le_inv_of_injOn S f hf (r := (1 : ℚ) / 16) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Specialized geometric tail bound for `r = 1 / 3` (`1 / (1 - 1/3) = 3 / 2`). -/
theorem sum_inv_three_pow_le_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S) :
    ∑ i ∈ S, ((1 : ℚ) / 3) ^ (f i) ≤ 3 / 2 := by
  have h := sum_pow_le_inv_of_injOn S f hf (r := (1 : ℚ) / 3) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Specialized geometric tail bound for `r = 1 / 6` (`1 / (1 - 1/6) = 6 / 5`). -/
theorem sum_inv_six_pow_le_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S) :
    ∑ i ∈ S, ((1 : ℚ) / 6) ^ (f i) ≤ 6 / 5 := by
  have h := sum_pow_le_inv_of_injOn S f hf (r := (1 : ℚ) / 6) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-! ### Multi-Variable Geometric-Series Bounds over Finite Index Sets -/

/-- General multi-variable geometric-series bound over a finite index set `D`:
    if `e : ι → α → ℕ` is injective on `S` when restricted to `D`, and
    `0 ≤ ρ q < 1` for every `q ∈ D`, then
    `∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤ ∏ q ∈ D, (1 / (1 - ρ q))`. -/
@[ualbf_core_theorem]
theorem sum_prod_pow_le_prod_geom_of_injOn {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset α) (S : Finset ι) (e : ι → α → ℕ)
    (he_inj : ∀ i ∈ S, ∀ j ∈ S, (∀ q ∈ D, e i q = e j q) → i = j)
    (ρ : α → ℚ) (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤ ∏ q ∈ D, (1 / (1 - ρ q)) := by
  induction D using Finset.induction generalizing S with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj =>
      he_inj i hi j hj (fun q hq => False.elim (Finset.notMem_empty q hq)))
    exact_mod_cast hcard
  | @insert a D ha ih =>
    have hρa0 : 0 ≤ ρ a := hρ0 a (Finset.mem_insert_self a D)
    have hρa1 : ρ a < 1 := hρ1 a (Finset.mem_insert_self a D)
    have hρD0 : ∀ q ∈ D, 0 ≤ ρ q := fun q hq => hρ0 q (Finset.mem_insert_of_mem hq)
    have hρD1 : ∀ q ∈ D, ρ q < 1 := fun q hq => hρ1 q (Finset.mem_insert_of_mem hq)
    set M := S.sup (fun i => e i a)
    have hmap : ∀ i ∈ S, e i a ∈ Finset.range (M + 1) := by
      intro i hi
      rw [Finset.mem_range]
      have hle : e i a ≤ M := Finset.le_sup (f := fun j => e j a) hi
      omega
    have hfiber :
        ∑ i ∈ S, ∏ q ∈ insert a D, (ρ q) ^ (e i q) =
          ∑ k ∈ Finset.range (M + 1),
            (ρ a) ^ k * ∑ i ∈ S.filter (fun i => e i a = k), ∏ q ∈ D, (ρ q) ^ (e i q) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hia : e i a = k := (Finset.mem_filter.mp hi).2
      rw [Finset.prod_insert ha, hia]
    rw [hfiber, Finset.prod_insert ha]
    have hP_nn : (0 : ℚ) ≤ ∏ q ∈ D, (1 / (1 - ρ q)) := by
      apply Finset.prod_nonneg
      intro q hq
      have : (0 : ℚ) < 1 - ρ q := by linarith [hρD1 q hq]
      positivity
    have hstep1 :
        ∑ k ∈ Finset.range (M + 1),
          (ρ a) ^ k * ∑ i ∈ S.filter (fun i => e i a = k), ∏ q ∈ D, (ρ q) ^ (e i q) ≤
          ∑ k ∈ Finset.range (M + 1), (ρ a) ^ k * (∏ q ∈ D, (1 / (1 - ρ q))) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρa0 k)
      apply ih (S.filter (fun i => e i a = k))
      · intro i hi j hj hEq
        have hi' := Finset.mem_filter.mp hi
        have hj' := Finset.mem_filter.mp hj
        apply he_inj i hi'.1 j hj'.1
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqD
        · rw [hi'.2, hj'.2]
        · exact hEq q hqD
      · exact hρD0
      · exact hρD1
    calc ∑ k ∈ Finset.range (M + 1),
            (ρ a) ^ k * ∑ i ∈ S.filter (fun i => e i a = k), ∏ q ∈ D, (ρ q) ^ (e i q)
        ≤ ∑ k ∈ Finset.range (M + 1), (ρ a) ^ k * (∏ q ∈ D, (1 / (1 - ρ q))) := hstep1
      _ = (∑ k ∈ Finset.range (M + 1), (ρ a) ^ k) * (∏ q ∈ D, (1 / (1 - ρ q))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (1 - ρ a)) * (∏ q ∈ D, (1 / (1 - ρ q))) :=
          mul_le_mul_of_nonneg_right (geom_sum_range_le_inv hρa0 hρa1 (M + 1)) hP_nn

/-- Multi-variable geometric-series bound with a single binary-capped coordinate `r`:
    when `e i r ≤ 1` for every `i ∈ S`, the factor `1 / (1 - ρ r)` tightens to `1 + ρ r`. -/
@[ualbf_core_theorem]
theorem sum_prod_pow_le_prod_geom_cap_one_of_injOn {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset α) (r : α) (S : Finset ι) (e : ι → α → ℕ)
    (he_inj : ∀ i ∈ S, ∀ j ∈ S, (∀ q ∈ D, e i q = e j q) → i = j)
    (he_cap : ∀ i ∈ S, e i r ≤ 1)
    (ρ : α → ℚ) (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤
      ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) := by
  by_cases hr : r ∈ D
  · set D' := D.erase r
    have hr_not : r ∉ D' := Finset.notMem_erase r D
    have hD_eq : insert r D' = D := Finset.insert_erase hr
    have hρr0 : 0 ≤ ρ r := hρ0 r hr
    have hρD'0 : ∀ q ∈ D', 0 ≤ ρ q := fun q hq => hρ0 q (Finset.mem_of_mem_erase hq)
    have hρD'1 : ∀ q ∈ D', ρ q < 1 := fun q hq => hρ1 q (Finset.mem_of_mem_erase hq)
    set S₀ := S.filter (fun i => e i r = 0)
    set S₁ := S.filter (fun i => e i r = 1)
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro i hi0 hi1
      have h0 : e i r = 0 := (Finset.mem_filter.mp hi0).2
      have h1 : e i r = 1 := (Finset.mem_filter.mp hi1).2
      omega
    have hunion : S = S₀ ∪ S₁ := by
      ext i
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        have hle := he_cap i hi
        by_cases h0 : e i r = 0
        · exact Or.inl ⟨hi, h0⟩
        · exact Or.inr ⟨hi, by omega⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hS0_le : ∑ i ∈ S₀, ∏ q ∈ D, (ρ q) ^ (e i q) ≤ ∏ q ∈ D', (1 / (1 - ρ q)) := by
      have hcongr : ∑ i ∈ S₀, ∏ q ∈ D, (ρ q) ^ (e i q) = ∑ i ∈ S₀, ∏ q ∈ D', (ρ q) ^ (e i q) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h0 : e i r = 0 := (Finset.mem_filter.mp hi).2
        rw [← hD_eq, Finset.prod_insert hr_not, h0, pow_zero, one_mul]
      rw [hcongr]
      apply sum_prod_pow_le_prod_geom_of_injOn D' S₀ e _ ρ hρD'0 hρD'1
      intro i hi j hj hEq
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      apply he_inj i hi'.1 j hj'.1
      intro q hq
      by_cases hqr : q = r
      · subst hqr; rw [hi'.2, hj'.2]
      · exact hEq q (Finset.mem_erase.mpr ⟨hqr, hq⟩)
    have hS1_le : ∑ i ∈ S₁, ∏ q ∈ D, (ρ q) ^ (e i q) ≤ ρ r * ∏ q ∈ D', (1 / (1 - ρ q)) := by
      have hcongr :
          ∑ i ∈ S₁, ∏ q ∈ D, (ρ q) ^ (e i q) = ρ r * ∑ i ∈ S₁, ∏ q ∈ D', (ρ q) ^ (e i q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have h1 : e i r = 1 := (Finset.mem_filter.mp hi).2
        rw [← hD_eq, Finset.prod_insert hr_not, h1, pow_one]
      rw [hcongr]
      apply mul_le_mul_of_nonneg_left _ hρr0
      apply sum_prod_pow_le_prod_geom_of_injOn D' S₁ e _ ρ hρD'0 hρD'1
      intro i hi j hj hEq
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      apply he_inj i hi'.1 j hj'.1
      intro q hq
      by_cases hqr : q = r
      · subst hqr; rw [hi'.2, hj'.2]
      · exact hEq q (Finset.mem_erase.mpr ⟨hqr, hq⟩)
    have hrhs :
        ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) =
          (1 + ρ r) * ∏ q ∈ D', (1 / (1 - ρ q)) := by
      rw [← hD_eq, Finset.prod_insert hr_not, if_pos rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      have hne : q ≠ r := (Finset.mem_erase.mp hq).1
      rw [if_neg hne]
    rw [hunion, Finset.sum_union hdisj, hrhs]
    linarith
  · have hrhs :
        ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) =
          ∏ q ∈ D, (1 / (1 - ρ q)) := by
      apply Finset.prod_congr rfl
      intro q hq
      have hne : q ≠ r := fun heq => hr (heq ▸ hq)
      rw [if_neg hne]
    rw [hrhs]
    exact sum_prod_pow_le_prod_geom_of_injOn D S e he_inj ρ hρ0 hρ1

/-! ### Exact Rational Rankin Tail Inequalities (`P_cut = 16^4 + 3 = 65539`) -/

/-- For any `p ≥ 1` and `m ≥ 2`, `∑_{j ≤ m} p^j < (p + 1)^m`. -/
lemma geom_sum_succ_lt_succ_pow {p m : ℕ} (hp : 1 ≤ p) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range (m + 1), p ^ j < (p + 1) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      have hsq1 : p ^ (1 + 1) = p * p := by ring
      have hsq2 : (p + 1) ^ (1 + 1) = (p + 1) * (p + 1) := by ring
      rw [hsq1, hsq2]
      nlinarith
    · have hih := ih (by omega)
      have hstep :
          ∑ j ∈ Finset.range (k + 2), p ^ j =
            p * (∑ j ∈ Finset.range (k + 1), p ^ j) + 1 := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ']
      have hpow_ge : 1 ≤ (p + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      rw [hstep, pow_succ']
      nlinarith

/-- For every `p ≥ 65539` (`16^4 + 3`), `(p - 1)^2 ≥ 16^4 * (p + 1)`. -/
@[ualbf_core_theorem]
lemma pred_sq_ge_sixteen_pow_four_mul_succ {p : ℕ} (hp : 65539 ≤ p) :
    16 ^ 4 * (p + 1) ≤ (p - 1) ^ 2 := by
  have hp1 : 1 ≤ p := by omega
  zify [hp1]
  nlinarith

/-- For every `p ≥ 65539` (`16^4 + 3`), `(p - 1)^4 ≥ 16^12 * (p + 1)`. -/
@[ualbf_core_theorem]
lemma pred_pow_four_ge_sixteen_pow_twelve_mul_succ {p : ℕ} (hp : 65539 ≤ p) :
    16 ^ 12 * (p + 1) ≤ (p - 1) ^ 4 := by
  have hsq : 16 ^ 4 * (p + 1) ≤ (p - 1) ^ 2 := pred_sq_ge_sixteen_pow_four_mul_succ hp
  have hsq2 : 16 ^ 8 ≤ (p - 1) ^ 2 := by
    have h1 : 16 ^ 4 ≤ p - 1 := by omega
    calc 16 ^ 8 = (16 ^ 4) ^ 2 := by norm_num
      _ ≤ (p - 1) ^ 2 := Nat.pow_le_pow_left h1 2
  calc 16 ^ 12 * (p + 1) = 16 ^ 8 * (16 ^ 4 * (p + 1)) := by ring
    _ ≤ (p - 1) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hsq2 hsq
    _ = (p - 1) ^ 4 := by ring

/-- Exact rational Rankin term bound: if `p ≥ 65539`, `r ≥ 3`, `s < (p + 1)^(r - 1)`,
    `s = ∏ q ∈ D, q^(e q)`, and `1 ≤ (q : ℚ) * (ρ q)^(4 * (r - 1))` for all `q ∈ D`,
    then `1 / (p - 1) ≤ (1 / 4096) * ∏ q ∈ D, (ρ q)^(e q)`. -/
@[ualbf_core_theorem]
theorem inv_pred_le_rankin_prod {p r s : ℕ} {D : Finset ℕ} {e : ℕ → ℕ} {ρ : ℕ → ℚ}
    (hp : 65539 ≤ p) (hr : 3 ≤ r)
    (hs_pos : 0 < s) (hs_lt : s < (p + 1) ^ (r - 1))
    (hs_eq : s = ∏ q ∈ D, q ^ (e q))
    (hρ0 : ∀ q ∈ D, 0 ≤ ρ q)
    (hρ_spec : ∀ q ∈ D, (1 : ℚ) ≤ (q : ℚ) * (ρ q) ^ (4 * (r - 1))) :
    (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / 4096 : ℚ) * ∏ q ∈ D, (ρ q) ^ (e q) := by
  set d : ℕ := 4 * (r - 1)
  have hd_pos : 0 < d := by omega
  have hd_ne : d ≠ 0 := by omega
  have hp_sub_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (65539 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hlhs_nn : (0 : ℚ) ≤ 1 / ((p : ℚ) - 1) := by positivity
  have hprod_nn : (0 : ℚ) ≤ ∏ q ∈ D, (ρ q) ^ (e q) :=
    Finset.prod_nonneg (fun q hq => pow_nonneg (hρ0 q hq) (e q))
  have hrhs_nn : (0 : ℚ) ≤ (1 / 4096 : ℚ) * ∏ q ∈ D, (ρ q) ^ (e q) := by positivity
  rw [← pow_le_pow_iff_left₀ hlhs_nn hrhs_nn hd_ne]
  -- Step 1: (p - 1)^d ≥ 4096^d * s
  have hpow4 : 16 ^ 12 * (p + 1) ≤ (p - 1) ^ 4 :=
    pred_pow_four_ge_sixteen_pow_twelve_mul_succ hp
  have hpow_nat : 4096 ^ d * s ≤ (p - 1) ^ d := by
    have h1 : (16 ^ 12 * (p + 1)) ^ (r - 1) ≤ ((p - 1) ^ 4) ^ (r - 1) :=
      Nat.pow_le_pow_left hpow4 (r - 1)
    have h2 : ((p - 1) ^ 4) ^ (r - 1) = (p - 1) ^ d := by rw [← pow_mul]
    have h3 : (16 ^ 12 * (p + 1)) ^ (r - 1) = 4096 ^ d * (p + 1) ^ (r - 1) := by
      rw [mul_pow]
      congr 1
      have h16 : (16 ^ 12 : ℕ) = 4096 ^ 4 := by norm_num
      rw [h16, ← pow_mul]
    rw [h2, h3] at h1
    exact le_trans (Nat.mul_le_mul_left _ hs_lt.le) h1
  have hpow_q : (4096 : ℚ) ^ d * (s : ℚ) ≤ ((p : ℚ) - 1) ^ d := by
    have hp1 : 1 ≤ p := by omega
    have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hpow_nat
  -- Step 2: 1 ≤ (s : ℚ) * (∏ q ∈ D, (ρ q)^(e q))^d
  have hmul_ge1 : (1 : ℚ) ≤ (s : ℚ) * (∏ q ∈ D, (ρ q) ^ (e q)) ^ d := by
    have hs_cast : (s : ℚ) = ∏ q ∈ D, (q : ℚ) ^ (e q) := by
      rw [hs_eq]
      push_cast
      rfl
    rw [hs_cast, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have h1 : (1 : ℚ) = ∏ _q ∈ D, (1 : ℚ) := by simp
    rw [h1]
    apply Finset.prod_le_prod (fun _ _ => by norm_num)
    intro q hq
    rw [← pow_mul, mul_comm (e q) d, pow_mul, ← mul_pow]
    exact one_le_pow₀ (hρ_spec q hq)
  -- Step 3: combine
  have hs_q_pos : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr hs_pos
  have h4096_pos : (0 : ℚ) < (4096 : ℚ) ^ d := by positivity
  have hden_pos : (0 : ℚ) < (4096 : ℚ) ^ d * (s : ℚ) := mul_pos h4096_pos hs_q_pos
  calc ((1 : ℚ) / ((p : ℚ) - 1)) ^ d
      = 1 / ((p : ℚ) - 1) ^ d := by rw [div_pow, one_pow]
    _ ≤ 1 / ((4096 : ℚ) ^ d * (s : ℚ)) :=
        div_le_div_of_nonneg_left one_pos.le hden_pos hpow_q
    _ ≤ ((s : ℚ) * (∏ q ∈ D, (ρ q) ^ (e q)) ^ d) / ((4096 : ℚ) ^ d * (s : ℚ)) :=
        div_le_div_of_nonneg_right hmul_ge1 hden_pos.le
    _ = ((1 / 4096 : ℚ) * ∏ q ∈ D, (ρ q) ^ (e q)) ^ d := by
        rw [mul_pow, div_pow, one_pow]
        have hs_ne : (s : ℚ) ≠ 0 := ne_of_gt hs_q_pos
        have h4_ne : (4096 : ℚ) ^ d ≠ 0 := ne_of_gt h4096_pos
        field_simp

end UALBF.Pure.RationalBounds
