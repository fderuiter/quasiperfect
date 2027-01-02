import NumberTheory.RationalBounds.Telescoping

/-!
# Weierstrass Inverse Product Inequality & Finite Reciprocal Cube Sums
-/

namespace NumberTheory.RationalBounds

open Finset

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

/-! ### Rational Padé Product Upper Bound -/

/-- Monotonicity of the rational Padé bound `s ↦ (2 + s) / (2 - s)` for `s ≤ B < 2`. -/
lemma pade_le_pade_of_le {s B : ℚ} (hsB : s ≤ B) (hB : B < 2) :
    (2 + s) / (2 - s) ≤ (2 + B) / (2 - B) := by
  have h1 : (0 : ℚ) < 2 - s := by linarith
  have h2 : (0 : ℚ) < 2 - B := by linarith
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- Pure-`ℚ` rational Padé product upper bound: for `x i ≥ 0` with `∑ i ∈ s, x i < 2`,
    `∏ i ∈ s, (1 + x i) ≤ (2 + ∑ i ∈ s, x i) / (2 - ∑ i ∈ s, x i)`.
    Proved by `Finset` induction using the exact algebraic identity
    `(2 + x + y)(2 - y) - (1 + x)(2 + y)(2 - x - y) = x * (2 * x + x * y + y ^ 2) ≥ 0`. -/
lemma prod_one_plus_le_pade (s : Finset ℕ) (x : ℕ → ℚ)
    (hx_nn : ∀ i ∈ s, 0 ≤ x i) (h_sum : ∑ i ∈ s, x i < 2) :
    ∏ i ∈ s, (1 + x i) ≤ (2 + ∑ i ∈ s, x i) / (2 - ∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => norm_num
  | insert a s' ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hxa : 0 ≤ x a := hx_nn a (Finset.mem_insert_self a s')
    have hx' : ∀ i ∈ s', 0 ≤ x i := fun i hi => hx_nn i (Finset.mem_insert_of_mem hi)
    have hS'_nn : 0 ≤ ∑ i ∈ s', x i := Finset.sum_nonneg hx'
    have h_sum' : ∑ i ∈ s', x i < 2 := by
      have : ∑ i ∈ insert a s', x i = x a + ∑ i ∈ s', x i := Finset.sum_insert ha
      linarith
    have hih := ih hx' h_sum'
    set S' := ∑ i ∈ s', x i
    have h2S' : 0 < 2 - S' := by linarith
    have h2sum : 0 < 2 - (x a + S') := by
      have : ∑ i ∈ insert a s', x i = x a + S' := Finset.sum_insert ha
      linarith
    have hstep1 : (1 + x a) * ∏ i ∈ s', (1 + x i) ≤ (1 + x a) * ((2 + S') / (2 - S')) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    have hstep2 : (1 + x a) * ((2 + S') / (2 - S')) ≤ (2 + (x a + S')) / (2 - (x a + S')) := by
      rw [mul_div_assoc', div_le_div_iff₀ h2S' h2sum]
      have hdiff :
          (2 + (x a + S')) * (2 - S') - (1 + x a) * (2 + S') * (2 - (x a + S')) =
            x a * (2 * x a + x a * S' + S' ^ 2) := by ring
      have hnn : 0 ≤ x a * (2 * x a + x a * S' + S' ^ 2) :=
        mul_nonneg hxa (by nlinarith [sq_nonneg S', mul_nonneg hxa hS'_nn])
      linarith
    exact le_trans hstep1 hstep2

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

end NumberTheory.RationalBounds
