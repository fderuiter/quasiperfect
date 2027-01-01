import Quasiperfect.AnalyticalLowerBound.Part06

/-!
# Analytical Lower Bound — Part 7
-/

namespace UALBF.QPN.AnalyticalLowerBound

set_option exponentiation.threshold 2048
set_option maxRecDepth 2048

open UALBF
open NumberTheory.EulerProduct
open NumberTheory.ProductMinimization
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.AbundancyBound
open Finset

section WithFloorTable
set_option linter.unusedSectionVars false
variable [FloorTableValid]

/-- Subcase 1a-ii, Branch `v_3 = 4, ω = 7, 71 ∣ N, 167 ∣ N`. -/
lemma subcase_1aii_71_167 {N : ℕ} (_h_qpn : IsQuasiperfect N)
    (_h3 : 3 ∣ N) {S : Finset ℕ} (hS_card4 : S.card = 4)
    (h71_S : 71 ∈ S) (h167_S71 : 167 ∈ S.erase 71)
    (hS_prime : ∀ p ∈ S, p.Prime ∧ 42 ≤ p ∧ p ∉ ([] : List ℕ))
    (h_split71 :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true 71 * ∏ p ∈ S.erase 71, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p)
    (h_lo_S1 : (2 : ℚ) < ((121 : ℚ) / 81) *
      (((5 : ℚ) / 4) * ((23 : ℚ) / 22) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))))
    (h_hi_S : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (512262 : ℚ) / 500000) :
    1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
  set S71 := S.erase 71
  have hS71_card3 : S71.card = 3 := by rw [Finset.card_erase_of_mem h71_S, hS_card4]
  set S2' := S71.erase 167
  have hS2'_card : S2'.card = 2 := by rw [Finset.card_erase_of_mem h167_S71, hS71_card3]
  obtain ⟨p, q, hpq, hS2'_eq⟩ := exists_pair_of_card_two hS2'_card
  have hp_S2' : p ∈ S2' := by simp [hS2'_eq]
  have hq_S2' : q ∈ S2' := by simp [hS2'_eq]
  have hp_S : p ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hp_S2').2).2
  have hq_S : q ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S2').2).2
  have hp_pr : p.Prime := (hS_prime p hp_S).1
  have hq_pr : q.Prime := (hS_prime q hq_S).1
  have hp_ne_q : p ≠ q := ne_of_lt hpq
  have h_euler_S :
      ∏ r ∈ S, ((r : ℚ) / ((r : ℚ) - 1)) =
        ((71 : ℚ) / 70) * ((167 : ℚ) / 166) *
          (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) := by
    rw [← Finset.mul_prod_erase S (fun r => (r : ℚ) / ((r : ℚ) - 1)) h71_S]
    change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ r ∈ S71, ((r : ℚ) / ((r : ℚ) - 1)) = _
    rw [← Finset.mul_prod_erase S71 (fun r => (r : ℚ) / ((r : ℚ) - 1)) h167_S71]
    change ((71 : ℚ) / ((71 : ℚ) - 1)) *
      (((167 : ℚ) / ((167 : ℚ) - 1)) * ∏ r ∈ S2', ((r : ℚ) / ((r : ℚ) - 1))) = _
    rw [hS2'_eq, Finset.prod_pair hp_ne_q]
    norm_num; ring
  rw [h_euler_S] at h_lo_S1 h_hi_S
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
  have hq_q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
  have hq_gt1 : (1 : ℚ) < (q : ℚ) / ((q : ℚ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hp_pos : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
  have h_pq_hi :
      ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
        ((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167) := by linarith
  have h_pq_lo :
      (2 : ℚ) * (81 / 121) * (4 / 5) * (22 / 23) * (70 / 71) * (166 / 167) <
        ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) := by linarith
  have hp_ge249 : 249 ≤ p := by
    have h1 : (p : ℚ) / ((p : ℚ) - 1) ≤
        ((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167) := by
      have := mul_lt_mul_of_pos_left hq_gt1 hp_pos
      linarith
    rw [div_le_iff₀ (by linarith)] at h1
    have hp_gt : (248 : ℚ) < (p : ℚ) := by linarith
    have : 248 < p := by exact_mod_cast hp_gt
    omega
  have hp_lt499 : p < 499 := by
    have hq_le_p : (q : ℚ) / ((q : ℚ) - 1) ≤ (p : ℚ) / ((p : ℚ) - 1) :=
      euler_factor_le_of_le hp_pr.two_le (Nat.le_of_lt hpq)
    have hsq :
        (2 : ℚ) * (81 / 121) * (4 / 5) * (22 / 23) * (70 / 71) * (166 / 167) <
          ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 := by nlinarith
    by_contra hge
    have hp499 : 499 ≤ p := Nat.le_of_not_lt hge
    have hle := euler_factor_le_of_le (by decide : 2 ≤ 499) hp499
    have hle_sq : ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 ≤ ((499 : ℚ) / ((499 : ℚ) - 1)) ^ 2 := by
      nlinarith
    have hnum :
        ((499 : ℚ) / ((499 : ℚ) - 1)) ^ 2 <
          (2 : ℚ) * (81 / 121) * (4 / 5) * (22 / 23) * (70 / 71) * (166 / 167) := by
      norm_num
    linarith
  have h_prod_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true 71 * minPrimePower true 167 *
        (minPrimePower true p * minPrimePower true q) ≤
      ∏ r ∈ N.primeFactors, minPrimePower true r := by
    have h_eq :
        minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
          minPrimePower true 71 * minPrimePower true 167 *
          (minPrimePower true p * minPrimePower true q) =
        ∏ r ∈ N.primeFactors, minPrimePower true r := by
      rw [← Finset.prod_pair hp_ne_q, ← hS2'_eq,
        mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
          minPrimePower true 71),
        Finset.mul_prod_erase S71 (minPrimePower true) h167_S71, h_split71]
    exact le_of_eq h_eq
  by_cases hexp4 : 4 ≤ minPrimeExp true p
  · have hp4 : 249 ^ 4 ≤ minPrimePower true p :=
      le_trans (Nat.pow_le_pow_left hp_ge249 4) (Nat.pow_le_pow_right hp_pr.one_le hexp4)
    have hq2 : 249 ^ 2 ≤ minPrimePower true q :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_minPrimePower true hq_pr.one_le)
    have h_nat :
        1120715823281223115632126515625 ≤
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true 71 * minPrimePower true 167 * (249 ^ 4 * 249 ^ 2) := by
      decide
    exact le_trans h_nat (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp4 hq2)) h_prod_pq)
  · have hp_mem : p ∈ ([311, 353, 383, 449, 479] : List ℕ) := by
      by_contra hnot
      exact hexp4 (checkExpGeFourSharpBelow_sound 249 [311, 353, 383, 449, 479] 499
        exp_ge_four_1aii_249_499 p hp_lt499 (primeCandSharp_of_prime hp_pr (by omega))
        hp_ge249 hnot)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl | rfl | rfl
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          (((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167)) * (310 / 311) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (1224 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 1225 ≤ q := by
        have : 1224 < q := by exact_mod_cast hq_gt
        omega
      have hq2 : 1225 ^ 2 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
      have h_nat :
          1120715823281223115632126515625 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * minPrimePower true 167 *
              (minPrimePower true 311 * 1225 ^ 2) := by decide
      exact le_trans h_nat
        (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)) h_prod_pq)
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          (((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167)) * (352 / 353) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (833 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 834 ≤ q := by
        have : 833 < q := by exact_mod_cast hq_gt
        omega
      have hq2 : 834 ^ 2 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
      have h_nat :
          1120715823281223115632126515625 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * minPrimePower true 167 *
              (minPrimePower true 353 * 834 ^ 2) := by decide
      exact le_trans h_nat
        (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)) h_prod_pq)
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          (((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167)) * (382 / 383) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (703 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 704 ≤ q := by
        have : 703 < q := by exact_mod_cast hq_gt
        omega
      have hq2 : 704 ^ 2 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
      have h_nat :
          1120715823281223115632126515625 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * minPrimePower true 167 *
              (minPrimePower true 383 * 704 ^ 2) := by decide
      exact le_trans h_nat
        (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)) h_prod_pq)
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          (((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167)) * (448 / 449) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (553 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 554 ≤ q := by
        have : 553 < q := by exact_mod_cast hq_gt
        omega
      have hq2 : 554 ^ 2 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
      have h_nat :
          1120715823281223115632126515625 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * minPrimePower true 167 *
              (minPrimePower true 449 * 554 ^ 2) := by decide
      exact le_trans h_nat
        (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)) h_prod_pq)
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          (((512262 : ℚ) / 500000) * (70 / 71) * (166 / 167)) * (478 / 479) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (513 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 514 ≤ q := by
        have : 513 < q := by exact_mod_cast hq_gt
        omega
      have hq2 : 514 ^ 2 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
      have h_nat :
          1120715823281223115632126515625 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * minPrimePower true 167 *
              (minPrimePower true 479 * 514 ^ 2) := by decide
      exact le_trans h_nat
        (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2)) h_prod_pq)

/-- Subcase 1a-ii, Branch `v_3 = 4, ω = 7, 71 ∤ N, 89 ∣ N`. -/
lemma subcase_1aii_89 {N : ℕ} (_h_qpn : IsQuasiperfect N)
    (_h3 : 3 ∣ N) {S : Finset ℕ} (hS_card4 : S.card = 4)
    (h89_S : 89 ∈ S)
    (hS89_prime : ∀ p ∈ S.erase 89, p.Prime ∧ 74 ≤ p ∧ p ≠ 89)
    (h_split89 :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true 89 * ∏ p ∈ S.erase 89, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p)
    (h_lo_S1 : (2 : ℚ) < ((121 : ℚ) / 81) *
      (((5 : ℚ) / 4) * ((23 : ℚ) / 22) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))))
    (h_hi_S : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (512262 : ℚ) / 500000) :
    1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
  set S89 := S.erase 89
  have hS89_card3 : S89.card = 3 := by rw [Finset.card_erase_of_mem h89_S, hS_card4]
  by_cases hexp4 : ∃ p ∈ S89, 4 ≤ minPrimeExp true p
  · obtain ⟨p0, hp0_S89, hp0_exp4⟩ := hexp4
    have ⟨hp0_pr, hp0_74, _⟩ := hS89_prime p0 hp0_S89
    have hp0_ge79 : 79 ≤ p0 := by
      by_contra hlt
      have hcases : p0 = 74 ∨ p0 = 75 ∨ p0 = 76 ∨ p0 = 77 ∨ p0 = 78 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd hp0_pr (by decide)
    have hp0_pow : 79 ^ 4 ≤ minPrimePower true p0 :=
      le_trans (Nat.pow_le_pow_left hp0_ge79 4) (Nat.pow_le_pow_right hp0_pr.one_le hp0_exp4)
    set S2' := S89.erase p0
    have hS2'_card : S2'.card = 2 := by rw [Finset.card_erase_of_mem hp0_S89, hS89_card3]
    have h_other_ge : ∀ q ∈ S2', 167 ^ 2 ≤ minPrimePower true q := by
      intro q hq
      have ⟨hq_pr, hq_74, hq_ne89⟩ := hS89_prime q (Finset.mem_erase.mp hq).2
      by_cases hlt : q < 167
      · exact checkSmallBelowExcl_sound true 74 27889 [] [89] 167 small_1aii_89_ge167 q hlt
          (primeCand_of_prime hq_pr (by omega)) hq_74 (by simp) (by simp [hq_ne89])
      · exact le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_minPrimePower true hq_pr.one_le)
    have h_prod_S2' : (167 ^ 2) ^ 2 ≤ ∏ q ∈ S2', minPrimePower true q := by
      calc (167 ^ 2) ^ 2 = ∏ _q ∈ S2', (167 ^ 2) := by rw [Finset.prod_const, hS2'_card]
        _ ≤ ∏ q ∈ S2', minPrimePower true q := Finset.prod_le_prod' h_other_ge
    have h_nat :
        1120715823281223115632126515625 ≤
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true 89 * (79 ^ 4 * (167 ^ 2) ^ 2) := by decide
    calc 1120715823281223115632126515625
        ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true 89 * (79 ^ 4 * (167 ^ 2) ^ 2) := h_nat
      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true 89 * (minPrimePower true p0 * ∏ q ∈ S2', minPrimePower true q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hp0_pow h_prod_S2')
      _ = minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true 89 * ∏ q ∈ S89, minPrimePower true q := by
          rw [Finset.mul_prod_erase S89 (minPrimePower true) hp0_S89]
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split89
  · push Not at hexp4
    exfalso
    obtain ⟨p1, p2, p3, hp12, hp23, hS89_eq⟩ := exists_triple_of_card_three hS89_card3
    have hp1_S89 : p1 ∈ S89 := by simp [hS89_eq]
    have hp2_S89 : p2 ∈ S89 := by simp [hS89_eq]
    have hp3_S89 : p3 ∈ S89 := by simp [hS89_eq]
    have ⟨hp1_pr, hp1_74, hp1_ne89⟩ := hS89_prime p1 hp1_S89
    have ⟨hp2_pr, hp2_74, _⟩ := hS89_prime p2 hp2_S89
    have ⟨hp3_pr, _, _⟩ := hS89_prime p3 hp3_S89
    have h_euler_S :
        ∏ r ∈ S, ((r : ℚ) / ((r : ℚ) - 1)) =
          ((89 : ℚ) / 88) * (((p1 : ℚ) / ((p1 : ℚ) - 1)) *
            (((p2 : ℚ) / ((p2 : ℚ) - 1)) * ((p3 : ℚ) / ((p3 : ℚ) - 1)))) := by
      rw [← Finset.mul_prod_erase S (fun r => (r : ℚ) / ((r : ℚ) - 1)) h89_S]
      change ((89 : ℚ) / ((89 : ℚ) - 1)) * ∏ r ∈ S89, ((r : ℚ) / ((r : ℚ) - 1)) = _
      rw [hS89_eq, Finset.prod_insert (by simp; omega), Finset.prod_pair (ne_of_lt hp23)]
      norm_num
    rw [h_euler_S] at h_lo_S1 h_hi_S
    have h_rem_lo :
        (2 : ℚ) * (81 / 121) * (4 / 5) * (22 / 23) * (88 / 89) <
          ((p1 : ℚ) / ((p1 : ℚ) - 1)) *
            (((p2 : ℚ) / ((p2 : ℚ) - 1)) * ((p3 : ℚ) / ((p3 : ℚ) - 1))) := by linarith
    have h_rem_hi :
        ((p1 : ℚ) / ((p1 : ℚ) - 1)) *
          (((p2 : ℚ) / ((p2 : ℚ) - 1)) * ((p3 : ℚ) / ((p3 : ℚ) - 1))) ≤
          ((512262 : ℚ) / 500000) * (88 / 89) := by linarith
    have hp1_lt239 : p1 < 239 := by
      by_contra hge
      have h1 := euler_factor_le_of_le (by decide : 2 ≤ 239) (by omega : 239 ≤ p1)
      have h2 := euler_factor_le_of_le (by decide : 2 ≤ 239) (by omega : 239 ≤ p2)
      have h3' := euler_factor_le_of_le (by decide : 2 ≤ 239) (by omega : 239 ≤ p3)
      have hnn2 : (0 : ℚ) ≤ (p2 : ℚ) / ((p2 : ℚ) - 1) := by
        have : (2 : ℚ) ≤ (p2 : ℚ) := by exact_mod_cast hp2_pr.two_le
        exact div_nonneg (by linarith) (by linarith)
      have hnn3 : (0 : ℚ) ≤ (p3 : ℚ) / ((p3 : ℚ) - 1) := by
        have : (2 : ℚ) ≤ (p3 : ℚ) := by exact_mod_cast hp3_pr.two_le
        exact div_nonneg (by linarith) (by linarith)
      have hprod :
          ((p1 : ℚ) / ((p1 : ℚ) - 1)) *
            (((p2 : ℚ) / ((p2 : ℚ) - 1)) * ((p3 : ℚ) / ((p3 : ℚ) - 1))) ≤
          ((239 : ℚ) / ((239 : ℚ) - 1)) *
            (((239 : ℚ) / ((239 : ℚ) - 1)) * ((239 : ℚ) / ((239 : ℚ) - 1))) :=
        mul_le_mul h1 (mul_le_mul h2 h3' hnn3 (by norm_num)) (mul_nonneg hnn2 hnn3) (by norm_num)
      norm_num at hprod
      linarith
    have hp1_eq : p1 = 167 := by
      have hmem : p1 ∈ ([89, 167] : List ℕ) := by
        by_contra hnot
        have h4 := checkExpGeFourBelow_sound 74 [89, 167] 239 exp_ge_four_1aii_74_239
          p1 hp1_lt239 (primeCand_of_prime hp1_pr (by omega)) hp1_74 hnot
        have := hexp4 p1 hp1_S89
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h89' | h167'
      · exact absurd h89' hp1_ne89
      · exact h167'
    subst hp1_eq
    have hp2_lt311 : p2 < 311 := by
      by_contra hge
      have h2 := euler_factor_le_of_le (by decide : 2 ≤ 311) (by omega : 311 ≤ p2)
      have h3' := euler_factor_le_of_le (by decide : 2 ≤ 311) (by omega : 311 ≤ p3)
      have hnn3 : (0 : ℚ) ≤ (p3 : ℚ) / ((p3 : ℚ) - 1) := by
        have : (2 : ℚ) ≤ (p3 : ℚ) := by exact_mod_cast hp3_pr.two_le
        exact div_nonneg (by linarith) (by linarith)
      have hprod :
          ((p2 : ℚ) / ((p2 : ℚ) - 1)) * ((p3 : ℚ) / ((p3 : ℚ) - 1)) ≤
          ((311 : ℚ) / ((311 : ℚ) - 1)) * ((311 : ℚ) / ((311 : ℚ) - 1)) :=
        mul_le_mul h2 h3' hnn3 (by norm_num)
      norm_num at hprod h_rem_lo
      linarith
    have hp2_eq : p2 = 239 := by
      by_contra hne
      have h4 := checkExpGeFourBelow_sound 168 [239] 311 exp_ge_four_1aii_168_311
        p2 hp2_lt311 (primeCand_of_prime hp2_pr (by omega)) (by omega) (by simp [hne])
      have := hexp4 p2 hp2_S89
      omega
    subst hp2_eq
    have hp3_q : (2 : ℚ) ≤ (p3 : ℚ) := by exact_mod_cast hp3_pr.two_le
    norm_num at h_rem_lo h_rem_hi
    have hp3_hi : (p3 : ℚ) / ((p3 : ℚ) - 1) ≤
        ((512262 : ℚ) / 500000) * (88 / 89) * (166 / 167) * (238 / 239) := by linarith
    have hp3_lo :
        (2 : ℚ) * (81 / 121) * (4 / 5) * (22 / 23) * (88 / 89) * (166 / 167) * (238 / 239) <
          (p3 : ℚ) / ((p3 : ℚ) - 1) := by linarith
    rw [div_le_iff₀ (by linarith)] at hp3_hi
    rw [lt_div_iff₀ (by linarith)] at hp3_lo
    have hp3_gt : (366 : ℚ) < (p3 : ℚ) := by linarith
    have hp3_lt : (p3 : ℚ) < (370 : ℚ) := by linarith
    have h1 : 366 < p3 := by exact_mod_cast hp3_gt
    have h2 : p3 < 370 := by exact_mod_cast hp3_lt
    have hcases : p3 = 367 ∨ p3 = 368 ∨ p3 = 369 := by omega
    rcases hcases with rfl | rfl | rfl
    · have h367 : 4 ≤ minPrimeExp true 367 := by decide
      have := hexp4 367 hp3_S89
      omega
    · exact absurd hp3_pr (by decide)
    · exact absurd hp3_pr (by decide)

lemma small_1aii_v3_12_71 :
    checkSmallBelowExcl true 90 96721 [167, 239, 311] [] 312 = true := by decide

lemma prod_1aii_v3_12_71 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 * minPrimePower true 71 *
        ∏ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p := by decide

lemma small_1aii_v3_12_no71 :
    checkSmallBelowExcl true 42 96721 W_1aii_list [71] 312 = true := by decide

lemma prod_1aii_v3_12_no71 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_list.toFinset, minPrimePower true p := by decide

lemma prod_1aii_om8_hi :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_om8_list.toFinset, minPrimePower true p := by decide

lemma prod_1aii_v5_16_hi :
    2875229984422060080513468613367977 ≤
      (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p := by decide

lemma small_1aii_ge167_2 :
    checkSmallBelowExcl true 90 57121 [167, 239] [] 240 = true := by decide

lemma small_1aii_89_ge167_2 :
    checkSmallBelowExcl true 74 57121 [167, 239] [89] 240 = true := by decide

lemma small_1aii_no7189_ge167_3 :
    checkSmallBelowExcl true 42 96721 [167, 239, 311] [71, 89] 312 = true := by decide

lemma ceil_1aii_43_873_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([873, 3, 5, 23, p43]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([873, 3, 5, 23, p43]).prod := by decide

lemma prod_1aii_43_uncond :
    2875229984422060080513468613367977 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true p43 * (874 ^ 2) ^ 3 := by decide

lemma ceil_1aii_47_315_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([315, 3, 5, 23, 47]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([315, 3, 5, 23, 47]).prod := by decide

lemma prod_1aii_47_uncond :
    2875229984422060080513468613367977 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true 47 * (316 ^ 2) ^ 3 := by decide

lemma small_1aii_v3_12_71_upper :
    checkUpperLagrangianBelow true 90 200 184188 [167, 239, 311] [] 431 = true := by decide

lemma bound_1aii_v3_12_71_nat :
    2875229984422060080513468613367977 * 3094168 ^ 200 *
      (([167, 239, 311] : List ℕ).map (fun p => (p - 1) ^ 200)).prod ≤
    ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 * minPrimePower true 71) *
      3061875 ^ 200 *
      (([167, 239, 311] : List ℕ).map (fun p => minPrimePower true p * p ^ 200)).prod := by decide

lemma small_1aii_v3_12_no71_upper :
    checkUpperLagrangianBelow true 53 320 294529 W_1aii_list [71] 544 = true := by decide

lemma bound_1aii_v3_12_no71_nat :
    2875229984422060080513468613367977 * 221012 ^ 320 *
      (W_1aii_list.map (fun p => (p - 1) ^ 320)).prod ≤
    ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 23) * 215625 ^ 320 *
      (W_1aii_list.map (fun p => minPrimePower true p * p ^ 320)).prod := by decide

lemma small_1aii_om8_71 :
    checkSmallBelowExcl true 90 124609 [167, 239, 311, 353] [] 354 = true := by decide

lemma prod_1aii_om8_71 :
    2875229984422060080513468613367977 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true 71 *
        ∏ p ∈ ([167, 239, 311, 353] : List ℕ).toFinset, minPrimePower true p := by decide

lemma small_1aii_om8_no71 :
    checkSmallBelowExcl true 53 124609 [89, 167, 239, 311, 353] [71] 354 = true := by decide

lemma prod_1aii_om8_no71 :
    2875229984422060080513468613367977 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ ([89, 167, 239, 311, 353] : List ℕ).toFinset, minPrimePower true p := by decide

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
