import Quasiperfect.AnalyticalLowerBound.Part19

/-!
# Analytical Lower Bound — Part 20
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

lemma bound_1b_7_13_no41_winner_le :
    checkUpperWinnerLe true 50 113621 [71, 89, 167, 239, 311] = true := by decide

lemma small_1b_7_13_no41_upper :
    checkUpperLagrangianBelow true 19 50 113621 [71, 89, 167, 239, 311] [17, 41] 312 = true := by
  decide

lemma cutoff_1b_7_13_no41_upper : 113621 * (312 - 1) ^ 50 ≤ 312 ^ 2 * 312 ^ 50 := by decide

lemma bound_1b_7_13_no41_nat :
    1002761148768862109645658188039841 * 60276 ^ 50 *
      (([71, 89, 167, 239, 311] : List ℕ).map (fun p => (p - 1) ^ 50)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13) * 56875 ^ 50 *
      (([71, 89, 167, 239, 311] : List ℕ).map (fun p => minPrimePower true p * p ^ 50)).prod := by
  decide

lemma bound_1b_7_13_41_v3_12_nat :
    1002761148768862109645658188039841 * 482208 ^ 270 *
      (W_1aii_list.map (fun p => (p - 1) ^ 270)).prod ≤
    ((3 ^ 12) * minPrimePower true 7 * minPrimePower true 13 * minPrimePower true 41) *
      466375 ^ 270 * (W_1aii_list.map (fun p => minPrimePower true p * p ^ 270)).prod := by
  decide

lemma W_1b_7_13_41_no71_winner_le :
    checkWinnerLe true 180 49480 [p43, 89, 167, 239] = true := by decide

lemma small_1b_7_13_41_no71_lag :
    checkLagrangianBelowExcl true 31 180 49480 [p43, 89, 167, 239] [41, 71] 301 = true := by
  decide

lemma cutoff_1b_7_13_41_no71_lag : 49480 * 301 ^ 180 ≤ 301 ^ 2 * (301 - 1) ^ 180 := by decide

lemma bound_1b_7_13_41_no71_nat :
    1002761148768862109645658188039841 * 451451 ^ 180 *
      (([p43, 89, 167, 239] : List ℕ).map (fun p => p ^ 180)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 * minPrimePower true 41) *
      466560 ^ 180 *
      (([p43, 89, 167, 239] : List ℕ).map (fun p => minPrimePower true p * (p - 1) ^ 180)).prod := by
  decide

lemma W_1b_7_13_41_71_no89_winner_le :
    checkWinnerLe true 460 19958 [67, 167, 239] = true := by decide

lemma small_1b_7_13_41_71_no89_lag :
    checkLagrangianBelowExcl true 53 460 19958 [67, 167, 239] [71, 89] 303 = true := by decide

lemma cutoff_1b_7_13_41_71_no89_lag : 19958 * 303 ^ 460 ≤ 303 ^ 2 * (303 - 1) ^ 460 := by decide

lemma bound_1b_7_13_41_71_no89_nat :
    1002761148768862109645658188039841 * 4579003 ^ 460 *
      (([67, 167, 239] : List ℕ).map (fun p => p ^ 460)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 *
      minPrimePower true 41 * minPrimePower true 71) * 4665600 ^ 460 *
      (([67, 167, 239] : List ℕ).map (fun p => minPrimePower true p * (p - 1) ^ 460)).prod := by
  decide

def W_1b_7_no13_no17_list : List ℕ := [23, 41, p43, 71, 89, 167]

lemma W_1b_7_no13_no17_nodup : W_1b_7_no13_no17_list.Nodup := by decide

lemma W_1b_7_no13_no17_card : W_1b_7_no13_no17_list.toFinset.card = 6 := by decide

lemma W_1b_7_no13_no17_winner_le :
    checkWinnerLe true 310 4334 W_1b_7_no13_no17_list = true := by decide

lemma small_1b_7_no13_no17_lag :
    checkLagrangianBelowExcl true 11 310 4334 W_1b_7_no13_no17_list [13, 17] 168 = true := by
  decide

lemma cutoff_1b_7_no13_no17_lag : 4334 * 168 ^ 310 ≤ 168 ^ 2 * (168 - 1) ^ 310 := by decide

lemma bound_1b_7_no13_no17_nat :
    1002761148768862109645658188039841 * 7 ^ 310 *
      (W_1b_7_no13_no17_list.map (fun p => p ^ 310)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7) * 8 ^ 310 *
      (W_1b_7_no13_no17_list.map (fun p => minPrimePower true p * (p - 1) ^ 310)).prod := by
  decide

lemma ceil_1b_7_17_13_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([13, 3, 7, 17]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([13, 3, 7, 17]).prod := by
  decide

lemma ceil_1b_7_17_23_29_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([29, 3, 7, 17, 23]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([29, 3, 7, 17, 23]).prod := by
  decide

lemma ceil_1b_7_17_23_41_113_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([113, 3, 7, 17, 23, 41]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([113, 3, 7, 17, 23, 41]).prod := by
  decide

lemma ceil_1b_7_17_23_43_105_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM *
        (([105, 3, 7, 17, 23, p43]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([105, 3, 7, 17, 23, p43]).prod := by
  decide

lemma small_1b_7_17_23_43_ge167 :
    checkSmallBelowExcl true 106 27889 [] [] 167 = true := by decide

lemma ceil_1b_7_17_31_19_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([19, 3, 7, 17, 31]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([19, 3, 7, 17, 31]).prod := by
  decide

lemma W_1b_7_17_23_winner_le :
    checkUpperWinnerLe true 270 230765 W_1aii_list = true := by
  decide

lemma small_1b_7_17_23_upper :
    checkUpperLagrangianBelow true 30 270 230765 W_1aii_list [] 312 = true := by
  decide

lemma cutoff_1b_7_17_23_upper : 230765 * (312 - 1) ^ 270 ≤ 312 ^ 2 * 312 ^ 270 := by
  decide

lemma bound_1b_7_17_23_nat :
    2027612444754291998601558628584 * 1768096 ^ 270 *
      (W_1aii_list.map (fun p => (p - 1) ^ 270)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
      minPrimePower true 23) * 1710625 ^ 270 *
      (W_1aii_list.map (fun p => minPrimePower true p * p ^ 270)).prod := by
  decide

lemma W_1b_7_13_le : ∀ p ∈ W_1b_7_13_list.toFinset, minPrimePower true p ≤ 57121 := by decide

lemma small_1b_7_17_23_om9 :
    checkSmallBelowExcl true 30 57121 W_1b_7_13_list [] 240 = true := by decide

lemma prod_1b_7_17_23_om9 :
    1002761148768862109645658188039841 ≤
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true 23 * ∏ p ∈ W_1b_7_13_list.toFinset, minPrimePower true p := by decide

lemma small_1b_7_17_23_no41_43 :
    checkSmallBelowExcl true 30 27889 W_3_71_list [41, p43] 168 = true := by decide

lemma small_exp4_ge_67_pow4 :
    ∀ p ∈ List.range 67, primeCand p = true → 19 ≤ p → p ∉ ([23, 31, 41, p43] : List ℕ) →
      4 ≤ minPrimeExp true p → 67 ^ 4 ≤ minPrimePower true p := by decide

lemma W_43_nodup : W_43_list.Nodup := by decide

lemma W_1b_7_17_31_winner_le :
    checkUpperWinnerLe true 170 111848 W_43_list = true := by
  decide

lemma small_1b_7_17_31_upper :
    checkUpperLagrangianBelow true 20 170 111848 W_43_list [23, 31] 232 = true := by
  decide

lemma cutoff_1b_7_17_31_upper : 111848 * (232 - 1) ^ 170 ≤ 232 ^ 2 * 232 ^ 170 := by
  decide

lemma bound_1b_7_17_31_nat :
    585979996533990387595850443660776 * 482208 ^ 170 *
      (W_43_list.map (fun p => (p - 1) ^ 170)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
      minPrimePower true 31) * 461125 ^ 170 *
      (W_43_list.map (fun p => minPrimePower true p * p ^ 170)).prod := by
  decide

lemma small_1b_7_17_43_om9 :
    checkSmallBelowExcl true 19 57121 W_1b_7_13_list [23, 31, p43] 240 = true := by decide

lemma prod_1b_7_17_43_om9 :
    1002761148768862109645658188039841 ≤
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * ∏ p ∈ W_1b_7_13_list.toFinset, minPrimePower true p := by decide

def W_4_41_list : List ℕ := [41, 71, 89, 167]

lemma W_4_41_card : W_4_41_list.toFinset.card = 4 := by decide

lemma W_4_41_le : ∀ p ∈ W_4_41_list.toFinset, minPrimePower true p ≤ 27889 := by decide

lemma small_1b_7_17_43_v3_12 :
    checkSmallBelowExcl true 19 27889 W_4_41_list [23, 31, p43] 168 = true := by decide

lemma prod_1b_7_17_43_v3_12 :
    1002761148768862109645658188039841 ≤
      (3 ^ 12) * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * ∏ p ∈ W_4_41_list.toFinset, minPrimePower true p := by decide

lemma small_1b_7_17_43_case2 :
    checkSmallBelowExcl true 19 7921 W_3_41_list [23, 31, p43] 90 = true := by decide

lemma prod_1b_7_17_43_no41 :
    4075916842980852077841736847121 ≤
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide

lemma small_1b_7_17_43_41_no71 :
    checkSmallBelowExcl true 19 57121 W_3_89_list [23, 31, 41, p43, 71] 240 = true := by decide

lemma prod_1b_7_17_43_41_no71 :
    4075916842980852077841736847121 ≤
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * minPrimePower true 41 *
        ∏ p ∈ W_3_89_list.toFinset, minPrimePower true p := by decide

lemma small_1b_7_17_43_41_71_no89 :
    checkSmallBelowExcl true 19 57121 W_2_167_list [23, 31, 41, p43, 71, 89] 240 = true := by decide

lemma prod_1b_7_17_43_41_71_no89 :
    2590000000000000000000000000000 ≤
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
        ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p := by decide

lemma small_1b_7_17_43_ge293_pow6 :
    ∀ p ∈ List.range 302, primeCand p = true → 278 ≤ p → p ≠ 287 → p ≠ 299 →
      293 ^ 6 ≤ minPrimePower true p := by
  decide

def W_1b_rem_no41_list : List ℕ := [67, 71, 89, 167, 239]

lemma W_1b_rem_no41_nodup : W_1b_rem_no41_list.Nodup := by decide

lemma W_1b_rem_no41_card : W_1b_rem_no41_list.toFinset.card = 5 := by decide

lemma W_1b_rem_no41_winner_le :
    checkWinnerLe true 500 10937 W_1b_rem_no41_list = true := by decide

lemma small_1b_rem_no41_lag :
    checkLagrangianBelowExcl true 19 500 10937 W_1b_rem_no41_list [23, 31, 41, p43] 268 = true := by
  decide

lemma cutoff_1b_rem_no41_lag : 10937 * 268 ^ 500 ≤ 268 ^ 2 * (268 - 1) ^ 500 := by decide

lemma bound_1b_rem_no41_nat :
    1002761148768862109645658188039841 * 14399 ^ 500 *
      (W_1b_rem_no41_list.map (fun p => p ^ 500)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17) * 15552 ^ 500 *
      (W_1b_rem_no41_list.map (fun p => minPrimePower true p * (p - 1) ^ 500)).prod := by
  decide

lemma bound_1b_rem_41_om9_nat :
    1002761148768862109645658188039841 * 590359 ^ 500 *
      (W_1b_rem_no41_list.map (fun p => p ^ 500)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 * minPrimePower true 41) *
      622080 ^ 500 *
      (W_1b_rem_no41_list.map (fun p => minPrimePower true p * (p - 1) ^ 500)).prod := by
  decide

def W_1b_rem_v3_4_list : List ℕ := [41, 67, 71, 89, 167]

lemma W_1b_rem_v3_4_nodup : W_1b_rem_v3_4_list.Nodup := by decide

lemma W_1b_rem_v3_4_card : W_1b_rem_v3_4_list.toFinset.card = 5 := by decide

lemma W_1b_7_17_rem_v3_4_winner_le :
    checkWinnerLe true 760 291 W_1b_rem_v3_4_list = true := by
  decide

lemma small_1b_7_17_rem_v3_4_lag :
    checkLagrangianBelowExcl true 19 760 291 W_1b_rem_v3_4_list [23, 31, p43] 168 = true := by
  decide

lemma cutoff_1b_7_17_rem_v3_4_lag : 291 * 168 ^ 760 ≤ 168 ^ 2 * (168 - 1) ^ 760 := by
  decide

lemma bound_1b_7_17_rem_v3_4_nat :
    119713742078038346977614370919309 * 14399 ^ 760 *
      (W_1b_rem_v3_4_list.map (fun p => p ^ 760)).prod ≤
    (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17) * 15552 ^ 760 *
      (W_1b_rem_v3_4_list.map (fun p => minPrimePower true p * (p - 1) ^ 760)).prod := by
  decide

lemma W_exp2_nodup : W_exp2_list.Nodup := by decide

lemma W_exp2_card : W_exp2_list.toFinset.card = 5 := by decide

lemma W_1b_7_17_rem_winner_le :
    checkWinnerLe true 390 11134 W_exp2_list = true := by
  decide

lemma small_1b_7_17_rem_lag :
    checkLagrangianBelowExcl true 19 390 11134 W_exp2_list [23, 31, p43] 240 = true := by
  decide

lemma cutoff_1b_7_17_rem_lag : 11134 * 240 ^ 390 ≤ 240 ^ 2 * (240 - 1) ^ 390 := by decide

lemma bound_1b_7_17_rem_v3_12_nat :
    1002761148768862109645658188039841 * 119 ^ 390 *
      (W_exp2_list.map (fun p => p ^ 390)).prod ≤
    ((3 ^ 12) * minPrimePower true 7 * minPrimePower true 17) * 128 ^ 390 *
      (W_exp2_list.map (fun p => minPrimePower true p * (p - 1) ^ 390)).prod := by
  decide

/-- Subcase 1b, Branch `3, 7, 17, 43, 41, 71, 89 ∣ N` with `v_3(N) = 4`: sharp Euler product
    ceiling `≤ 1004420/500000` via `tail_correction_bound_generic 211`. -/
lemma euler_N_1b_7_17_43_v3_4 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h7_mem : 7 ∈ N.primeFactors)
    (h17_mem : 17 ∈ N.primeFactors) (h43_mem : p43 ∈ N.primeFactors)
    (h41_mem : 41 ∈ N.primeFactors) (h71_mem : 71 ∈ N.primeFactors)
    (h89_mem : 89 ∈ N.primeFactors) (hv3_4 : N.factorization 3 = 4)
    {S89 : Finset ℕ} (hS89_sub : S89 ⊆ N.primeFactors)
    (h_S89_ge265 : ∀ r ∈ S89, 265 ≤ r)
    (h_S89_prime : ∀ r ∈ S89, r.Prime)
    (h_corr_split :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
        (((7 ^ (N.factorization 7 + 1) : ℚ) / (7 ^ (N.factorization 7 + 1) - 1)) *
          (((17 ^ (N.factorization 17 + 1) : ℚ) / (17 ^ (N.factorization 17 + 1) - 1)) *
            (((p43 ^ (N.factorization p43 + 1) : ℚ) / (p43 ^ (N.factorization p43 + 1) - 1)) *
              (((41 ^ (N.factorization 41 + 1) : ℚ) / (41 ^ (N.factorization 41 + 1) - 1)) *
                (((71 ^ (N.factorization 71 + 1) : ℚ) / (71 ^ (N.factorization 71 + 1) - 1)) *
                  (((89 ^ (N.factorization 89 + 1) : ℚ) / (89 ^ (N.factorization 89 + 1) - 1)) *
                    ∏ r ∈ S89,
                      ((r ^ (N.factorization r + 1) : ℚ) / (r ^ (N.factorization r + 1) - 1))))))))) :
    ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (1004420 : ℚ) / 500000 := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_tot_eq := totient_ratio_eq_euler_prod h_qpn
  have h_omega7 : 7 ≤ N.primeFactors.card := by
    have hsub : ({3, 7, 17, p43, 41, 71, 89} : Finset ℕ) ⊆ N.primeFactors := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨by decide, h3, Nat.ne_of_gt h_qpn.1⟩
      · exact h7_mem
      · exact h17_mem
      · exact h43_mem
      · exact h41_mem
      · exact h71_mem
      · exact h89_mem
    exact le_trans (by decide : 7 ≤ ({3, 7, 17, p43, 41, 71, 89} : Finset ℕ).card)
      (Finset.card_le_card hsub)
  have h_abund_le := abundancy_le_baseline h_qpn h_omega7
  let corr : ℕ → ℚ := fun p =>
    (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)
  have h_corr_nn : ∀ p ∈ N.primeFactors, (0 : ℚ) ≤ corr p := by
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have hpow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
      calc (1 : ℚ) < (p : ℚ) := by linarith
        _ = (p : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℚ) ^ (N.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    exact div_nonneg (by linarith) (by linarith)
  have h_corr3 : corr 3 = (243 : ℚ) / 242 := by simp only [corr, hv3_4]; norm_num
  have h_corr_bound : ∀ (p k : ℕ), p ∈ N.primeFactors → k ≤ N.factorization p →
      corr p ≤ ((p ^ (k + 1) : ℕ) : ℚ) / (((p ^ (k + 1) : ℕ) : ℚ) - 1) := by
    intro p k hp hk
    have hpr := (Nat.mem_primeFactors.mp hp).1
    have hpow : p ^ (k + 1) ≤ p ^ (N.factorization p + 1) :=
      Nat.pow_le_pow_right hpr.one_le (by omega)
    have hge2 : 2 ≤ p ^ (k + 1) := by
      calc 2 ≤ p := hpr.two_le
        _ = p ^ 1 := (pow_one _).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hpr.one_le (by omega)
    have hle := frac_div_pred_antitone hge2 hpow
    simpa [corr, Nat.cast_pow] using hle
  have h_c7 : corr 7 ≤ (16807 : ℚ) / 16806 := by
    have hv := minPrimeExp_le_factorization h_qpn true (fun _ => h3) h7_mem
    have h := h_corr_bound 7 4 h7_mem hv; norm_num at h; exact h
  have h_c17 : corr 17 ≤ (4913 : ℚ) / 4912 := by
    have hv := qpn_factorization_ge_two h_qpn h17_mem
    have h := h_corr_bound 17 2 h17_mem hv; norm_num at h; exact h
  have h_c43 : corr p43 ≤ (147008443 : ℚ) / 147008442 := by
    have hv := minPrimeExp_le_factorization h_qpn true (fun _ => h3) h43_mem
    have h := h_corr_bound p43 4 h43_mem hv; norm_num [p43] at h; exact h
  have h_c41 : corr 41 ≤ (68921 : ℚ) / 68920 := by
    have hv := qpn_factorization_ge_two h_qpn h41_mem
    have h := h_corr_bound 41 2 h41_mem hv; norm_num at h; exact h
  have h_c71 : corr 71 ≤ (357911 : ℚ) / 357910 := by
    have hv := qpn_factorization_ge_two h_qpn h71_mem
    have h := h_corr_bound 71 2 h71_mem hv; norm_num at h; exact h
  have h_c89 : corr 89 ≤ (704969 : ℚ) / 704968 := by
    have hv := qpn_factorization_ge_two h_qpn h89_mem
    have h := h_corr_bound 89 2 h89_mem hv; norm_num at h; exact h
  have h_cS89 : ∏ r ∈ S89, corr r ≤ (264600 : ℚ) / 264599 := by
    have h_le_c3 : ∏ r ∈ S89, corr r ≤ ∏ r ∈ S89, ((r : ℚ) ^ 3 / ((r : ℚ) ^ 3 - 1)) := by
      apply Finset.prod_le_prod (fun r hr => h_corr_nn r (hS89_sub hr))
      intro r hr
      exact correction_factor_le_cube_factor (by have := h_S89_ge265 r hr; omega)
        (qpn_factorization_ge_two h_qpn (hS89_sub hr))
    have h_tail :=
      NumberTheory.RationalBounds.tail_correction_bound_generic 211 (by decide) S89
        (fun r hr => by have := h_S89_ge265 r hr; omega)
        (fun r hr => h_S89_prime r hr)
    have h_tail_val :
        (6 * (6 * (((211 - 1) / 6 : ℕ) : ℚ)) ^ 2) /
          (6 * (6 * (((211 - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) = (264600 : ℚ) / 264599 := by
      norm_num
    linarith
  have h_nnS : (0 : ℚ) ≤ ∏ r ∈ S89, corr r :=
    Finset.prod_nonneg (fun r hr => h_corr_nn r (hS89_sub hr))
  have h_all :
      ∏ p ∈ N.primeFactors, corr p ≤
        ((243 : ℚ) / 242) * (((16807 : ℚ) / 16806) * (((4913 : ℚ) / 4912) *
          (((147008443 : ℚ) / 147008442) * (((68921 : ℚ) / 68920) *
            (((357911 : ℚ) / 357910) * (((704969 : ℚ) / 704968) *
              ((264600 : ℚ) / 264599))))))) := by
    rw [show ∏ p ∈ N.primeFactors, corr p =
        corr 3 * (corr 7 * (corr 17 * (corr p43 *
          (corr 41 * (corr 71 * (corr 89 * ∏ r ∈ S89, corr r)))))) from h_corr_split, h_corr3]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h7n := h_corr_nn 7 h7_mem; have h17n := h_corr_nn 17 h17_mem
    have h43n := h_corr_nn p43 h43_mem; have h41n := h_corr_nn 41 h41_mem
    have h71n := h_corr_nn 71 h71_mem; have h89n := h_corr_nn 89 h89_mem
    refine mul_le_mul h_c7 (mul_le_mul h_c17 (mul_le_mul h_c43
      (mul_le_mul h_c41 (mul_le_mul h_c71 (mul_le_mul h_c89 h_cS89 h_nnS (by norm_num))
        (mul_nonneg h89n h_nnS) (by norm_num))
        (mul_nonneg h71n (mul_nonneg h89n h_nnS)) (by norm_num))
        (mul_nonneg h41n (mul_nonneg h71n (mul_nonneg h89n h_nnS))) (by norm_num))
        (mul_nonneg h43n (mul_nonneg h41n (mul_nonneg h71n (mul_nonneg h89n h_nnS))))
          (by norm_num))
        (mul_nonneg h17n (mul_nonneg h43n (mul_nonneg h41n (mul_nonneg h71n
          (mul_nonneg h89n h_nnS))))) (by norm_num)
  have h_nn_all : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors, corr p :=
    Finset.prod_nonneg h_corr_nn
  have h_prod_le :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
          (((243 : ℚ) / 242) * (((16807 : ℚ) / 16806) * (((4913 : ℚ) / 4912) *
            (((147008443 : ℚ) / 147008442) * (((68921 : ℚ) / 68920) *
              (((357911 : ℚ) / 357910) * (((704969 : ℚ) / 704968) *
                ((264600 : ℚ) / 264599)))))))) := by
    rw [← h_tot_eq, h_decomp]
    exact mul_le_mul h_abund_le h_all h_nn_all (by norm_num)
  linarith

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
