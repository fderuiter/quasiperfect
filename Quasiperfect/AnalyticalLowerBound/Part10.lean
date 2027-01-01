import Quasiperfect.AnalyticalLowerBound.Part09

/-!
# Analytical Lower Bound — Part 10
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

lemma small_43_41_no71_no89_2_ge :
    checkSmallBelowExcl true 19 57121 W_2_167_list [23, 31, 41, p43, 71, 89] 240 = true := by decide

lemma small_43_41_89_ge167 :
    checkSmallBelowExcl true 110 27889 [] [] 167 = true := by decide

lemma exp_ge_four_160_321 :
    checkExpGeFourBelow 160 [167, 239, 311] 321 = true := by decide

lemma exp_ge_four_110_220 :
    checkExpGeFourBelow 110 [167] 220 = true := by decide

lemma small_43_no41_om8_ge :
    checkSmallBelowExcl true 19 96721 W_5_no41_list [23, 31, 41, p43] 312 = true := by decide

lemma prod_W_43_no41_om8 :
    2875229984422060080513468613367977 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
        ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := by decide

lemma exp_ge_four_power_below_67 :
    checkExpGeFourPowerBelow 19 (67 ^ 4) [23, 31, 41, p43] 67 = true := by decide

lemma exp_ge_four_power_below_79_no41 :
    checkExpGeFourPowerBelow 19 (79 ^ 4) [23, 31, 41, p43, 67] 79 = true := by decide

lemma small_om8_ge :
    checkSmallBelowExcl true 19 96721 W_om8_list [23, 31, p43] 312 = true := by decide

lemma prod_W_om8_v3_12 :
    2875229984422060080513468613367977 ≤
      (3 ^ 12) * minPrimePower true 5 *
        ∏ p ∈ W_om8_list.toFinset, minPrimePower true p := by decide

lemma small_67_41_ge3 :
    checkSmallBelowExcl true 19 27889 W_3_71_list [23, 31, 41, p43, 67] 168 = true := by decide

lemma small_67_41_no71_no89_ge :
    checkSmallBelowExcl true 19 96721 W_3_167_list [23, 31, 41, p43, 67, 71, 89] 312 = true := by
  decide

lemma prod_W_67_41_no71_no89 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true 67 * ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := by decide

lemma small_67_41_no71_no89_2_ge :
    checkSmallBelowExcl true 19 57121 W_2_167_list [23, 31, 41, p43, 67, 71, 89] 240 = true := by
  decide

lemma exp_ge_four_67_41_no71_89 :
    checkExpGeFourBelow 19 [23, 31, 41, p43, 67, 71, 89, 167] 239 = true := by decide

lemma exp_ge_four_power_67_41_79 :
    checkExpGeFourPowerBelow 19 (79 ^ 4) [23, 31, 41, p43, 67, 71, 89] 79 = true := by decide

lemma small_67_41_89_ge167 :
    checkSmallBelowExcl true 19 27889 [] [23, 31, 41, p43, 67, 71, 89] 167 = true := by decide

lemma small_67_41_71_ge239 :
    checkSmallBelowExcl true 19 57121 [] [23, 31, 41, p43, 67, 71, 89, 167] 239 = true := by decide

lemma small_67_41_71_no89_no167_ge :
    checkSmallBelowExcl true 19 96721 W_2_239_list [23, 31, 41, p43, 67, 71, 89, 167] 312 = true := by
  decide

lemma prod_W_67_41_71_no89_no167 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true 67 * minPrimePower true 71 *
        ∏ p ∈ W_2_239_list.toFinset, minPrimePower true p := by decide

lemma small_67_no41_ge :
    checkSmallBelowExcl true 19 57121 W_4_no41_list [23, 31, 41, p43, 67] 240 = true := by decide

lemma prod_W_67_no41 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide

lemma prod_W_67_no41_v3_12 :
    2875229984422060080513468613367977 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 67 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide

lemma prod_W_67_no41_case2 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 * (79 ^ 4) *
        ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := by decide

lemma exp_ge_four_below_240 :
    checkExpGeFourBelow 19 W_exp2_list 240 = true := by decide

lemma exp_ge_four_below_168 :
    checkExpGeFourBelow 19 W_43_list 168 = true := by decide

lemma exp_ge_four_below_239 :
    checkExpGeFourBelow 19 W_43_list 239 = true := by decide

lemma exp_ge_four_power_below_79 :
    checkExpGeFourPowerBelow 19 (79 ^ 4) [23, 31, p43, 67] 79 = true := by decide

lemma exp_ge_four_power_below_79_small :
    checkExpGeFourPowerBelow 19 (47 ^ 6) [23, 31, p43, 67] 79 = true := by decide

lemma exp_ge_four_power_below_83 :
    checkExpGeFourPowerBelow 19 (83 ^ 4) [23, 31, p43, 67, 79] 83 = true := by decide

lemma euler_W_exp2_lt_two :
    ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < (2 : ℚ) :=
  euler_prod_toFinset_lt_two_of_nat (by decide) (by decide) (by decide)

lemma prod_W_om7_v3_12_exp4 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * (79 ^ 4) *
        ∏ p ∈ W_43_list.toFinset, minPrimePower true p := by decide

lemma prod_W_om7_small_exp4 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * (47 ^ 6) *
        ∏ p ∈ W_43_list.toFinset, minPrimePower true p := by decide

lemma prod_W_om7_two_exp4_79 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 * (83 ^ 4) *
        ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := by decide

lemma prod_W_om7_two_exp4_83 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * (83 ^ 4) * (83 ^ 4) *
        ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := by decide

lemma W_no67_47_41_winner_le :
    checkUpperWinnerLe true 250 162942 W_3_89_list = true := by decide

lemma small_no67_47_41_upper :
    checkUpperLagrangianBelow true 19 250 162942 W_3_89_list [23, 31, 41, p43, 47, 67] 240 = true := by
  decide

lemma cutoff_no67_47_41_upper : 162942 * (240 - 1) ^ 250 ≤ 240 ^ 2 * 240 ^ 250 := by decide

lemma bound_no67_47_41_nat :
    119713742078038346977614370919309 * 3696928 ^ 250 *
      (W_3_89_list.map (fun p => (p - 1) ^ 250)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
      minPrimePower true 47) * 3613125 ^ 250 *
      (W_3_89_list.map (fun p => minPrimePower true p * p ^ 250)).prod := by decide

lemma W_no67_47_no41_winner_le :
    checkWinnerLe true 700 3035 W_4_no41_list = true := by decide

lemma small_no67_47_no41_lag :
    checkLagrangianBelowExcl true 19 700 3035 W_4_no41_list [23, 31, 41, p43, 47, 67] 240 = true := by
  decide

lemma cutoff_no67_47_no41_lag : 3035 * 240 ^ 700 ≤ 240 ^ 2 * (240 - 1) ^ 700 := by decide

lemma bound_no67_47_no41_nat :
    119713742078038346977614370919309 * 28435 ^ 700 *
      (W_4_no41_list.map (fun p => p ^ 700)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 47) * 29808 ^ 700 *
      (W_4_no41_list.map (fun p => minPrimePower true p * (p - 1) ^ 700)).prod := by decide

lemma small_no67_59_41_ge239 :
    checkSmallBelowExcl true 168 57121 [] [] 239 = true := by decide

lemma small_no67_59_41_no71_ge :
    checkSmallBelowExcl true 19 57121 W_3_89_list [23, 31, 41, p43, 59, 67, 71] 240 = true := by
  decide

lemma small_no67_59_41_71_no89_ge :
    checkSmallBelowExcl true 19 57121 W_2_167_list [23, 31, 41, p43, 59, 67, 71, 89] 240 = true := by
  decide

lemma small_no67_59_no41_ge :
    checkSmallBelowExcl true 19 57121 W_4_no41_list [23, 31, 41, p43, 59, 67] 240 = true := by decide

lemma small_exp6_ge_61_pow6 :
    ∀ p ∈ List.range 61, primeCand p = true → 19 ≤ p → p ∉ ([23, 31, p43, 47, 59, 67] : List ℕ) →
      6 ≤ minPrimeExp true p → 61 ^ 6 ≤ minPrimePower true p := by decide

lemma small_31_no41_ge3 :
    checkSmallBelowExcl true 19 27889 W_3_71_list [23, 31, 41] 168 = true := by decide

lemma exp_ge_four_power_below_43 :
    checkExpGeFourPowerBelow 19 (p43 ^ 4) [23, 31, 41] p43 = true := by decide

lemma exp_ge_six_power_below_47 :
    ∀ p ∈ List.range 47, primeCand p = true → 19 ≤ p → p ∉ ([23, 31, p43] : List ℕ) →
      6 ≤ minPrimeExp true p → 47 ^ 6 ≤ minPrimePower true p := by decide

lemma exp_ge_eight_power_below_73 :
    ∀ p ∈ List.range 73, primeCand p = true → 19 ≤ p → p ∉ ([23, 31, p43, 67] : List ℕ) →
      8 ≤ minPrimeExp true p → 73 ^ 8 ≤ minPrimePower true p := by decide

lemma W_43_41_om8_winner_le :
    checkUpperWinnerLe true 200 132125 W_4_no41_list = true := by decide

lemma small_43_41_om8_upper :
    checkUpperLagrangianBelow true 19 200 132125 W_4_no41_list [23, 31, 41, p43] 240 = true := by
  decide

lemma cutoff_43_41_om8_upper : 132125 * (240 - 1) ^ 200 ≤ 240 ^ 2 * 240 ^ 200 := by decide

lemma bound_43_41_om8_nat :
    2875229984422060080513468613367977 * 1125152 ^ 200 *
      (W_4_no41_list.map (fun p => (p - 1) ^ 200)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
      minPrimePower true p43) * 1101875 ^ 200 *
      (W_4_no41_list.map (fun p => minPrimePower true p * p ^ 200)).prod := by decide

lemma W_om8_q67_winner_le :
    checkUpperWinnerLe true 100 86875 W_exp2_list = true := by decide

lemma small_om8_q67_upper :
    checkUpperLagrangianBelow true 19 100 86875 W_exp2_list [23, 31, p43, 67] 240 = true := by
  decide

lemma cutoff_om8_q67_upper : 86875 * (240 - 1) ^ 100 ≤ 240 ^ 2 * 240 ^ 100 := by decide

lemma bound_om8_q67_nat :
    2875229984422060080513468613367977 * 221012 ^ 100 *
      (W_exp2_list.map (fun p => (p - 1) ^ 100)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67) * 209375 ^ 100 *
      (W_exp2_list.map (fun p => minPrimePower true p * p ^ 100)).prod := by decide

lemma small_p19_v3_12_41_3 :
    ∀ p ∈ List.range 41, primeCand p = true → 19 ≤ p → 41 ^ 3 ≤ p ^ (minPrimeExp true p + 1) := by
  decide

/-- Tight upper Euler ceiling for `3, 5 ∣ N`, `v_3(N) ≥ 12`, `ω(N) = 7`, and remaining primes
    `≥ 19`: `∏ p ∈ N.primeFactors, p / (p - 1) ≤ 4001 / 2000`. -/
lemma euler_prod_le_v3_ge_12 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv3 : 12 ≤ N.factorization 3) (h_omega : N.primeFactors.card = 7)
    (hS_prime : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (4001 : ℚ) / 2000 := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_tot_eq : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have hT_pos : (0 : ℚ) < (N.totient : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
    have hT_ne : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
    have h_id := Nat.totient_mul_prod_primeFactors N
    have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
        ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      rw [Nat.cast_sub (Nat.mem_primeFactors.mp hp).1.one_le, Nat.cast_one]
    have h_id_q : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
        (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
      have h_cast : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
          (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
      rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at h_cast
      exact h_cast
    have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      linarith
    rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne h_prod_pred_ne]
    linarith [h_id_q]
  have h_abund_le : abundancy_index N ≤ (2 : ℚ) + 1 / (531441 : ℚ) := by
    have hN_ge : (531441 : ℚ) ≤ (N : ℚ) := by
      have h3_12 : 3 ^ 12 ∣ N :=
        (Nat.Prime.pow_dvd_iff_le_factorization (by decide) (Nat.ne_of_gt h_qpn.1)).mpr hv3
      have hle : 531441 ≤ N := Nat.le_of_dvd h_qpn.1 h3_12
      exact_mod_cast hle
    have h_eq : abundancy_index N = 2 + 1 / (N : ℚ) := by
      unfold abundancy_index
      have h_sig : (sigma N : ℚ) = 2 * (N : ℚ) + 1 := by exact_mod_cast h_qpn.2
      have hN_ne : (N : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr h_qpn.1)
      rw [h_sig, add_div, mul_div_cancel_right₀ _ hN_ne]
    rw [h_eq]
    have h1 : 1 / (N : ℚ) ≤ 1 / (531441 : ℚ) := one_div_le_one_div_of_le (by norm_num) hN_ge
    linarith
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hS_card : S.card = 5 := by
    rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega]
  have hv5 : 6 ≤ N.factorization 5 :=
    le_trans (by decide : 6 ≤ minPrimeExp true 5)
      (minPrimeExp_le_factorization h_qpn true (fun _ => h3) h5_mem)
  have h_fac_le : ∀ p ∈ N.primeFactors,
      (1 : ℚ) / (1 - (1 : ℚ) / (p : ℚ) ^ (N.factorization p + 1)) ≤
        if p = 3 then (1594323 : ℚ) / 1594322
        else if p = 5 then (78125 : ℚ) / 78124
        else (68921 : ℚ) / 68920 := by
    intro p hp
    have hpow_ge : (if p = 3 then (1594323 : ℕ) else if p = 5 then 78125 else 68921) ≤
        p ^ (N.factorization p + 1) := by
      split_ifs with h3p h5p
      · subst h3p
        exact le_trans (by decide : 1594323 ≤ 3 ^ 13) (Nat.pow_le_pow_right (by decide) (by omega))
      · subst h5p
        exact le_trans (by decide : 78125 ≤ 5 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega))
      · have hpS : p ∈ S := Finset.mem_erase.mpr ⟨h5p, Finset.mem_erase.mpr ⟨h3p, hp⟩⟩
        have ⟨hpr, h19, _⟩ := hS_prime p hpS
        have hmpe := minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp
        have h1 : p ^ (minPrimeExp true p + 1) ≤ p ^ (N.factorization p + 1) :=
          Nat.pow_le_pow_right hpr.one_le (Nat.add_le_add_right hmpe 1)
        by_cases hlt : p < 41
        · exact le_trans (small_p19_v3_12_41_3 p (List.mem_range.mpr hlt)
            (primeCand_of_prime hpr (by omega)) h19) h1
        · have hge41 : 41 ≤ p := Nat.le_of_not_lt hlt
          have hge2 : 2 ≤ minPrimeExp true p := minPrimeExp_ge_two true p
          exact le_trans (by decide : 68921 ≤ 41 ^ 3)
            (le_trans (Nat.pow_le_pow_left hge41 3)
              (le_trans (Nat.pow_le_pow_right hpr.one_le (by omega)) h1))
    set B : ℕ := if p = 3 then 1594323 else if p = 5 then 78125 else 68921
    have hB_ge2 : (2 : ℚ) ≤ (B : ℚ) := by
      dsimp only [B]; split_ifs <;> norm_num
    have hP_ge_B : (B : ℚ) ≤ (p : ℚ) ^ (N.factorization p + 1) := by exact_mod_cast hpow_ge
    have h_inv_le : (1 : ℚ) / (p : ℚ) ^ (N.factorization p + 1) ≤ 1 / (B : ℚ) :=
      one_div_le_one_div_of_le (by linarith) hP_ge_B
    have h_den_pos : (0 : ℚ) < 1 - 1 / (B : ℚ) := by
      have : (1 : ℚ) / (B : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    have h_le_B : (1 : ℚ) / (1 - (1 : ℚ) / (p : ℚ) ^ (N.factorization p + 1)) ≤
        (1 : ℚ) / (1 - 1 / (B : ℚ)) := one_div_le_one_div_of_le h_den_pos (by linarith)
    have h_eq_B : (1 : ℚ) / (1 - 1 / (B : ℚ)) =
        if p = 3 then (1594323 : ℚ) / 1594322
        else if p = 5 then (78125 : ℚ) / 78124
        else (68921 : ℚ) / 68920 := by
      dsimp only [B]; split_ifs <;> norm_num
    linarith
  have h_prod_tail :
      ∏ p ∈ N.primeFactors,
        (p : ℚ) ^ (N.factorization p + 1) / ((p : ℚ) ^ (N.factorization p + 1) - 1) ≤
        ((1594323 : ℚ) / 1594322) * ((78125 : ℚ) / 78124) * ((68921 : ℚ) / 68920) ^ 5 := by
    have h_rew :
        ∏ p ∈ N.primeFactors,
          (p : ℚ) ^ (N.factorization p + 1) / ((p : ℚ) ^ (N.factorization p + 1) - 1) =
        ∏ p ∈ N.primeFactors, (1 : ℚ) / (1 - (1 : ℚ) / (p : ℚ) ^ (N.factorization p + 1)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      have hpow : (2 : ℚ) ≤ (p : ℚ) ^ (N.factorization p + 1) :=
        le_trans hp2 (le_trans (pow_one _).symm.le (pow_le_pow_right₀ (by linarith) (Nat.succ_pos _)))
      field_simp [show (p : ℚ) ^ (N.factorization p + 1) ≠ 0 by linarith,
        show (p : ℚ) ^ (N.factorization p + 1) - 1 ≠ 0 by linarith]
    rw [h_rew]
    have h1 := Finset.prod_le_prod (f := fun (p : ℕ) =>
        (1 : ℚ) / (1 - (1 : ℚ) / (p : ℚ) ^ (N.factorization p + 1)))
      (g := fun (p : ℕ) => if p = 3 then (1594323 : ℚ) / 1594322
        else if p = 5 then (78125 : ℚ) / 78124 else (68921 : ℚ) / 68920)
      (s := N.primeFactors)
      (fun p hp => by
        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        have hpow : (2 : ℚ) ≤ (p : ℚ) ^ (N.factorization p + 1) :=
          le_trans hp2 (le_trans (pow_one _).symm.le (pow_le_pow_right₀ (by linarith) (Nat.succ_pos _)))
        have hlt1 : (1 : ℚ) / (p : ℚ) ^ (N.factorization p + 1) < 1 := by
          rw [div_lt_one (by linarith)]; linarith
        exact div_nonneg (by norm_num) (by linarith))
      h_fac_le
    refine le_trans h1 ?_
    rw [← Finset.mul_prod_erase N.primeFactors _ h3_mem,
      ← Finset.mul_prod_erase S1 _ h5_S1]
    simp only [↓reduceIte, show (5 : ℕ) ≠ 3 by decide]
    have hS_eq : ∏ p ∈ S, (if p = 3 then (1594323 : ℚ) / 1594322
        else if p = 5 then (78125 : ℚ) / 78124 else (68921 : ℚ) / 68920) =
        ((68921 : ℚ) / 68920) ^ 5 := by
      calc ∏ p ∈ S, _ = ∏ _p ∈ S, ((68921 : ℚ) / 68920) := by
            apply Finset.prod_congr rfl
            intro p hp
            have hne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
            have hne3 : p ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
            simp [hne3, hne5]
        _ = ((68921 : ℚ) / 68920) ^ S.card := Finset.prod_const _
        _ = ((68921 : ℚ) / 68920) ^ 5 := by rw [hS_card]
    rw [hS_eq, mul_assoc]
  rw [← h_tot_eq, h_decomp]
  have h_abund_nn : (0 : ℚ) ≤ abundancy_index N := by
    unfold abundancy_index
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h_tail_nn : (0 : ℚ) ≤
      ∏ p ∈ N.primeFactors,
        (p : ℚ) ^ (N.factorization p + 1) / ((p : ℚ) ^ (N.factorization p + 1) - 1) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have hpow : (2 : ℚ) ≤ (p : ℚ) ^ (N.factorization p + 1) :=
      le_trans hp2 (le_trans (pow_one _).symm.le (pow_le_pow_right₀ (by linarith) (Nat.succ_pos _)))
    exact div_nonneg (by linarith) (by linarith)
  have h_mul := mul_le_mul h_abund_le h_prod_tail h_tail_nn (by norm_num)
  have h_num :
      ((2 : ℚ) + 1 / (531441 : ℚ)) *
        (((1594323 : ℚ) / 1594322) * ((78125 : ℚ) / 78124) * ((68921 : ℚ) / 68920) ^ 5) ≤
      (4001 : ℚ) / 2000 := by norm_num
  linarith

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
