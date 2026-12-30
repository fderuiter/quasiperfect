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

lemma W_om8_v3_4_winner_le :
    checkWinnerLe true 460 19958 W_om8_v3_4_list = true := by decide

lemma small_om8_v3_4_lag :
    checkLagrangianBelowExcl true 19 460 19958 W_om8_v3_4_list [23, 31, p43] 303 = true := by decide

lemma cutoff_om8_v3_4_lag : 19958 * 303 ^ 460 ≤ 303 ^ 2 * (303 - 1) ^ 460 := by decide

lemma bound_om8_v3_4_nat :
    119713742078038346977614370919309 * 605 ^ 460 *
      (W_om8_v3_4_list.map (fun p => p ^ 460)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5) * 648 ^ 460 *
      (W_om8_v3_4_list.map (fun p => minPrimePower true p * (p - 1) ^ 460)).prod := by decide

lemma small_67_41_ge3 :
    checkSmallBelowExcl true 19 27889 W_3_71_list [23, 31, 41, p43, 67] 168 = true := by decide

lemma prod_W_67_41_v3_12 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
        ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := by decide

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
    119713742078038346977614370919309 ≤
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

/-- Subcase 1a-iii, Branch 1 (`31 ∣ N, 41 ∣ N`): upper Euler-ceiling Lagrangian at `a = 500`,
    `W = [239, 311, 353]` yields `N ≥ 6.47 × 10^32 > 1.1971 × 10^32`. -/
lemma subcase_1aiii_31_41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : 31 ∣ N) (h41 : 41 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h_omega : 7 ≤ N.primeFactors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
  have _ := hS_prime19
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h31_mem : 31 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31, hN_ne⟩
  have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
  have h31_S : 31 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h31_mem⟩⟩
  set S31 := S.erase 31
  have h41_S31 : 41 ∈ S31 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
  set S_rem := S31.erase 41
  have hT_sub : ([3, 5, 31, 41] : List ℕ).toFinset ⊆ N.primeFactors := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h3_mem
    · exact h5_mem
    · exact h31_mem
    · exact h41_mem
  have h_gt83 :=
    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 31, 41]) (q_max := 83)
      (by decide) (by decide) (by decide) (by decide) hT_sub ceil_1aiii_31_41_83_nat
  have hcard : W_31_41_list.toFinset.card ≤ S_rem.card := by
    rw [W_31_41_card, Finset.card_erase_of_mem h41_S31, Finset.card_erase_of_mem h31_S,
      Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
    omega
  have hprime : ∀ p ∈ S_rem, p.Prime ∧ 89 ≤ p ∧ p ∉ ([] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have hb := Finset.mem_erase.mp ha.2
    have hc := Finset.mem_erase.mp hb.2
    have hd := Finset.mem_erase.mp hc.2
    have hnotT : p ∉ ([3, 5, 31, 41] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1, hd.1]
    have hgt := h_gt83 p hd.2 hnotT
    have hpr := (Nat.mem_primeFactors.mp hd.2).1
    have h89 : 89 ≤ p := by
      by_contra hlt
      have hcases : p = 84 ∨ p = 85 ∨ p = 86 ∨ p = 87 ∨ p = 88 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd hpr (by decide)
    exact ⟨hpr, h89, by simp⟩
  have h_euler_rem :
      ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (160736 : ℚ) / 158875 := by
    have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
    have ha := Finset.mul_prod_erase S31 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S31
    have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h31_S
    have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
    have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
    rw [← ha] at hb
    rw [← hb] at hc
    rw [← hc] at hd
    dsimp only at hd
    rw [← hd] at h_lt
    simp only [Nat.cast_ofNat] at h_lt
    linarith
  have h_prod_le :
      (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        minPrimePower true 41) * ∏ p ∈ S_rem, minPrimePower true p ≤ N := by
    calc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
            minPrimePower true 41) * ∏ p ∈ S_rem, minPrimePower true p
        = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31),
            Finset.mul_prod_erase S31 (minPrimePower true) h41_S31,
            mul_assoc (minPrimePower true 3 * minPrimePower true 5),
            Finset.mul_prod_erase S (minPrimePower true) h31_S,
            mul_assoc (minPrimePower true 3),
            Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
            Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  exact upper_euler_bound_of_fixed (P₀ := 354) h_prod_le (by decide) (by decide)
    (by decide) (by decide) (by decide) W_31_41_nodup hcard hprime h_euler_rem
    W_31_41_winner_le small_31_41_upper cutoff_31_41_upper bound_31_41_nat

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
