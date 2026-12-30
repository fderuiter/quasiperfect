import Quasiperfect.AnalyticalLowerBound.Part08

/-!
# Analytical Lower Bound — Part 9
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

/-- Subcase 1a-ii: every quasiperfect number divisible by `3`, `5`, and `23` with
    `19845 ≤ τ(N)` and `22 ≤ Ω(N)` satisfies `119713742078038346977614370919309 ≤ N`
    (`> 5.9285 × 10^32`), coupling `val_3_mod_12`, the `71 ∣ N` Euler-ceiling split,
    `ω = 7` vs `ω ≥ 8`, and `τ(N) ≥ 19845`. -/
theorem qpn_lower_bound_div_3_5_23 (h_bounds : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h23 : 23 ∣ N)
    (h_tau : 19845 ≤ N.divisors.card)
    (_h_bigOmega : 22 ≤ N.factorization.sum (fun _ k => k)) :
    119713742078038346977614370919309 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h23_mem : 23 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hN_ne⟩
  have h_omega : 7 ≤ N.primeFactors.card := by
    have h := qpn_hagis1982_omega_bound_of_cert h_bounds h_qpn
    simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h
    exact h
  have hT_sub : ([3, 5, 23] : List ℕ).toFinset ⊆ N.primeFactors := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h3_mem
    · exact h5_mem
    · exact h23_mem
  have h_gt41 :=
    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23]) (q_max := 41)
      (by decide) (by decide) (by decide) (by decide) hT_sub ceil_1aii_nat
  set S1 := N.primeFactors.erase 3
  set S2 := S1.erase 5
  set S := S2.erase 23
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h23_S2 : 23 ∈ S2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 42 ≤ p ∧ p ∉ ([] : List ℕ) := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    have h3' := Finset.mem_erase.mp h2.2
    have hnotT : p ∉ ([3, 5, 23] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1]
    have hgt := h_gt41 p h3'.2 hnotT
    exact ⟨(Nat.mem_primeFactors.mp h3'.2).1, by omega, by simp⟩
  have h_split3523 :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ S, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, mul_assoc, Finset.mul_prod_erase S2 (minPrimePower true) h23_S2,
      Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have h_v3_12_close : 12 ≤ N.factorization 3 → 119713742078038346977614370919309 ≤ N := by
    intro hv3_ge12
    have h_split_v3 :
        (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
          ∏ p ∈ S, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
      calc (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p
          = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p)) := by ring
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
            rw [Finset.mul_prod_erase S2 (minPrimePower true) h23_S2,
              Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
    by_cases h71 : 71 ∣ N
    · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
      have h71_S : 71 ∈ S :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
      have hT71_sub : ([3, 5, 23, 71] : List ℕ).toFinset ⊆ N.primeFactors := by
        intro r hr
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact h3_mem
        · exact h5_mem
        · exact h23_mem
        · exact h71_mem
      have h_gt89 :=
        prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 71]) (q_max := 89)
          (by decide) (by decide) (by decide) (by decide) hT71_sub ceil_1aii_71_89_nat
      set S71 := S.erase 71
      have hcard : ([167, 239, 311] : List ℕ).toFinset.card ≤ S71.card := by
        have h3c : ([167, 239, 311] : List ℕ).toFinset.card = 3 := by decide
        rw [h3c, Finset.card_erase_of_mem h71_S, Finset.card_erase_of_mem h23_S2,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have hprime : ∀ p ∈ S71, p.Prime ∧ 90 ≤ p ∧ p ∉ ([] : List ℕ) := by
        intro p hp
        have h1 := Finset.mem_erase.mp hp
        have h2 := Finset.mem_erase.mp h1.2
        have h3' := Finset.mem_erase.mp h2.2
        have h4' := Finset.mem_erase.mp h3'.2
        have hnotT : p ∉ ([3, 5, 23, 71] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1, h4'.1]
        have hgt := h_gt89 p h4'.2 hnotT
        exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
          hcard hprime (by decide : ∀ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p ≤ 96721)
          small_1aii_v3_12_71
      calc 119713742078038346977614370919309
          ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 * minPrimePower true 71 *
              ∏ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p := prod_1aii_v3_12_71
        _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 * minPrimePower true 71 *
              ∏ p ∈ S71, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p := by
            rw [mul_assoc ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 23),
              Finset.mul_prod_erase S (minPrimePower true) h71_S]
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
    · have hcard : W_1aii_list.toFinset.card ≤ S.card := by
        rw [W_1aii_card, Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
          Finset.card_erase_of_mem h3_mem]
        omega
      have hprime : ∀ p ∈ S, p.Prime ∧ 42 ≤ p ∧ p ∉ ([71] : List ℕ) := by
        intro p hp
        have ⟨hpr, h42, _⟩ := hS_prime p hp
        have hp_dvd :=
          (Nat.mem_primeFactors.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
        have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
        exact ⟨hpr, h42, by simp [hp_ne71]⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
          hcard hprime (by decide : ∀ p ∈ W_1aii_list.toFinset, minPrimePower true p ≤ 96721)
          small_1aii_v3_12_no71
      calc 119713742078038346977614370919309
          ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
              ∏ p ∈ W_1aii_list.toFinset, minPrimePower true p := prod_1aii_v3_12_no71
        _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
  have h_v5_16_close : 16 ≤ N.factorization 5 → 119713742078038346977614370919309 ≤ N := by
    intro hv5_ge16
    have hcard : W_1aii_v3_12_list.toFinset.card ≤ S.card := by
      rw [W_1aii_v3_12_card, Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
        Finset.card_erase_of_mem h3_mem]
      omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
        hcard hS_prime W_1aii_v3_12_le small_1aii_v3_12
    have h3_e5 : 3 ∈ N.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
    have h23_e53 : 23 ∈ (N.primeFactors.erase 5).erase 3 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩
    have hS_eq : ((N.primeFactors.erase 5).erase 3).erase 23 = S := by
      ext p; simp [S, S2, S1]; tauto
    have h_split_v5 :
        (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
          ∏ p ∈ S, minPrimePower true p = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
      calc (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p
          = (5 ^ 16) * (minPrimePower true 3 * (minPrimePower true 23 *
              ∏ p ∈ ((N.primeFactors.erase 5).erase 3).erase 23, minPrimePower true p)) := by
            rw [hS_eq]; ring
        _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
            rw [Finset.mul_prod_erase ((N.primeFactors.erase 5).erase 3) (minPrimePower true) h23_e53,
              Finset.mul_prod_erase (N.primeFactors.erase 5) (minPrimePower true) h3_e5]
    calc 119713742078038346977614370919309
        ≤ (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
            ∏ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p := prod_1aii_v5_16_hi
      _ ≤ (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
            ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
      _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := h_split_v5
      _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h5_mem hv5_ge16
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · by_cases hv5_6 : N.factorization 5 = 6
    · by_cases hom8 : 8 ≤ N.primeFactors.card
      · have hcard : W_1aii_om8_list.toFinset.card ≤ S.card := by
          rw [W_1aii_om8_card, Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
            Finset.card_erase_of_mem h3_mem]
          omega
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
            hcard hS_prime W_1aii_om8_le small_1aii_om8
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                ∏ p ∈ W_1aii_om8_list.toFinset, minPrimePower true p := prod_1aii_om8_hi
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split3523
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · exact qpn_lower_bound_div_3_5_23_omega7 h_qpn h3 h5 h23 h_tau hv3_4 hv5_6 h_omega hom8 hS_prime
    · exact h_v5_16_close (val_5_ne_6_imp_ge_16 h_qpn h5_mem hv5_6)
  · exact h_v3_12_close hv3_ge12

/-! #### Subcase 1a-iii: `3 ∣ N`, `5 ∣ N`, `17 ∤ N`, `23 ∤ N` (`N ≥ 119713742078038346977614370919309`) -/

section WithFloorTable
set_option linter.unusedSectionVars false
variable [FloorTableValid]

lemma ceil_1aiii_13_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([13, 3, 5]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([13, 3, 5]).prod := by
  decide

lemma ceil_1aiii_31_41_83_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([83, 3, 5, 31, 41]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([83, 3, 5, 31, 41]).prod := by
  decide

lemma ceil_1aiii_43_41_47_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([47, 3, 5, 41, p43]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([47, 3, 5, 41, p43]).prod := by
  decide

lemma ceil_no67_59_41_71_89_167_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM *
        (([167, 3, 5, 41, 59, 71, 89]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([167, 3, 5, 41, 59, 71, 89]).prod := by
  decide

def W_3_71_list : List ℕ := [71, 89, 167]

lemma W_3_71_nodup : W_3_71_list.Nodup := by decide

lemma W_3_71_card : W_3_71_list.toFinset.card = 3 := by decide

lemma W_3_71_le : ∀ p ∈ W_3_71_list.toFinset, minPrimePower true p ≤ 27889 := by decide

def W_3_89_list : List ℕ := [89, 167, 239]

lemma W_3_89_nodup : W_3_89_list.Nodup := by decide

lemma W_3_89_card : W_3_89_list.toFinset.card = 3 := by decide

lemma W_3_89_le : ∀ p ∈ W_3_89_list.toFinset, minPrimePower true p ≤ 57121 := by decide

def W_3_167_list : List ℕ := [167, 239, 311]

lemma W_3_167_card : W_3_167_list.toFinset.card = 3 := by decide

lemma W_3_167_le : ∀ p ∈ W_3_167_list.toFinset, minPrimePower true p ≤ 96721 := by decide

def W_2_167_list : List ℕ := [167, 239]

lemma W_2_167_card : W_2_167_list.toFinset.card = 2 := by decide

lemma W_2_167_le : ∀ p ∈ W_2_167_list.toFinset, minPrimePower true p ≤ 57121 := by decide

def W_2_239_list : List ℕ := [239, 311]

lemma W_2_239_card : W_2_239_list.toFinset.card = 2 := by decide

lemma W_2_239_le : ∀ p ∈ W_2_239_list.toFinset, minPrimePower true p ≤ 96721 := by decide

def W_3_41_list : List ℕ := [41, 71, 89]

lemma W_3_41_card : W_3_41_list.toFinset.card = 3 := by decide

lemma W_3_41_le : ∀ p ∈ W_3_41_list.toFinset, minPrimePower true p ≤ 7921 := by decide

lemma small_3_41_ge : checkSmallBelow true 19 7921 W_3_41_list 90 = true := by decide

def W_4_no41_list : List ℕ := [71, 89, 167, 239]

lemma W_4_no41_nodup : W_4_no41_list.Nodup := by decide

lemma W_4_no41_card : W_4_no41_list.toFinset.card = 4 := by decide

lemma W_4_no41_le : ∀ p ∈ W_4_no41_list.toFinset, minPrimePower true p ≤ 57121 := by decide

def W_4_89_list : List ℕ := [89, 167, 239, 311]

lemma W_4_89_card : W_4_89_list.toFinset.card = 4 := by decide

lemma W_4_89_le : ∀ p ∈ W_4_89_list.toFinset, minPrimePower true p ≤ 96721 := by decide

def W_5_no41_list : List ℕ := [71, 89, 167, 239, 311]

lemma W_5_no41_card : W_5_no41_list.toFinset.card = 5 := by decide

lemma W_5_no41_le : ∀ p ∈ W_5_no41_list.toFinset, minPrimePower true p ≤ 96721 := by decide

def W_om8_list : List ℕ := [41, 71, 89, 167, 239, 311]

lemma W_om8_card : W_om8_list.toFinset.card = 6 := by decide

lemma W_om8_le : ∀ p ∈ W_om8_list.toFinset, minPrimePower true p ≤ 96721 := by decide

def W_43_list : List ℕ := [41, 71, 89, 167]

lemma W_43_card : W_43_list.toFinset.card = 4 := by decide

lemma W_43_le : ∀ p ∈ W_43_list.toFinset, minPrimePower true p ≤ 27889 := by decide

lemma small_43_ge : checkSmallBelow true 19 27889 W_43_list 168 = true := by decide

def W_exp2_list : List ℕ := [41, 71, 89, 167, 239]

lemma W_exp2_le : ∀ p ∈ W_exp2_list.toFinset, minPrimePower true p ≤ 57121 := by decide

def W_31_41_list : List ℕ := [239, 311, 353]

lemma W_31_41_nodup : W_31_41_list.Nodup := by decide

lemma W_31_41_card : W_31_41_list.toFinset.card = 3 := by decide

lemma W_31_41_winner_le :
    checkUpperWinnerLe true 500 514720 W_31_41_list = true := by decide

lemma small_31_41_upper :
    checkUpperLagrangianBelow true 89 500 514720 W_31_41_list [] 354 = true := by decide

lemma cutoff_31_41_upper : 514720 * (354 - 1) ^ 500 ≤ 354 ^ 2 * 354 ^ 500 := by decide

lemma bound_31_41_nat :
    119713742078038346977614370919309 * 160736 ^ 500 *
      (W_31_41_list.map (fun p => (p - 1) ^ 500)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
      minPrimePower true 41) * 158875 ^ 500 *
      (W_31_41_list.map (fun p => minPrimePower true p * p ^ 500)).prod := by decide

lemma small_31_no41_ge :
    checkSmallBelowExcl true 19 57121 W_4_no41_list [23, 31, 41] 240 = true := by decide

lemma prod_W_31_no41_v3_12 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide

lemma small_31_no41_om8_ge :
    checkSmallBelowExcl true 19 96721 W_5_no41_list [23, 31, 41] 312 = true := by decide

lemma prod_W_31_no41_om8 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := by decide

lemma small_31_no41_no71_ge :
    checkSmallBelowExcl true 19 96721 W_4_89_list [23, 31, 41, 71] 312 = true := by decide

lemma prod_W_31_no41_no71 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ W_4_89_list.toFinset, minPrimePower true p := by decide

lemma small_31_no41_71_no89_ge :
    checkSmallBelowExcl true 19 96721 W_3_167_list [23, 31, 41, 71, 89] 312 = true := by decide

lemma prod_W_31_no41_71_no89 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        minPrimePower true 71 * ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := by decide

lemma small_31_no41_71_89_no167_ge :
    checkSmallBelowExcl true 19 96721 W_2_239_list [23, 31, 41, 71, 89, 167] 312 = true := by decide

lemma prod_W_31_no41_71_89_no167 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        minPrimePower true 71 * minPrimePower true 89 *
        ∏ p ∈ W_2_239_list.toFinset, minPrimePower true p := by decide

lemma small_31_no41_71_89_167_ge43_4 :
    checkSmallBelowExcl true 19 (p43 ^ 4) [] [23, 31, 41, 71, 89, 167] 229 = true := by decide

lemma small_v5_16_ge :
    checkSmallBelowExcl true 19 57121 W_exp2_list [23, 31] 240 = true := by decide

lemma prod_W_v5_16 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * (5 ^ 16) *
        ∏ p ∈ W_exp2_list.toFinset, minPrimePower true p := by decide

lemma small_43_41_ge3 :
    checkSmallBelowExcl true 19 27889 W_3_71_list [23, 31, 41, p43] 168 = true := by decide

lemma W_43_41_v3_12_winner_le :
    checkUpperWinnerLe true 300 234953 W_3_89_list = true := by decide

lemma small_43_41_v3_12_upper :
    checkUpperLagrangianBelow true 53 300 234953 W_3_89_list [] 288 = true := by decide

lemma cutoff_43_41_v3_12_upper : 234953 * (288 - 1) ^ 300 ≤ 288 ^ 2 * 288 ^ 300 := by decide

lemma bound_43_41_v3_12_nat :
    119713742078038346977614370919309 * 1125152 ^ 300 *
      (W_3_89_list.map (fun p => (p - 1) ^ 300)).prod ≤
    ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 *
      minPrimePower true p43) * 1101875 ^ 300 *
      (W_3_89_list.map (fun p => minPrimePower true p * p ^ 300)).prod := by decide

lemma small_43_no41_ge :
    checkSmallBelowExcl true 19 57121 W_4_no41_list [23, 31, 41, p43] 240 = true := by decide

lemma prod_W_43_41_om8 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide

lemma small_43_41_no71_no89_ge :
    checkSmallBelowExcl true 19 96721 W_3_167_list [23, 31, 41, p43, 71, 89] 312 = true := by
  decide

lemma prod_W_43_41_no71_no89 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := by decide

lemma small_43_41_no71_no89_2_ge :
    checkSmallBelowExcl true 19 57121 W_2_167_list [23, 31, 41, p43, 71, 89] 240 = true := by decide

lemma small_43_41_89_ge167 :
    checkSmallBelowExcl true 110 27889 [] [] 167 = true := by decide

lemma exp_ge_four_160_321 :
    checkExpGeFourBelow 160 [167, 239, 311] 321 = true := by decide

lemma exp_ge_four_110_220 :
    checkExpGeFourBelow 110 [167] 220 = true := by decide

lemma prod_W_43_no41_v3_12 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide

lemma small_43_no41_om8_ge :
    checkSmallBelowExcl true 19 96721 W_5_no41_list [23, 31, 41, p43] 312 = true := by decide

lemma prod_W_43_no41_om8 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
        ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := by decide

lemma W_43_no41_67_winner_le :
    checkUpperWinnerLe true 225 122628 W_3_71_list = true := by decide

lemma small_43_no41_67_upper :
    checkUpperLagrangianBelow true 19 225 122628 W_3_71_list [23, 31, 41, p43, 67] 199 = true := by
  decide

lemma cutoff_43_no41_67_upper : 122628 * (199 - 1) ^ 225 ≤ 199 ^ 2 * 199 ^ 225 := by decide

lemma bound_43_no41_67_nat :
    119713742078038346977614370919309 * 9282504 ^ 225 *
      (W_3_71_list.map (fun p => (p - 1) ^ 225)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
      minPrimePower true 67) * 9003125 ^ 225 *
      (W_3_71_list.map (fun p => minPrimePower true p * p ^ 225)).prod := by decide

lemma exp_ge_four_power_below_67 :
    checkExpGeFourPowerBelow 19 (67 ^ 4) [23, 31, 41, p43] 67 = true := by decide

lemma exp_ge_four_power_below_79_no41 :
    checkExpGeFourPowerBelow 19 (79 ^ 4) [23, 31, 41, p43, 67] 79 = true := by decide

lemma prod_W_43_no41_exp4_no67 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 * (79 ^ 4) *
        ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := by decide

lemma small_om8_ge :
    checkSmallBelowExcl true 19 96721 W_om8_list [23, 31, p43] 312 = true := by decide

lemma prod_W_om8_v3_12 :
    119713742078038346977614370919309 ≤
      (3 ^ 12) * minPrimePower true 5 *
        ∏ p ∈ W_om8_list.toFinset, minPrimePower true p := by decide

def W_om8_v3_4_list : List ℕ := [41, 67, 71, 89, 167, 239]

lemma W_om8_v3_4_nodup : W_om8_v3_4_list.Nodup := by decide

lemma W_om8_v3_4_card : W_om8_v3_4_list.toFinset.card = 6 := by decide

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
