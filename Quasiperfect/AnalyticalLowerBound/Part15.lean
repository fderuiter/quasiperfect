import Quasiperfect.AnalyticalLowerBound.Part14

/-!
# Analytical Lower Bound — Part 15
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

set_option maxHeartbeats 800000 in
lemma subcase_1aiii_67_41_tau {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : 67 ∣ N) (h41 : 41 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (h_tau : 19845 ≤ N.divisors.card) (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23)
    (h_no_71_89 : 71 ∣ N → ¬(89 ∣ N)) (h_no_71_167 : 71 ∣ N → ¬(167 ∣ N))
    (hall : ∀ p ∈ N.primeFactors, N.factorization p = minPrimeExp true p) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h67_mem : 67 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h67, hN_ne⟩
  have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
  have h67_S : 67 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h67_mem⟩⟩
  set S67 := S.erase 67
  have h41_S67 : 41 ∈ S67 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
  set S_rem := S67.erase 41
  have hSrem_card3 : S_rem.card = 3 := by
    rw [Finset.card_erase_of_mem h41_S67, Finset.card_erase_of_mem h67_S,
      Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
  have hprime_rem : ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have hb := Finset.mem_erase.mp ha.2
    have ⟨hpr, h19, hne23⟩ := hS_prime19 p hb.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb.2).2).2).2.1
    have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hp_ne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hp_ne31, ha.1, hp_ne43, hb.1]⟩
  have h_split_rem :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true 67 * ∏ p ∈ S_rem, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p := by
    calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67 * ∏ p ∈ S_rem, minPrimePower true p
        = minPrimePower true 3 * (minPrimePower true 5 *
            (minPrimePower true 67 * (minPrimePower true 41 *
              ∏ p ∈ S_rem, minPrimePower true p))) := by ring
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [Finset.mul_prod_erase S67 (minPrimePower true) h41_S67,
            Finset.mul_prod_erase S (minPrimePower true) h67_S,
            Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
            Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have h_tau_split :
      N.divisors.card =
        525 * ∏ p ∈ S_rem, (N.factorization p + 1) := by
    rw [card_divisors_eq_prod_primeFactors hN_ne,
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
      ← Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
      ← Finset.mul_prod_erase S (fun p => N.factorization p + 1) h67_S,
      ← Finset.mul_prod_erase S67 (fun p => N.factorization p + 1) h41_S67,
      hv3_4, hv5_6, hall 67 h67_mem, hall 41 h41_mem]
    have h67e : minPrimeExp true 67 = 4 := by decide
    have h41e : minPrimeExp true 41 = 2 := by decide
    rw [h67e, h41e]
    ring
  have h_prod_gt : 3 ^ 3 < ∏ p ∈ S_rem, (N.factorization p + 1) := by omega
  obtain ⟨q, hq_rem, hq_ge4⟩ :=
    exists_exp_ge_four_of_prod_gt_pow_three h_qpn hSrem_card3 h_prod_gt
  have hq_mem : q ∈ N.primeFactors :=
    (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp hq_rem).2).2).2).2
  have hq_exp4 : 4 ≤ minPrimeExp true q := by rw [← hall q hq_mem]; exact hq_ge4
  have hq_ne71 : q ≠ 71 := by
    intro h; subst h
    have : minPrimeExp true 71 = 2 := by decide
    omega
  have hq_ne89 : q ≠ 89 := by
    intro h; subst h
    have : minPrimeExp true 89 = 2 := by decide
    omega
  have ⟨hq_pr, hq_19, hq_not⟩ := hprime_rem q hq_rem
  have hq_not' : q ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
    exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.1, hq_not.2.2.2.1, hq_not.2.2.2.2, hq_ne71, hq_ne89⟩
  have hq_pow_ge : 79 ^ 4 ≤ minPrimePower true q := by
    by_cases hlt : q < 79
    · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67, 71, 89] 79
        exp_ge_four_power_67_41_79 q hlt (primeCand_of_prime hq_pr (by omega))
        hq_19 hq_not' hq_exp4
    · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
        (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
  by_cases h71 : 71 ∣ N
  · have h89 : ¬(89 ∣ N) := h_no_71_89 h71
    have h167 : ¬(167 ∣ N) := h_no_71_167 h71
    have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
    have h71_rem : 71 ∈ S_rem :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
    set S2 := S_rem.erase 71
    have hq_S2 : q ∈ S2 := Finset.mem_erase.mpr ⟨hq_ne71, hq_rem⟩
    set S1' := S2.erase q
    have hS1'_card : S1'.card = 1 := by
      rw [Finset.card_erase_of_mem hq_S2, Finset.card_erase_of_mem h71_rem, hSrem_card3]
    obtain ⟨u, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
    have hu_S1' : u ∈ S1' := by simp [hS1'_eq]
    have hu_S2 : u ∈ S2 := (Finset.mem_erase.mp hu_S1').2
    have hu_rem : u ∈ S_rem := (Finset.mem_erase.mp hu_S2).2
    have ⟨hu_pr, hu_19, hu_not⟩ := hprime_rem u hu_rem
    have hu_dvd :=
      (Nat.mem_primeFactors.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hu_rem).2).2).2).2).2.1
    have hu_ne71 : u ≠ 71 := (Finset.mem_erase.mp hu_S2).1
    have hu_ne89 : u ≠ 89 := fun heq => h89 (heq ▸ hu_dvd)
    have hu_ne167 : u ≠ 167 := fun heq => h167 (heq ▸ hu_dvd)
    have hu_not' : u ∉ ([23, 31, 41, p43, 67, 71, 89, 167] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu_not ⊢
      exact ⟨hu_not.1, hu_not.2.1, hu_not.2.2.1, hu_not.2.2.2.1, hu_not.2.2.2.2,
        hu_ne71, hu_ne89, hu_ne167⟩
    have hu_pow_ge : 239 ^ 2 ≤ minPrimePower true u := by
      by_cases hlt : u < 239
      · exact checkSmallBelowExcl_sound true 19 57121 [] [23, 31, 41, p43, 67, 71, 89, 167] 239
          small_67_41_71_ge239 u hlt (primeCand_of_prime hu_pr (by omega)) hu_19 (by simp) hu_not'
      · exact le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_minPrimePower true hu_pr.one_le)
    have h_split :
        minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
          minPrimePower true 67 * minPrimePower true 71 *
          (minPrimePower true q * minPrimePower true u) =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
      have hS2_prod : minPrimePower true q * minPrimePower true u =
          ∏ p ∈ S2, minPrimePower true p := by
        rw [← Finset.mul_prod_erase S2 (minPrimePower true) hq_S2,
          show S2.erase q = S1' from rfl, hS1'_eq, Finset.prod_singleton]
      rw [hS2_prod,
        mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
          minPrimePower true 67),
        Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem, h_split_rem]
    calc 119713742078038346977614370919309
        ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67 * minPrimePower true 71 * (79 ^ 4 * 239 ^ 2) := by decide
      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67 * minPrimePower true 71 *
            (minPrimePower true q * minPrimePower true u) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow_ge hu_pow_ge)
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · by_cases h89 : 89 ∣ N
    · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
      have h89_rem : 89 ∈ S_rem :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩
      set S2 := S_rem.erase 89
      have hq_S2 : q ∈ S2 := Finset.mem_erase.mpr ⟨hq_ne89, hq_rem⟩
      set S1' := S2.erase q
      have hS1'_card : S1'.card = 1 := by
        rw [Finset.card_erase_of_mem hq_S2, Finset.card_erase_of_mem h89_rem, hSrem_card3]
      obtain ⟨u, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
      have hu_S1' : u ∈ S1' := by simp [hS1'_eq]
      have hu_S2 : u ∈ S2 := (Finset.mem_erase.mp hu_S1').2
      have hu_rem : u ∈ S_rem := (Finset.mem_erase.mp hu_S2).2
      have ⟨hu_pr, hu_19, hu_not⟩ := hprime_rem u hu_rem
      have hu_dvd :=
        (Nat.mem_primeFactors.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp hu_rem).2).2).2).2).2.1
      have hu_ne71 : u ≠ 71 := fun heq => h71 (heq ▸ hu_dvd)
      have hu_ne89 : u ≠ 89 := (Finset.mem_erase.mp hu_S2).1
      have hu_not' : u ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu_not ⊢
        exact ⟨hu_not.1, hu_not.2.1, hu_not.2.2.1, hu_not.2.2.2.1, hu_not.2.2.2.2,
          hu_ne71, hu_ne89⟩
      have hu_pow_ge : 167 ^ 2 ≤ minPrimePower true u := by
        by_cases hlt : u < 167
        · exact checkSmallBelowExcl_sound true 19 27889 [] [23, 31, 41, p43, 67, 71, 89] 167
            small_67_41_89_ge167 u hlt (primeCand_of_prime hu_pr (by omega)) hu_19 (by simp) hu_not'
        · exact le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_minPrimePower true hu_pr.one_le)
      have h_split :
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67 * minPrimePower true 89 *
            (minPrimePower true q * minPrimePower true u) =
          ∏ p ∈ N.primeFactors, minPrimePower true p := by
        have hS2_prod : minPrimePower true q * minPrimePower true u =
            ∏ p ∈ S2, minPrimePower true p := by
          rw [← Finset.mul_prod_erase S2 (minPrimePower true) hq_S2,
            show S2.erase q = S1' from rfl, hS1'_eq, Finset.prod_singleton]
        rw [hS2_prod,
          mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67),
          Finset.mul_prod_erase S_rem (minPrimePower true) h89_rem, h_split_rem]
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true 67 * minPrimePower true 89 * (79 ^ 4 * 167 ^ 2) := by decide
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true 67 * minPrimePower true 89 *
              (minPrimePower true q * minPrimePower true u) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow_ge hu_pow_ge)
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · set Sq := S_rem.erase q
      have hcard : W_2_167_list.toFinset.card ≤ Sq.card := by
        rw [W_2_167_card, Finset.card_erase_of_mem hq_rem, hSrem_card3]
      have hprime :
          ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
        intro p hp
        have ha := Finset.mem_erase.mp hp
        have ⟨hpr, h19, hnot⟩ := hprime_rem p ha.2
        have hp_dvd :=
          (Nat.mem_primeFactors.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2).2.1
        have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
        have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
        exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2,
          hp_ne71, hp_ne89⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
          hcard hprime W_2_167_le small_67_41_no71_no89_2_ge
      have h_split :
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67 * minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p =
          ∏ p ∈ N.primeFactors, minPrimePower true p := by
        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
          minPrimePower true 67),
          Finset.mul_prod_erase S_rem (minPrimePower true) hq_rem, h_split_rem]
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true 67 * (79 ^ 4) *
              ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p := by decide
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true 67 * minPrimePower true q *
              ∏ p ∈ Sq, minPrimePower true p :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
