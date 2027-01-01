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
    (h_tau : 25515 ≤ N.divisors.card) (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23)
    (hall : ∀ p ∈ N.primeFactors, N.factorization p = minPrimeExp true p) :
    2875229984422060080513468613367977 ≤ N := by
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
      N.divisors.card = 525 * ∏ p ∈ S_rem, (N.factorization p + 1) := by
    rw [card_divisors_eq_prod_primeFactors hN_ne,
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
      ← Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
      ← Finset.mul_prod_erase S (fun p => N.factorization p + 1) h67_S,
      ← Finset.mul_prod_erase S67 (fun p => N.factorization p + 1) h41_S67,
      hv3_4, hv5_6, hall 67 h67_mem, hall 41 h41_mem]
    have h67e : minPrimeExp true 67 = 4 := by decide
    have h41e : minPrimeExp true 41 = 2 := by decide
    rw [h67e, h41e]; ring
  have h_prod_gt : 5 * 3 ^ (3 - 1) < ∏ p ∈ S_rem, (N.factorization p + 1) := by omega
  rcases exists_two_exp_ge_four_or_one_ge_six_of_prod_gt h_qpn (by decide) hSrem_card3 h_prod_gt
    with ⟨q, hq_rem, hq_ge6⟩ | ⟨q1, hq1_rem, q2, hq2_rem, hne12, hq1_ge4, hq2_ge4⟩
  · have hq_mem : q ∈ N.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp hq_rem).2).2).2).2
    have hq_exp6 : 6 ≤ minPrimeExp true q := by rw [← hall q hq_mem]; exact hq_ge6
    have ⟨hq_pr, hq_19, hq_not⟩ := hprime_rem q hq_rem
    have hq_not3 : q ∉ ([23, 31, p43] : List ℕ) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
      exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.2.1⟩
    have hq_pow : 47 ^ 6 ≤ minPrimePower true q := by
      by_cases hlt : q < 47
      · exact exp_ge_six_power_below_47 q (List.mem_range.mpr hlt)
          (primeCand_of_prime hq_pr (by omega)) hq_19 hq_not3 hq_exp6
      · exact le_trans (Nat.pow_le_pow_left (by omega) 6)
          (Nat.pow_le_pow_right hq_pr.one_le hq_exp6)
    set Sq := S_rem.erase q
    have hSq_card : Sq.card = 2 := by rw [Finset.card_erase_of_mem hq_rem, hSrem_card3]
    obtain ⟨u, v, huv, hSq_eq⟩ := exists_pair_of_card_two hSq_card
    have h_pow71 : ∀ x ∈ S_rem, 71 ^ 2 ≤ minPrimePower true x := by
      intro x hx
      have ⟨hx_pr, hx_19, hx_not⟩ := hprime_rem x hx
      by_cases hlt : x < 71
      · exact checkSmallBelowExcl_sound true 19 (71 ^ 2) [] [23, 31, 41, p43, 67] 71
          (by decide) x hlt (primeCand_of_prime hx_pr (by omega)) hx_19 (by simp) hx_not
      · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
          (sq_le_minPrimePower true hx_pr.one_le)
    have hu_pow := h_pow71 u (Finset.mem_erase.mp (by simp [hSq_eq] : u ∈ Sq)).2
    have hv_pow := h_pow71 v (Finset.mem_erase.mp (by simp [hSq_eq] : v ∈ Sq)).2
    calc 2875229984422060080513468613367977
        ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67 * (47 ^ 6 * (71 ^ 2 * 71 ^ 2)) := by decide
      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67 *
            (minPrimePower true q * (minPrimePower true u * minPrimePower true v)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow (Nat.mul_le_mul hu_pow hv_pow))
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [← Finset.prod_pair (ne_of_lt huv), ← hSq_eq,
            Finset.mul_prod_erase S_rem (minPrimePower true) hq_rem, h_split_rem]
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have h_pow79 : ∀ x ∈ S_rem, 4 ≤ N.factorization x → 79 ^ 4 ≤ minPrimePower true x := by
      intro x hx hx4
      have hx_mem : x ∈ N.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2).2
      have hx_exp4 : 4 ≤ minPrimeExp true x := by rw [← hall x hx_mem]; exact hx4
      have ⟨hx_pr, hx_19, hx_not⟩ := hprime_rem x hx
      by_cases hlt : x < 79
      · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
          exp_ge_four_power_below_79_no41 x hlt (primeCand_of_prime hx_pr (by omega))
          hx_19 hx_not hx_exp4
      · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
          (Nat.pow_le_pow_right hx_pr.one_le hx_exp4)
    have hq1_pow := h_pow79 q1 hq1_rem hq1_ge4
    have hq2_pow := h_pow79 q2 hq2_rem hq2_ge4
    set Sq1 := S_rem.erase q1
    have hq2_Sq1 : q2 ∈ Sq1 := Finset.mem_erase.mpr ⟨hne12.symm, hq2_rem⟩
    set S1' := Sq1.erase q2
    have hS1'_card : S1'.card = 1 := by
      rw [Finset.card_erase_of_mem hq2_Sq1, Finset.card_erase_of_mem hq1_rem, hSrem_card3]
    obtain ⟨u, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
    have hu_rem : u ∈ S_rem :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (by simp [hS1'_eq] : u ∈ S1')).2).2
    have hu_pow : 19 ^ 2 ≤ minPrimePower true u :=
      le_trans (Nat.pow_le_pow_left (hprime_rem u hu_rem).2.1 2)
        (sq_le_minPrimePower true (hprime_rem u hu_rem).1.one_le)
    calc 2875229984422060080513468613367977
        ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67 * (79 ^ 4 * (79 ^ 4 * 19 ^ 2)) := by decide
      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true 67 *
            (minPrimePower true q1 * (minPrimePower true q2 * minPrimePower true u)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hq1_pow (Nat.mul_le_mul hq2_pow hu_pow))
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [← Finset.prod_singleton (minPrimePower true) u, ← hS1'_eq,
            Finset.mul_prod_erase Sq1 (minPrimePower true) hq2_Sq1,
            Finset.mul_prod_erase S_rem (minPrimePower true) hq1_rem, h_split_rem]
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

set_option maxHeartbeats 800000 in
lemma subcase_1aiii_67_41_v3_12 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : 67 ∣ N) (h41 : 41 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv3_ge12 : 12 ≤ N.factorization 3) (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    2875229984422060080513468613367977 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h67_S : 67 ∈ S := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
    Nat.mem_primeFactors.mpr ⟨by decide, h67, hN_ne⟩⟩⟩
  set S67 := S.erase 67
  have h41_S67 : 41 ∈ S67 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
    Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩⟩⟩⟩
  set S_rem := S67.erase 41
  have hSrem_card3 : S_rem.card = 3 := by
    rw [Finset.card_erase_of_mem h41_S67, Finset.card_erase_of_mem h67_S,
      Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
  have hprime_rem : ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp; have hb := Finset.mem_erase.mp ha.2
    have ⟨hpr, h19, hne23⟩ := hS_prime19 p hb.2
    have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb.2).2).2).2.1
    have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hp_ne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hp_ne31, ha.1, hp_ne43, hb.1]⟩
  have h_split_v3 :
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
        ∏ p ∈ S_rem, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
    calc _ = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true 67 *
              (minPrimePower true 41 * ∏ p ∈ S_rem, minPrimePower true p))) := by ring
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
          rw [Finset.mul_prod_erase S67 (minPrimePower true) h41_S67,
            Finset.mul_prod_erase S (minPrimePower true) h67_S,
            Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
  by_cases h71 : 71 ∣ N
  · have h_euler_hi :=
      euler_prod_le_v3_ge_12 h_qpn h3 h3_mem h5_mem hv3_ge12 h_omega7 hS_prime19
    have h_euler_N :
        ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
          ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((67 : ℚ) / 66) *
            ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) := by
      have ha := Finset.mul_prod_erase S67 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S67
      have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h67_S
      have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
      have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
      rw [← ha] at hb; rw [← hb] at hc; rw [← hc] at hd
      dsimp only at hd; simp only [Nat.cast_ofNat] at hd; rw [← hd]; ring
    have h71_rem : 71 ∈ S_rem :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩⟩⟩⟩⟩
    set S2 := S_rem.erase 71
    have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h71_rem, hSrem_card3]
    have h89 : ¬(89 ∣ N) := by
      intro h89
      have h89_S2 : 89 ∈ S2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩⟩⟩⟩⟩⟩
      have h_ge1 : (1 : ℚ) ≤ ∏ p ∈ S2.erase 89, ((p : ℚ) / ((p : ℚ) - 1)) :=
        Finset.one_le_prod (fun p hp => by
          have : (2 : ℚ) ≤ (p : ℚ) := by
            exact_mod_cast (hprime_rem p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1.two_le
          rw [one_le_div (by linarith)]; linarith)
      have h_rem_eq :
          ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((71 : ℚ) / 70) * ((89 : ℚ) / 88) *
              ∏ p ∈ S2.erase 89, ((p : ℚ) / ((p : ℚ) - 1)) := by
        rw [← Finset.mul_prod_erase S_rem (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_rem]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) = _
        rw [← Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S2]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) *
          (((89 : ℚ) / ((89 : ℚ) - 1)) * ∏ p ∈ S2.erase 89, ((p : ℚ) / ((p : ℚ) - 1))) = _
        ring
      rw [h_euler_N, h_rem_eq] at h_euler_hi; linarith
    obtain ⟨p, q, hpq, hS2_eq⟩ := exists_pair_of_card_two hS2_card
    have hp_S2 : p ∈ S2 := by simp [hS2_eq]
    have hq_S2 : q ∈ S2 := by simp [hS2_eq]
    have hprime_S2 :
        ∀ u ∈ S2, u.Prime ∧ 19 ≤ u ∧ u ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
      intro u hu
      have ha := Finset.mem_erase.mp hu
      have ⟨hpr, h19, hnot⟩ := hprime_rem u ha.2
      have hu_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2).2.1
      have hu_ne89 : u ≠ 89 := fun heq => h89 (heq ▸ hu_dvd)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2, ha.1, hu_ne89⟩
    have h_any_ge167 : ∀ u ∈ S2, 167 ^ 2 ≤ minPrimePower true u := by
      intro u hu
      have ⟨hpr, h19, hnot⟩ := hprime_S2 u hu
      by_cases hlt : u < 167
      · exact checkSmallBelowExcl_sound true 19 27889 [] [23, 31, 41, p43, 67, 71, 89] 167
          small_67_41_89_ge167 u hlt (primeCand_of_prime hpr (by omega)) h19 (by simp) hnot
      · exact le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_minPrimePower true hpr.one_le)
    have h_exp4_ge79 : ∀ u ∈ S_rem, 4 ≤ minPrimeExp true u → 79 ^ 4 ≤ minPrimePower true u := by
      intro u hu hexp4
      have ⟨hpr, h19, hnot⟩ := hprime_rem u hu
      by_cases hlt : u < 79
      · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
          exp_ge_four_power_below_79_no41 u hlt (primeCand_of_prime hpr (by omega)) h19 hnot hexp4
      · exact le_trans (Nat.pow_le_pow_left (by omega) 4) (Nat.pow_le_pow_right hpr.one_le hexp4)
    have hexp4 : 4 ≤ minPrimeExp true p ∨ 4 ≤ minPrimeExp true q := by
      by_contra hnot; push Not at hnot
      have ⟨hp_pr, hp_19, hp_not⟩ := hprime_S2 p hp_S2
      have ⟨hq_pr, hq_19, hq_not⟩ := hprime_S2 q hq_S2
      have hp_ge167 : 167 ≤ p := by
        by_contra hlt
        have h4 := checkExpGeFourBelow_sound 19 [23, 31, 41, p43, 67, 71, 89, 167] 239
          exp_ge_four_67_41_no71_89 p (by omega) (primeCand_of_prime hp_pr (by omega)) hp_19
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hp_not ⊢; omega)
        omega
      have hq_ge239 : 239 ≤ q := by
        by_contra hlt
        have hq_ne167 : q ≠ 167 := by omega
        have h4 := checkExpGeFourBelow_sound 19 [23, 31, 41, p43, 67, 71, 89, 167] 239
          exp_ge_four_67_41_no71_89 q (by omega) (primeCand_of_prime hq_pr (by omega)) hq_19
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
              exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.1, hq_not.2.2.2.1, hq_not.2.2.2.2.1,
                hq_not.2.2.2.2.2.1, hq_not.2.2.2.2.2.2, hq_ne167⟩)
        omega
      have h_gt2 := qpn_two_lt_euler_prod h_qpn
      rw [h_euler_N] at h_gt2
      have h_rem_eq :
          ∏ u ∈ S_rem, ((u : ℚ) / ((u : ℚ) - 1)) =
            ((71 : ℚ) / 70) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) := by
        rw [← Finset.mul_prod_erase S_rem (fun u => (u : ℚ) / ((u : ℚ) - 1)) h71_rem]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ u ∈ S2, ((u : ℚ) / ((u : ℚ) - 1)) = _
        rw [hS2_eq, Finset.prod_pair (ne_of_lt hpq)]; norm_num
      rw [h_rem_eq] at h_gt2
      have h1 := euler_factor_le_of_le (by decide : 2 ≤ 167) hp_ge167
      have h2 := euler_factor_le_of_le (by decide : 2 ≤ 239) hq_ge239
      have hq_nn : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
        exact div_nonneg (by linarith) (by linarith)
      have hprod : ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
          ((167 : ℚ) / 166) * ((239 : ℚ) / 238) := by
        have := mul_le_mul h1 h2 hq_nn (by norm_num); norm_num at this ⊢; exact this
      linarith
    have h_pq_ge : 79 ^ 4 * 167 ^ 2 ≤ minPrimePower true p * minPrimePower true q := by
      rcases hexp4 with hp4 | hq4
      · exact Nat.mul_le_mul (h_exp4_ge79 p (Finset.mem_erase.mp hp_S2).2 hp4) (h_any_ge167 q hq_S2)
      · rw [mul_comm (79 ^ 4)]
        exact Nat.mul_le_mul (h_any_ge167 p hp_S2) (h_exp4_ge79 q (Finset.mem_erase.mp hq_S2).2 hq4)
    calc 2875229984422060080513468613367977
        ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
            minPrimePower true 71 * (79 ^ 4 * 167 ^ 2) := by decide
      _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
            minPrimePower true 71 * (minPrimePower true p * minPrimePower true q) :=
          Nat.mul_le_mul_left _ h_pq_ge
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
          rw [← Finset.prod_pair (ne_of_lt hpq), ← hS2_eq,
            mul_assoc (3 ^ 12 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true 67),
            Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem, h_split_v3]
      _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
  · have hcard : W_3_89_list.toFinset.card ≤ S_rem.card := by rw [W_3_89_card, hSrem_card3]
    have hprime : ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67, 71] : List ℕ) := by
      intro p hp
      have ⟨hpr, h19, hnot⟩ := hprime_rem p hp
      have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2).2.1
      have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2, hp_ne71⟩
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
        hcard hprime W_3_89_le (by decide)
    calc 2875229984422060080513468613367977
        ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
            ∏ p ∈ W_3_89_list.toFinset, minPrimePower true p := by decide
      _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 67 *
            ∏ p ∈ S_rem, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
      _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

set_option maxHeartbeats 800000 in
lemma subcase_1aiii_om8_v3_4 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (hom8 : 8 ≤ N.primeFactors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k))
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    2875229984422060080513468613367977 ≤ N := by
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h_split35 :
      minPrimePower true 3 * minPrimePower true 5 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have hprime : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43] : List ℕ) := by
    intro p hp
    have ⟨hpr, h19, hne23⟩ := hS_prime19 p hp
    have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
    have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hp_ne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hp_ne31, hp_ne43]⟩
  by_cases hom9 : 9 ≤ N.primeFactors.card
  · have hcard : ([41, 71, 89, 167, 239, 311, 353] : List ℕ).toFinset.card ≤ S.card := by
      rw [show ([41, 71, 89, 167, 239, 311, 353] : List ℕ).toFinset.card = 7 by decide,
        Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]; omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 353 ^ 2) (P₀ := 354)
        (by decide) (by decide) (by decide) hcard hprime (by decide) (by decide)
    calc 2875229984422060080513468613367977
        ≤ minPrimePower true 3 * minPrimePower true 5 *
            ∏ p ∈ ([41, 71, 89, 167, 239, 311, 353] : List ℕ).toFinset,
              minPrimePower true p := by decide
      _ ≤ minPrimePower true 3 * minPrimePower true 5 *
            ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split35
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hS_card6 : S.card = 6 := by
      rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]; omega
    rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨r, hr_mem, hr_bump⟩ | hall
    · have hcard : W_om8_list.toFinset.card ≤ S.card := by rw [W_om8_card, hS_card6]
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide)
          (by decide) hcard hprime W_om8_le small_om8_ge
      have hr_ne3 : r ≠ 3 := by
        intro h; subst h; rw [hv3_4] at hr_bump
        have : minPrimeExp true 3 = 4 := by decide
        omega
      have hr_ne5 : r ≠ 5 := by
        intro h; subst h; rw [hv5_6] at hr_bump
        have : minPrimeExp true 5 = 6 := by decide
        omega
      have hr_ge19 : 19 ≤ r :=
        (hS_prime19 r (Finset.mem_erase.mpr ⟨hr_ne5, Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩)).2.1
      calc 2875229984422060080513468613367977
          ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 *
              ∏ p ∈ W_om8_list.toFinset, minPrimePower true p) := by decide
        _ ≤ r ^ 2 * (minPrimePower true 3 * minPrimePower true 5 *
              ∏ p ∈ S, minPrimePower true p) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hr_ge19 2) (Nat.mul_le_mul_left _ h_sub)
        _ = r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by rw [h_split35]
        _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
    · have h_sum_S : 14 ≤ ∑ p ∈ S, N.factorization p := by
        have hsum : N.factorization.sum (fun _ k => k) =
            N.factorization 3 + (N.factorization 5 + ∑ p ∈ S, N.factorization p) := by
          rw [Finsupp.sum, show N.factorization.support = N.primeFactors from rfl,
            ← Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem,
            ← Finset.add_sum_erase S1 (fun p => N.factorization p) h5_S1]
        omega
      have h_ex4 : ∃ q ∈ S, 4 ≤ minPrimeExp true q := by
        by_contra hlt4; push Not at hlt4
        have hle12 : ∑ p ∈ S, N.factorization p ≤ 12 := by
          calc ∑ p ∈ S, N.factorization p
              ≤ ∑ _p ∈ S, 2 := Finset.sum_le_sum (fun p hp => by
                have hp_mem : p ∈ N.primeFactors :=
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
                obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
                rw [hall p hp_mem] at hk ⊢; have := hlt4 p hp; omega)
            _ = S.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
            _ = 12 := by rw [hS_card6]
        omega
      obtain ⟨q, hq_S, hq_exp4⟩ := h_ex4
      by_cases hq67 : q = 67
      · subst hq67
        set S67 := S.erase 67
        have hcard : W_exp2_list.toFinset.card ≤ S67.card := by
          rw [show W_exp2_list.toFinset.card = 5 by decide,
            Finset.card_erase_of_mem hq_S, hS_card6]
        have hprime67 : ∀ p ∈ S67, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43, 67] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have ⟨hpr, h19, hnot⟩ := hprime p ha.2
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2, ha.1⟩
        have h_euler_rem :
            ∏ p ∈ S67, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (221012 : ℚ) / 209375 := by
          have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
          have ha := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) hq_S
          have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
          have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
          rw [← ha] at hb; rw [← hb] at hc
          dsimp only at hc; simp only [Nat.cast_ofNat] at hc; rw [← hc] at h_lt; linarith
        have h_prod_le :
            (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67) *
              ∏ p ∈ S67, minPrimePower true p ≤ N := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
            Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split35]
          exact prod_minPrimePower_le h_qpn true (fun _ => h3)
        exact upper_euler_bound_of_fixed (P₀ := 240) h_prod_le (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide : W_exp2_list.Nodup) hcard hprime67
          h_euler_rem W_om8_q67_winner_le small_om8_q67_upper cutoff_om8_q67_upper
          bound_om8_q67_nat
      · have ⟨hq_pr, hq_19, hq_not⟩ := hprime q hq_S
        have hq_not4 : q ∉ ([23, 31, p43, 67] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
          exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2, hq67⟩
        have hq_pow : 79 ^ 4 ≤ minPrimePower true q := by
          by_cases hlt : q < 79
          · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, p43, 67] 79
              exp_ge_four_power_below_79 q hlt (primeCand_of_prime hq_pr (by omega))
              hq_19 hq_not4 hq_exp4
          · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
              (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
        set Sq := S.erase q
        have hcard : W_exp2_list.toFinset.card ≤ Sq.card := by
          rw [show W_exp2_list.toFinset.card = 5 by decide,
            Finset.card_erase_of_mem hq_S, hS_card6]
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 239 ^ 2) (P₀ := 240)
            (by decide) (by decide) (by decide) hcard
            (fun p hp => hprime p (Finset.mem_erase.mp hp).2) (by decide) (by decide)
        calc 2875229984422060080513468613367977
            ≤ minPrimePower true 3 * minPrimePower true 5 * (79 ^ 4) *
                ∏ p ∈ W_exp2_list.toFinset, minPrimePower true p := by decide
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
                ∏ p ∈ Sq, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow) h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
              rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
                Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split35]
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
