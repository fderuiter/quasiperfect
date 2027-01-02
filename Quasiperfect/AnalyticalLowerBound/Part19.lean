import Quasiperfect.AnalyticalLowerBound.Part18

/-!
# Analytical Lower Bound — Part 19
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

/-- Subcase 1a-iii, Branch 9 (`31 ∤ N, 43 ∤ N, ω = 7, 67 ∤ N`): splits on `val_3_mod_12`,
    and for `v_3 = 4` splits on `exists_bump_or_all_eq_minPrimeExp` with `τ(N) ≥ 25515`
    to reach `2875229984422060080513468613367977 ≤ N`. -/
lemma subcase_1aiii_no67 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : ¬(67 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv5_6 : N.factorization 5 = 6) (h_tau : 25515 ≤ N.divisors.card)
    (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    2875229984422060080513468613367977 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hS_card_eq : S.card = 5 := by
    rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
  have h_split35 :
      minPrimePower true 3 * minPrimePower true 5 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have hS_not_excl : ∀ p ∈ S, p ∉ ([23, 31, p43, 67] : List ℕ) := by
    intro p hp
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
    have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
    have hne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
    have hne67 : p ≠ 67 := fun heq => h67 (heq ▸ hp_dvd)
    simp [hne23, hne31, hne43, hne67]
  have h_exists_exp4 : ∃ q ∈ S, 4 ≤ minPrimeExp true q :=
    exists_exp4_of_omega7_div_15 h_qpn h3_mem h5_mem hS_card_eq hS_prime19
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨r, hr_mem, hr_bump⟩ | hall
    · exact subcase_1aiii_no67_bump h_qpn h3 h23 h31 h43 h67 h3_mem h5_mem hv3_4 hv5_6 h_omega7
        hS_prime19 h_exists_exp4 hr_mem hr_bump
    · exact subcase_1aiii_no67_tau h_qpn h3 h23 h31 h43 h67 h3_mem h5_mem hv3_4 hv5_6 h_tau h_omega7 hS_prime19 hall
  · exact subcase_1aiii_no67_v3_12 h_qpn h3 h23 h31 h43 h67 h3_mem h5_mem hv3_ge12
      h_omega7 hS_prime19 h_exists_exp4

end WithFloorTable

set_option maxHeartbeats 800000 in
/-- Subcase 1a-iii: every quasiperfect number divisible by `3` and `5` with `17 ∤ N`,
    `23 ∤ N`, `τ(N) ≥ 25515`, and `Ω(N) ≥ 24` satisfies
    `2875229984422060080513468613367977 ≤ N` (`> 2.8752 × 10^33`), combining `v_31(N) ≥ 6`,
    `val_3_mod_12` and `val_5_mod_10` splitting, `ω = 7` vs `ω ≥ 8` splitting,
    the tight `v_3 = 4` upper Euler ceiling `abundancy_v3_eq_4_euler_upper`, `τ(N) ≥ 25515`,
    and `Ω(N) ≥ 24`. -/
theorem qpn_lower_bound_div_3_5_not_17_23 (h_bounds : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h17 : ¬(17 ∣ N)) (h23 : ¬(23 ∣ N))
    (h_tau : 25515 ≤ N.divisors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k)) :
    2875229984422060080513468613367977 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h_omega : 7 ≤ N.primeFactors.card := by
    have h := qpn_hagis1982_omega_bound_of_cert h_bounds h_qpn
    simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h
    exact h
  have hT35_sub : ([3, 5] : List ℕ).toFinset ⊆ N.primeFactors := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h3_mem
    · exact h5_mem
  have h_gt13 :=
    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5]) (q_max := 13)
      (by decide) (by decide) (by decide) (by decide) hT35_sub ceil_1aiii_13_nat
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hS_prime19 : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ p ≠ 23 := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    have hnotT : p ∉ ([3, 5] : List ℕ).toFinset := by simp [h1.1, h2.1]
    have hgt := h_gt13 p h2.2 hnotT
    have hp_prime := (Nat.mem_primeFactors.mp h2.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp h2.2).2.1
    have hp_ne17 : p ≠ 17 := fun heq => h17 (heq ▸ hp_dvd)
    have hp_ne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
    have h19 : 19 ≤ p := by
      by_contra hlt19
      have hcases : p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 18 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hp_prime (by decide)
    exact ⟨hp_prime, h19, hp_ne23⟩
  have h_split35 :
      minPrimePower true 3 * minPrimePower true 5 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  by_cases h31 : 31 ∣ N
  · by_cases h41 : 41 ∣ N
    · exact subcase_1aiii_31_41 h_qpn h3 h31 h41 h3_mem h5_mem h_tau h_omega hS_prime19
    · exact subcase_1aiii_31_no41 h_qpn h3 h31 h41 h3_mem h5_mem h_tau h_omega hS_prime19
  · by_cases hv5_6 : N.factorization 5 = 6
    · by_cases h43 : p43 ∣ N
      · by_cases h41 : 41 ∣ N
        · exact subcase_1aiii_43_41 h_qpn h3 h31 h43 h41 h3_mem h5_mem hv5_6 h_tau h_omega hS_prime19
        · exact subcase_1aiii_43_no41 h_qpn h3 h31 h43 h41 h3_mem h5_mem hv5_6 h_tau h_omega hS_prime19
      · by_cases hom8 : 8 ≤ N.primeFactors.card
        · have hprime : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43] : List ℕ) := by
            intro p hp
            have ⟨hpr, h19, hne23⟩ := hS_prime19 p hp
            have hp_dvd :=
              (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
            have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
            have hp_ne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
            exact ⟨hpr, h19, by simp [hne23, hp_ne31, hp_ne43]⟩
          rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
          · exact subcase_1aiii_om8_v3_4 h_qpn h3 h31 h43 h3_mem h5_mem hv3_4 hv5_6 hom8
              h_bigOmega hS_prime19
          · have hcard : W_om8_list.toFinset.card ≤ S.card := by
              rw [W_om8_card, Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
              omega
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
                hcard hprime W_om8_le small_om8_ge
            have h_split_v3 :
                (3 ^ 12) * minPrimePower true 5 * ∏ p ∈ S, minPrimePower true p =
                  (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
              rw [mul_assoc, Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
            calc 2875229984422060080513468613367977
                ≤ (3 ^ 12) * minPrimePower true 5 *
                    ∏ p ∈ W_om8_list.toFinset, minPrimePower true p := prod_W_om8_v3_12
              _ ≤ (3 ^ 12) * minPrimePower true 5 *
                    ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
              _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
              _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
        · have h_omega7 : N.primeFactors.card = 7 := by omega
          by_cases h67 : 67 ∣ N
          · by_cases h41 : 41 ∣ N
            · exact subcase_1aiii_67_41 h_qpn h3 h31 h43 h67 h41 h3_mem h5_mem hv5_6 h_tau
                h_omega7 hS_prime19
            · have h67_mem : 67 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h67, hN_ne⟩
              have h67_S : 67 ∈ S :=
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h67_mem⟩⟩
              set S67 := S.erase 67
              have hS67_card : S67.card = 4 := by
                rw [Finset.card_erase_of_mem h67_S,
                  Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
              have hprime :
                  ∀ p ∈ S67, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67] : List ℕ) := by
                intro p hp
                have ha := Finset.mem_erase.mp hp
                have ⟨hpr, h19, hne23⟩ := hS_prime19 p ha.2
                have hp_dvd :=
                  (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
                have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
                have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
                have hp_ne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
                exact ⟨hpr, h19, by simp [hne23, hp_ne31, hp_ne41, hp_ne43, ha.1]⟩
              have h_split :
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                    ∏ p ∈ S67, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
                  Finset.mul_prod_erase S (minPrimePower true) h67_S, h_split35]
              rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
              · rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨r, hr_mem, hr_bump⟩ | hall
                · have h_ex4 : ∃ q ∈ S67, 4 ≤ minPrimeExp true q := by
                    by_contra hlt4
                    push Not at hlt4
                    have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
                    have h_S1 : ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) =
                        ((5 : ℚ) / 4) * ((67 : ℚ) / 66) *
                          ∏ p ∈ S67, ((p : ℚ) / ((p : ℚ) - 1)) := by
                      have ha := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h67_S
                      have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
                      rw [← ha] at hb; dsimp only at hb; simp only [Nat.cast_ofNat] at hb
                      rw [← hb]; ring
                    rw [h_S1] at h_lo
                    have h_ge89 : ∀ p ∈ S67, p ≠ 71 → 89 ≤ p := by
                      intro p hp hp71
                      have ⟨hpr, h19, hnot⟩ := hprime p hp
                      by_contra hlt
                      have h4 := checkExpGeFourBelow_sound 19 [23, 31, 41, p43, 67, 71] 89
                        (by decide) p (by omega) (primeCand_of_prime hpr (by omega)) h19
                        (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
                            exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2, hp71⟩)
                      have := hlt4 p hp; omega
                    have h_le : ∏ p ∈ S67, ((p : ℚ) / ((p : ℚ) - 1)) ≤
                        ((71 : ℚ) / 70) * ((89 : ℚ) / 88) ^ 3 := by
                      have h89_bound : ∀ T : Finset ℕ, T ⊆ S67 → 71 ∉ T →
                          ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ((89 : ℚ) / 88) ^ T.card := by
                        intro T hT h71T
                        calc ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1))
                            ≤ ∏ _p ∈ T, ((89 : ℚ) / 88) := Finset.prod_le_prod
                              (fun p hp => by
                                have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hprime p (hT hp)).1.two_le
                                exact div_nonneg (by linarith) (by linarith))
                              (fun p hp => by
                                have h := euler_factor_le_of_le (by decide : 2 ≤ 89)
                                  (h_ge89 p (hT hp) (fun heq => h71T (heq ▸ hp)))
                                norm_num at h ⊢; exact h)
                          _ = ((89 : ℚ) / 88) ^ T.card := Finset.prod_const _
                      by_cases h71 : 71 ∈ S67
                      · rw [← Finset.mul_prod_erase S67 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71]
                        have h3_le := h89_bound (S67.erase 71) (Finset.erase_subset _ _)
                          (Finset.notMem_erase _ _)
                        rw [Finset.card_erase_of_mem h71, hS67_card] at h3_le
                        have h71_eq : ((71 : ℕ) : ℚ) / (((71 : ℕ) : ℚ) - 1) = (71 : ℚ) / 70 := by
                          norm_num
                        rw [h71_eq]; nlinarith
                      · have h4_le := h89_bound S67 (Finset.Subset.refl _) h71
                        rw [hS67_card] at h4_le
                        exact le_trans h4_le (by norm_num)
                    linarith
                  obtain ⟨q, hq_S67, hq_exp4⟩ := h_ex4
                  have ⟨hq_pr, hq_19, hq_not⟩ := hprime q hq_S67
                  have hq_pow : 79 ^ 4 ≤ minPrimePower true q := by
                    by_cases hlt : q < 79
                    · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
                        exp_ge_four_power_below_79_no41 q hlt (primeCand_of_prime hq_pr (by omega))
                        hq_19 hq_not hq_exp4
                    · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                        (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
                  set Sq := S67.erase q
                  have hcard : W_3_71_list.toFinset.card ≤ Sq.card := by
                    rw [W_3_71_card, Finset.card_erase_of_mem hq_S67, hS67_card]
                  have h_sub :=
                    prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide)
                      (by decide) hcard (fun p hp => hprime p (Finset.mem_erase.mp hp).2)
                      W_3_71_le small_67_41_ge3
                  have hr_ne3 : r ≠ 3 := by
                    intro h; subst h; rw [hv3_4] at hr_bump
                    have : minPrimeExp true 3 = 4 := by decide
                    omega
                  have hr_ne5 : r ≠ 5 := by
                    intro h; subst h; rw [hv5_6] at hr_bump
                    have : minPrimeExp true 5 = 6 := by decide
                    omega
                  have hr_ge19 : 19 ≤ r :=
                    (hS_prime19 r (Finset.mem_erase.mpr
                      ⟨hr_ne5, Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩)).2.1
                  calc 2875229984422060080513468613367977
                      ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 *
                          minPrimePower true 67 * (79 ^ 4) *
                          ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p) := by decide
                    _ ≤ r ^ 2 * (minPrimePower true 3 * minPrimePower true 5 *
                          minPrimePower true 67 * minPrimePower true q *
                          ∏ p ∈ Sq, minPrimePower true p) :=
                        Nat.mul_le_mul (Nat.pow_le_pow_left hr_ge19 2)
                          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow) h_sub)
                    _ = r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by
                        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 *
                          minPrimePower true 67),
                          Finset.mul_prod_erase S67 (minPrimePower true) hq_S67, h_split]
                    _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
                · have h_tau_split :
                      N.divisors.card = 175 * ∏ p ∈ S67, (N.factorization p + 1) := by
                    rw [card_divisors_eq_prod_primeFactors hN_ne,
                      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
                      ← Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
                      ← Finset.mul_prod_erase S (fun p => N.factorization p + 1) h67_S,
                      hv3_4, hv5_6, hall 67 h67_mem]
                    have h67e : minPrimeExp true 67 = 4 := by decide
                    rw [h67e]; ring
                  have h_prod_gt : 5 * 3 ^ (4 - 1) < ∏ p ∈ S67, (N.factorization p + 1) := by omega
                  rcases exists_two_exp_ge_four_or_one_ge_six_of_prod_gt h_qpn (by decide)
                    hS67_card h_prod_gt
                    with ⟨q, hq_S67, hq_ge6⟩ | ⟨q1, hq1_S67, q2, hq2_S67, hne12, hq1_ge4, hq2_ge4⟩
                  · have hq_mem : q ∈ N.primeFactors :=
                      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S67).2).2).2
                    have hq_exp6 : 6 ≤ minPrimeExp true q := by rw [← hall q hq_mem]; exact hq_ge6
                    have ⟨hq_pr, hq_19, hq_not⟩ := hprime q hq_S67
                    have hq_not3 : q ∉ ([23, 31, p43] : List ℕ) := by
                      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
                      exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.2.1⟩
                    have hq_pow : 47 ^ 6 ≤ minPrimePower true q := by
                      by_cases hlt : q < 47
                      · exact exp_ge_six_power_below_47 q (List.mem_range.mpr hlt)
                          (primeCand_of_prime hq_pr (by omega)) hq_19 hq_not3 hq_exp6
                      · exact le_trans (Nat.pow_le_pow_left (by omega) 6)
                          (Nat.pow_le_pow_right hq_pr.one_le hq_exp6)
                    set Sq := S67.erase q
                    have hcard : W_3_71_list.toFinset.card ≤ Sq.card := by
                      rw [W_3_71_card, Finset.card_erase_of_mem hq_S67, hS67_card]
                    have h_sub :=
                      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide)
                        (by decide) hcard (fun p hp => hprime p (Finset.mem_erase.mp hp).2)
                        W_3_71_le small_67_41_ge3
                    calc 2875229984422060080513468613367977
                        ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                            (47 ^ 6) * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := by decide
                      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                            minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p :=
                          Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow) h_sub
                      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 *
                            minPrimePower true 67),
                            Finset.mul_prod_erase S67 (minPrimePower true) hq_S67, h_split]
                      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
                  · have h_pow79 : ∀ x ∈ S67, 4 ≤ N.factorization x → 79 ^ 4 ≤ minPrimePower true x := by
                      intro x hx hx4
                      have hx_mem : x ∈ N.primeFactors :=
                        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2
                      have hx_exp4 : 4 ≤ minPrimeExp true x := by rw [← hall x hx_mem]; exact hx4
                      have ⟨hx_pr, hx_19, hx_not⟩ := hprime x hx
                      by_cases hlt : x < 79
                      · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
                          exp_ge_four_power_below_79_no41 x hlt (primeCand_of_prime hx_pr (by omega))
                          hx_19 hx_not hx_exp4
                      · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                          (Nat.pow_le_pow_right hx_pr.one_le hx_exp4)
                    set Sq1 := S67.erase q1
                    have hq2_Sq1 : q2 ∈ Sq1 := Finset.mem_erase.mpr ⟨hne12.symm, hq2_S67⟩
                    set Srem2 := Sq1.erase q2
                    have hSrem2_card : Srem2.card = 2 := by
                      rw [Finset.card_erase_of_mem hq2_Sq1, Finset.card_erase_of_mem hq1_S67, hS67_card]
                    obtain ⟨u, v, huv, hSrem2_eq⟩ := exists_pair_of_card_two hSrem2_card
                    have h_pow71 : ∀ x ∈ S67, 71 ^ 2 ≤ minPrimePower true x := by
                      intro x hx
                      have ⟨hx_pr, hx_19, hx_not⟩ := hprime x hx
                      by_cases hlt : x < 71
                      · exact checkSmallBelowExcl_sound true 19 (71 ^ 2) []
                          [23, 31, 41, p43, 67] 71 (by decide) x hlt
                          (primeCand_of_prime hx_pr (by omega)) hx_19 (by simp) hx_not
                      · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
                          (sq_le_minPrimePower true hx_pr.one_le)
                    have hu_S67 : u ∈ S67 := (Finset.mem_erase.mp
                      (Finset.mem_erase.mp (by simp [hSrem2_eq] : u ∈ Srem2)).2).2
                    have hv_S67 : v ∈ S67 := (Finset.mem_erase.mp
                      (Finset.mem_erase.mp (by simp [hSrem2_eq] : v ∈ Srem2)).2).2
                    calc 2875229984422060080513468613367977
                        ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                            (79 ^ 4 * (79 ^ 4 * (71 ^ 2 * 71 ^ 2))) := by decide
                      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                            (minPrimePower true q1 * (minPrimePower true q2 *
                              (minPrimePower true u * minPrimePower true v))) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul (h_pow79 q1 hq1_S67 hq1_ge4)
                            (Nat.mul_le_mul (h_pow79 q2 hq2_S67 hq2_ge4)
                              (Nat.mul_le_mul (h_pow71 u hu_S67) (h_pow71 v hv_S67))))
                      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                          rw [← Finset.prod_pair (ne_of_lt huv), ← hSrem2_eq,
                            Finset.mul_prod_erase Sq1 (minPrimePower true) hq2_Sq1,
                            Finset.mul_prod_erase S67 (minPrimePower true) hq1_S67, h_split]
                      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
              · have hcard : W_4_no41_list.toFinset.card ≤ S67.card := by
                  rw [W_4_no41_card, hS67_card]
                have h_sub :=
                  prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide)
                    (by decide) hcard hprime W_4_no41_le small_67_no41_ge
                have h_split_v3 :
                    (3 ^ 12) * minPrimePower true 5 * minPrimePower true 67 *
                      ∏ p ∈ S67, minPrimePower true p =
                    (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
                  rw [mul_assoc (3 ^ 12 * minPrimePower true 5),
                    Finset.mul_prod_erase S (minPrimePower true) h67_S,
                    mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
                calc 2875229984422060080513468613367977
                    ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 67 *
                        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_67_no41_v3_12
                  _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 67 *
                        ∏ p ∈ S67, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
                  _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
                  _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
          · exact subcase_1aiii_no67 h_qpn h3 h23 h31 h43 h67 h3_mem h5_mem hv5_6 h_tau
              h_omega7 hS_prime19
    · have hv5_16 : 16 ≤ N.factorization 5 := val_5_ne_6_imp_ge_16 h_qpn h5_mem hv5_6
      have h3_er5 : 3 ∈ N.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
      have h_er_comm : (N.primeFactors.erase 5).erase 3 = S := by
        ext x; simp [S, S1, and_left_comm]
      have h_split_v5 :
          minPrimePower true 3 * (5 ^ 16) * ∏ p ∈ S, minPrimePower true p =
            (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
        rw [← h_er_comm]
        calc minPrimePower true 3 * (5 ^ 16) *
                ∏ p ∈ (N.primeFactors.erase 5).erase 3, minPrimePower true p
            = (5 ^ 16) * (minPrimePower true 3 *
                ∏ p ∈ (N.primeFactors.erase 5).erase 3, minPrimePower true p) := by ring
          _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
              rw [Finset.mul_prod_erase (N.primeFactors.erase 5) (minPrimePower true) h3_er5]
      have hprime : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31] : List ℕ) := by
        intro p hp
        have ⟨hpr, h19, hne23⟩ := hS_prime19 p hp
        have hp_dvd :=
          (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
        have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
        exact ⟨hpr, h19, by simp [hne23, hp_ne31]⟩
      by_cases hom8 : 8 ≤ N.primeFactors.card
      · have hcard : W_om8_list.toFinset.card ≤ S.card := by
          rw [W_om8_card, Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]; omega
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
            hcard hprime W_om8_le (by decide)
        calc 2875229984422060080513468613367977
            ≤ minPrimePower true 3 * (5 ^ 16) *
                ∏ p ∈ W_om8_list.toFinset, minPrimePower true p := by decide
          _ ≤ minPrimePower true 3 * (5 ^ 16) *
                ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
          _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := h_split_v5
          _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h5_mem hv5_16
      · have hS_card5 : S.card = 5 := by
          rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]; omega
        obtain ⟨q, hq_S, hq_exp4⟩ :=
          exists_exp4_of_omega7_div_15 h_qpn h3_mem h5_mem hS_card5 hS_prime19
        have ⟨hq_pr, hq_19, hq_not⟩ := hprime q hq_S
        have hq_pow : p43 ^ 4 ≤ minPrimePower true q := by
          by_cases hlt : q < p43
          · exact checkExpGeFourPowerBelow_sound 19 (p43 ^ 4) [23, 31] p43
              exp_ge_four_power_below_43 q hlt (primeCand_of_prime hq_pr (by omega))
              hq_19 hq_not hq_exp4
          · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
              (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
        set Sq := S.erase q
        have hcard : W_43_list.toFinset.card ≤ Sq.card := by
          rw [W_43_card, Finset.card_erase_of_mem hq_S, hS_card5]
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide)
            hcard (fun p hp => hprime p (Finset.mem_erase.mp hp).2) W_43_le (by decide)
        calc 2875229984422060080513468613367977
            ≤ minPrimePower true 3 * (5 ^ 16) * (p43 ^ 4) *
                ∏ p ∈ W_43_list.toFinset, minPrimePower true p := by decide
          _ ≤ minPrimePower true 3 * (5 ^ 16) * minPrimePower true q *
                ∏ p ∈ Sq, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow) h_sub
          _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
              rw [mul_assoc (minPrimePower true 3 * (5 ^ 16)),
                Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split_v5]
          _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h5_mem hv5_16

/-! #### Subcase 1b: `3 ∣ N`, `5 ∤ N` (`ω(N) ≥ 8`, `τ(N) ≥ 30375`, `Ω(N) ≥ 24`, `N ≥ 119713742078038346977614370919309`) -/

section WithFloorTable
set_option linter.unusedSectionVars false
variable [FloorTableValid]

def W_1b_no7_list : List ℕ := [11, 13, 17, 23, 41, 71, 89]

lemma W_1b_no7_nodup : W_1b_no7_list.Nodup := by decide

lemma W_1b_no7_card : W_1b_no7_list.toFinset.card = 7 := by decide

lemma W_1b_no7_winner_le : checkWinnerLe true 350 152 W_1b_no7_list = true := by decide

lemma small_1b_no7_lag :
    checkLagrangianBelowExcl true 11 350 152 W_1b_no7_list [] 90 = true := by
  decide

lemma cutoff_1b_no7_lag : 152 * 90 ^ 350 ≤ 90 ^ 2 * (90 - 1) ^ 350 := by decide

lemma bound_1b_no7_nat :
    1002761148768862109645658188039841 * 3 ^ 350 *
      (W_1b_no7_list.map (fun p => p ^ 350)).prod ≤
    minPrimePower true 3 * 4 ^ 350 *
      (W_1b_no7_list.map (fun p => minPrimePower true p * (p - 1) ^ 350)).prod := by
  decide

lemma ceil_1b_7_13_17_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([17, 3, 7, 13]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([17, 3, 7, 13]).prod := by
  decide

def W_1b_7_13_list : List ℕ := [41, 71, 89, 167, 239]

lemma W_1b_7_13_nodup : W_1b_7_13_list.Nodup := by decide

lemma W_1b_7_13_card : W_1b_7_13_list.toFinset.card = 5 := by decide

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
