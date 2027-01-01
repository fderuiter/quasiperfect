import Quasiperfect.AnalyticalLowerBound.Part15

/-!
# Analytical Lower Bound — Part 16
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
/-- Subcase 1a-iii, Branch 7 (`31 ∤ N, 43 ∤ N, ω = 7, 67 ∣ N, 41 ∣ N`): splits on `val_3_mod_12`,
    and for `v_3 = 4` splits on `exists_bump_or_all_eq_minPrimeExp` with `τ(N) ≥ 25515`
    to reach `2875229984422060080513468613367977 ≤ N`. -/
lemma subcase_1aiii_67_41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : 67 ∣ N) (h41 : 41 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv5_6 : N.factorization 5 = 6) (h_tau : 25515 ≤ N.divisors.card)
    (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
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
  have h_exp4_ge79 : ∀ u ∈ S_rem, 4 ≤ minPrimeExp true u → 79 ^ 4 ≤ minPrimePower true u := by
    intro u hu hexp4
    have ⟨hpr, h19, hnot⟩ := hprime_rem u hu
    by_cases hlt : u < 79
    · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
        exp_ge_four_power_below_79_no41 u hlt (primeCand_of_prime hpr (by omega)) h19 hnot hexp4
    · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
        (Nat.pow_le_pow_right hpr.one_le hexp4)
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
    have h_hi :=
      abundancy_v3_eq_4_euler_upper h_qpn h3 h3_mem h5_mem hv3_4 h_omega7 hS_prime19
    have h_euler_S1 :
        ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) =
          ((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((67 : ℚ) / 66) *
            ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) := by
      have ha := Finset.mul_prod_erase S67 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S67
      have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h67_S
      have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
      rw [← ha] at hb; rw [← hb] at hc
      dsimp only at hc; simp only [Nat.cast_ofNat] at hc; rw [← hc]; ring
    rw [h_euler_S1] at h_lo h_hi
    have h_no_71_89 : 71 ∣ N → ¬(89 ∣ N) := by
      intro h71 h89
      have h71_rem : 71 ∈ S_rem :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩⟩⟩⟩⟩
      set S2 := S_rem.erase 71
      have h89_S2 : 89 ∈ S2 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide,
              Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩⟩⟩⟩⟩⟩
      set S1' := S2.erase 89
      have hS1'_card : S1'.card = 1 := by
        rw [Finset.card_erase_of_mem h89_S2, Finset.card_erase_of_mem h71_rem, hSrem_card3]
      obtain ⟨q, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
      have ⟨hq_pr, _, _⟩ :=
        hprime_rem q (Finset.mem_erase.mp (Finset.mem_erase.mp (by simp [hS1'_eq] : q ∈ S1')).2).2
      have h_euler_rem :
          ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((71 : ℚ) / 70) * ((89 : ℚ) / 88) * ((q : ℚ) / ((q : ℚ) - 1)) := by
        rw [← Finset.mul_prod_erase S_rem (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_rem]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) = _
        rw [← Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S2]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) *
          (((89 : ℚ) / ((89 : ℚ) - 1)) * ∏ p ∈ S1', ((p : ℚ) / ((p : ℚ) - 1))) = _
        rw [hS1'_eq, Finset.prod_singleton]; ring
      rw [h_euler_rem] at h_lo h_hi
      have hq_q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤ (669443 : ℚ) / 500000 *
          (4 / 5) * (40 / 41) * (66 / 67) * (70 / 71) * (88 / 89) := by linarith
      have hq_lo : (162 : ℚ) / 121 *
          (4 / 5) * (40 / 41) * (66 / 67) * (70 / 71) * (88 / 89) <
          (q : ℚ) / ((q : ℚ) - 1) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      rw [lt_div_iff₀ (by linarith)] at hq_lo
      have hq1 : 287 < q := by exact_mod_cast (by linarith : (287 : ℚ) < (q : ℚ))
      have hq2 : q < 291 := by exact_mod_cast (by linarith : (q : ℚ) < (291 : ℚ))
      have hcases : q = 288 ∨ q = 289 ∨ q = 290 := by omega
      rcases hcases with rfl | rfl | rfl <;> exact absurd hq_pr (by decide)
    have h_no_71_167 : 71 ∣ N → ¬(167 ∣ N) := by
      intro h71 h167
      have h71_rem : 71 ∈ S_rem :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩⟩⟩⟩⟩
      set S2 := S_rem.erase 71
      have h167_S2 : 167 ∈ S2 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide,
              Nat.mem_primeFactors.mpr ⟨by decide, h167, hN_ne⟩⟩⟩⟩⟩⟩
      set S1' := S2.erase 167
      have hS1'_card : S1'.card = 1 := by
        rw [Finset.card_erase_of_mem h167_S2, Finset.card_erase_of_mem h71_rem, hSrem_card3]
      obtain ⟨q, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
      have ⟨hq_pr, _, _⟩ :=
        hprime_rem q (Finset.mem_erase.mp (Finset.mem_erase.mp (by simp [hS1'_eq] : q ∈ S1')).2).2
      have h_euler_rem :
          ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((71 : ℚ) / 70) * ((167 : ℚ) / 166) * ((q : ℚ) / ((q : ℚ) - 1)) := by
        rw [← Finset.mul_prod_erase S_rem (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_rem]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) = _
        rw [← Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h167_S2]
        change ((71 : ℚ) / ((71 : ℚ) - 1)) *
          (((167 : ℚ) / ((167 : ℚ) - 1)) * ∏ p ∈ S1', ((p : ℚ) / ((p : ℚ) - 1))) = _
        rw [hS1'_eq, Finset.prod_singleton]; ring
      rw [h_euler_rem] at h_lo h_hi
      have hq_q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤ (669443 : ℚ) / 500000 *
          (4 / 5) * (40 / 41) * (66 / 67) * (70 / 71) * (166 / 167) := by linarith
      have hq_lo : (162 : ℚ) / 121 *
          (4 / 5) * (40 / 41) * (66 / 67) * (70 / 71) * (166 / 167) <
          (q : ℚ) / ((q : ℚ) - 1) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      rw [lt_div_iff₀ (by linarith)] at hq_lo
      have hq1 : 114 < q := by exact_mod_cast (by linarith : (114 : ℚ) < (q : ℚ))
      have hq2 : q < 115 := by exact_mod_cast (by linarith : (q : ℚ) < (115 : ℚ))
      omega
    rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨r, hr_mem, hr_bump⟩ | hall
    · have h_base :
          8000000000000000000000000000000 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
        by_cases h71 : 71 ∣ N
        · have h89 : ¬(89 ∣ N) := h_no_71_89 h71
          have h167 : ¬(167 ∣ N) := h_no_71_167 h71
          have h71_rem : 71 ∈ S_rem :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩⟩⟩⟩⟩
          set S2 := S_rem.erase 71
          have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h71_rem, hSrem_card3]
          obtain ⟨p, q, hpq, hS2_eq⟩ := exists_pair_of_card_two hS2_card
          have hp_S2 : p ∈ S2 := by simp [hS2_eq]
          have hq_S2 : q ∈ S2 := by simp [hS2_eq]
          have hprime_S2 :
              ∀ u ∈ S2, u.Prime ∧ 19 ≤ u ∧
                u ∉ ([23, 31, 41, p43, 67, 71, 89, 167] : List ℕ) := by
            intro u hu
            have ha := Finset.mem_erase.mp hu
            have ⟨hpr, h19, hnot⟩ := hprime_rem u ha.2
            have hu_dvd :=
              (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2).2.1
            have hu_ne89 : u ≠ 89 := fun heq => h89 (heq ▸ hu_dvd)
            have hu_ne167 : u ≠ 167 := fun heq => h167 (heq ▸ hu_dvd)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2,
              ha.1, hu_ne89, hu_ne167⟩
          have ⟨hp_pr, hp_19, hp_not⟩ := hprime_S2 p hp_S2
          have ⟨hq_pr, hq_19, hq_not⟩ := hprime_S2 q hq_S2
          have h_any_ge239 : ∀ u ∈ S2, 239 ^ 2 ≤ minPrimePower true u := by
            intro u hu
            have ⟨hpr, h19, hnot⟩ := hprime_S2 u hu
            by_cases hlt : u < 239
            · exact checkSmallBelowExcl_sound true 19 57121 []
                [23, 31, 41, p43, 67, 71, 89, 167] 239 small_67_41_71_ge239 u hlt
                (primeCand_of_prime hpr (by omega)) h19 (by simp) hnot
            · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
                (sq_le_minPrimePower true hpr.one_le)
          have h_eq :
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true 67 * minPrimePower true 71 *
                (minPrimePower true p * minPrimePower true q) =
              ∏ u ∈ N.primeFactors, minPrimePower true u := by
            rw [← Finset.prod_pair (ne_of_lt hpq), ← hS2_eq,
              mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true 67),
              Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem, h_split_rem]
          by_cases hexp4 : 4 ≤ minPrimeExp true p ∨ 4 ≤ minPrimeExp true q
          · have h_nat :
                8000000000000000000000000000000 ≤
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 67 * minPrimePower true 71 * (79 ^ 4 * 239 ^ 2) := by decide
            rcases hexp4 with hp4 | hq4
            · exact le_trans h_nat (h_eq ▸ Nat.mul_le_mul_left _
                (Nat.mul_le_mul (h_exp4_ge79 p (Finset.mem_erase.mp hp_S2).2 hp4)
                  (h_any_ge239 q hq_S2)))
            · have hmul : 79 ^ 4 * 239 ^ 2 ≤ minPrimePower true p * minPrimePower true q := by
                rw [mul_comm (79 ^ 4)]
                exact Nat.mul_le_mul (h_any_ge239 p hp_S2)
                  (h_exp4_ge79 q (Finset.mem_erase.mp hq_S2).2 hq4)
              exact le_trans h_nat (h_eq ▸ Nat.mul_le_mul_left _ hmul)
          · push Not at hexp4
            exfalso
            have hp_ge239 : 239 ≤ p := by
              by_contra hlt
              have h4 := checkExpGeFourBelow_sound 19 [23, 31, 41, p43, 67, 71, 89, 167] 239
                exp_ge_four_67_41_no71_89 p (by omega) (primeCand_of_prime hp_pr (by omega))
                hp_19 hp_not
              omega
            have hq_ge311 : 311 ≤ q := by
              by_contra hlt
              have hq_ne239 : q ≠ 239 := by omega
              have h4 := checkExpGeFourBelow_sound 19 [23, 31, 41, p43, 67, 71, 89, 167, 239] 311
                (by decide) q (by omega) (primeCand_of_prime hq_pr (by omega)) hq_19
                (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
                    exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.1, hq_not.2.2.2.1, hq_not.2.2.2.2.1,
                      hq_not.2.2.2.2.2.1, hq_not.2.2.2.2.2.2.1, hq_not.2.2.2.2.2.2.2, hq_ne239⟩)
              omega
            have h_euler_rem :
                ∏ u ∈ S_rem, ((u : ℚ) / ((u : ℚ) - 1)) =
                  ((71 : ℚ) / 70) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) := by
              rw [← Finset.mul_prod_erase S_rem (fun u => (u : ℚ) / ((u : ℚ) - 1)) h71_rem]
              change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ u ∈ S2, ((u : ℚ) / ((u : ℚ) - 1)) = _
              rw [hS2_eq, Finset.prod_pair (ne_of_lt hpq)]; norm_num
            rw [h_euler_rem] at h_lo
            have h1 := euler_factor_le_of_le (by decide : 2 ≤ 239) hp_ge239
            have h2 := euler_factor_le_of_le (by decide : 2 ≤ 311) hq_ge311
            have hq_nn : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
              have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
              exact div_nonneg (by linarith) (by linarith)
            have hprod : ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
                ((239 : ℚ) / 238) * ((311 : ℚ) / 310) := by
              have := mul_le_mul h1 h2 hq_nn (by norm_num); norm_num at this ⊢; exact this
            linarith
        · by_cases h89 : 89 ∣ N
          · have h89_rem : 89 ∈ S_rem :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                  Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩⟩⟩⟩⟩
            set S2 := S_rem.erase 89
            have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h89_rem, hSrem_card3]
            obtain ⟨p, q, hpq, hS2_eq⟩ := exists_pair_of_card_two hS2_card
            have hp_S2 : p ∈ S2 := by simp [hS2_eq]
            have hq_S2 : q ∈ S2 := by simp [hS2_eq]
            have hprime_S2 :
                ∀ u ∈ S2, u.Prime ∧ 19 ≤ u ∧ u ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
              intro u hu
              have ha := Finset.mem_erase.mp hu
              have ⟨hpr, h19, hnot⟩ := hprime_rem u ha.2
              have hu_dvd :=
                (Nat.mem_primeFactors.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2).2.1
              have hu_ne71 : u ≠ 71 := fun heq => h71 (heq ▸ hu_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2,
                hu_ne71, ha.1⟩
            have ⟨hp_pr, hp_19, hp_not⟩ := hprime_S2 p hp_S2
            have ⟨hq_pr, hq_19, hq_not⟩ := hprime_S2 q hq_S2
            have h_eq :
                minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 67 * minPrimePower true 89 *
                  (minPrimePower true p * minPrimePower true q) =
                ∏ u ∈ N.primeFactors, minPrimePower true u := by
              rw [← Finset.prod_pair (ne_of_lt hpq), ← hS2_eq,
                mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 67),
                Finset.mul_prod_erase S_rem (minPrimePower true) h89_rem, h_split_rem]
            have h_any_ge167 : ∀ u ∈ S2, 167 ^ 2 ≤ minPrimePower true u := by
              intro u hu
              have ⟨hpr, h19, hnot⟩ := hprime_S2 u hu
              by_cases hlt : u < 167
              · exact checkSmallBelowExcl_sound true 19 27889 [] [23, 31, 41, p43, 67, 71, 89] 167
                  small_67_41_89_ge167 u hlt (primeCand_of_prime hpr (by omega)) h19 (by simp) hnot
              · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
                  (sq_le_minPrimePower true hpr.one_le)
            by_cases hexp4 : 4 ≤ minPrimeExp true p ∨ 4 ≤ minPrimeExp true q
            · have h_nat :
                  8000000000000000000000000000000 ≤
                    minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true 67 * minPrimePower true 89 * (79 ^ 4 * 167 ^ 2) := by decide
              rcases hexp4 with hp4 | hq4
              · exact le_trans h_nat (h_eq ▸ Nat.mul_le_mul_left _
                  (Nat.mul_le_mul (h_exp4_ge79 p (Finset.mem_erase.mp hp_S2).2 hp4)
                    (h_any_ge167 q hq_S2)))
              · have hmul : 79 ^ 4 * 167 ^ 2 ≤ minPrimePower true p * minPrimePower true q := by
                  rw [mul_comm (79 ^ 4)]
                  exact Nat.mul_le_mul (h_any_ge167 p hp_S2)
                    (h_exp4_ge79 q (Finset.mem_erase.mp hq_S2).2 hq4)
                exact le_trans h_nat (h_eq ▸ Nat.mul_le_mul_left _ hmul)
            · push Not at hexp4
              exfalso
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
              have h_euler_rem :
                  ∏ u ∈ S_rem, ((u : ℚ) / ((u : ℚ) - 1)) =
                    ((89 : ℚ) / 88) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) := by
                rw [← Finset.mul_prod_erase S_rem (fun u => (u : ℚ) / ((u : ℚ) - 1)) h89_rem]
                change ((89 : ℚ) / ((89 : ℚ) - 1)) * ∏ u ∈ S2, ((u : ℚ) / ((u : ℚ) - 1)) = _
                rw [hS2_eq, Finset.prod_pair (ne_of_lt hpq)]; norm_num
              rw [h_euler_rem] at h_lo
              have h1 := euler_factor_le_of_le (by decide : 2 ≤ 167) hp_ge167
              have h2 := euler_factor_le_of_le (by decide : 2 ≤ 239) hq_ge239
              have hq_nn : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
                have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
                exact div_nonneg (by linarith) (by linarith)
              have hprod : ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
                  ((167 : ℚ) / 166) * ((239 : ℚ) / 238) := by
                have := mul_le_mul h1 h2 hq_nn (by norm_num); norm_num at this ⊢; exact this
              linarith
          · have hprime :
                ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67, 71, 89] : List ℕ) := by
              intro p hp
              have ⟨hpr, h19, hnot⟩ := hprime_rem p hp
              have hp_dvd :=
                (Nat.mem_primeFactors.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2).2.1
              have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
              have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2,
                hp_ne71, hp_ne89⟩
            have h_exists_exp4 : ∃ q ∈ S_rem, 4 ≤ minPrimeExp true q := by
              by_contra hall_lt
              push Not at hall_lt
              have h_ge167 : ∀ p ∈ S_rem, 167 ≤ p := by
                intro p hp
                have ⟨hpr, h19, hnot⟩ := hprime p hp
                by_contra hlt
                have h4 := checkExpGeFourBelow_sound 19 [23, 31, 41, p43, 67, 71, 89] 167
                  (by decide) p (by omega) (primeCand_of_prime hpr (by omega)) h19 hnot
                have := hall_lt p hp; omega
              have h_prod_le : ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ((167 : ℚ) / 166) ^ 3 := by
                calc ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1))
                    ≤ ∏ _p ∈ S_rem, ((167 : ℚ) / 166) := by
                      apply Finset.prod_le_prod
                      · intro p hp
                        have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hprime p hp).1.two_le
                        exact div_nonneg (by linarith) (by linarith)
                      · intro p hp
                        have h := euler_factor_le_of_le (by decide : 2 ≤ 167) (h_ge167 p hp)
                        norm_num at h ⊢; exact h
                  _ = ((167 : ℚ) / 166) ^ S_rem.card := Finset.prod_const _
                  _ = ((167 : ℚ) / 166) ^ 3 := by rw [hSrem_card3]
              linarith
            obtain ⟨q, hq_rem, hq_exp4⟩ := h_exists_exp4
            set Sq := S_rem.erase q
            have hcard : W_2_167_list.toFinset.card ≤ Sq.card := by
              rw [W_2_167_card, Finset.card_erase_of_mem hq_rem, hSrem_card3]
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
                hcard (fun p hp => hprime p (Finset.mem_erase.mp hp).2)
                W_2_167_le small_67_41_no71_no89_2_ge
            calc 8000000000000000000000000000000
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 67 * (79 ^ 4) *
                    ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p := by decide
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 67 * minPrimePower true q *
                    ∏ p ∈ Sq, minPrimePower true p :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left _ (h_exp4_ge79 q hq_rem hq_exp4)) h_sub
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                  rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 *
                    minPrimePower true 41 * minPrimePower true 67),
                    Finset.mul_prod_erase S_rem (minPrimePower true) hq_rem, h_split_rem]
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
          ≤ 19 ^ 2 * 8000000000000000000000000000000 := by decide
        _ ≤ r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hr_ge19 2) h_base
        _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
    · exact subcase_1aiii_67_41_tau h_qpn h3 h31 h43 h67 h41 h3_mem h5_mem hv3_4 hv5_6 h_tau
        h_omega7 hS_prime19 hall
  · exact subcase_1aiii_67_41_v3_12 h_qpn h3 h31 h43 h67 h41 h3_mem h5_mem hv3_ge12 h_omega7
      hS_prime19

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
