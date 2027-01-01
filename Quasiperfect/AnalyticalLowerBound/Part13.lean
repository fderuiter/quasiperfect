import Quasiperfect.AnalyticalLowerBound.Part12

/-!
# Analytical Lower Bound — Part 13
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

/-- Subcase 1a-iii, Branch 4 (`31 ∤ N, 43 ∣ N, 41 ∣ N, v_5 = 6`): splits on `val_3_mod_12`, `ω ≥ 8` vs
    `ω = 7`, and `71 ∣ N` / `89 ∣ N` using `h_tau` and the tight `v_3 = 4` Euler interval. -/
lemma subcase_1aiii_43_41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : ¬(31 ∣ N)) (h43 : p43 ∣ N) (h41 : 41 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv5_6 : N.factorization 5 = 6) (h_tau : 25515 ≤ N.divisors.card)
    (h_omega : 7 ≤ N.primeFactors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    2875229984422060080513468613367977 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h43_mem : p43 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
  have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
  have h43_S : p43 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩
  set S43 := S.erase p43
  have h41_S43 : 41 ∈ S43 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
  set S_rem := S43.erase 41
  have hprime_rem : ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have hb := Finset.mem_erase.mp ha.2
    have ⟨hpr, h19, hne23⟩ := hS_prime19 p hb.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb.2).2).2).2.1
    have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hp_ne31, ha.1, hb.1]⟩
  have h_split_rem :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p := by
    calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p
        = minPrimePower true 3 * (minPrimePower true 5 *
            (minPrimePower true p43 * (minPrimePower true 41 *
              ∏ p ∈ S_rem, minPrimePower true p))) := by ring
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [Finset.mul_prod_erase S43 (minPrimePower true) h41_S43,
            Finset.mul_prod_erase S (minPrimePower true) h43_S,
            Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
            Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · by_cases hom8 : 8 ≤ N.primeFactors.card
    · have hcard : W_4_no41_list.toFinset.card ≤ S_rem.card := by
        rw [W_4_no41_card, Finset.card_erase_of_mem h41_S43, Finset.card_erase_of_mem h43_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have h_euler_rem :
          ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (1125152 : ℚ) / 1101875 := by
        have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
        have ha := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S43
        have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S
        have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
        have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
        rw [← ha] at hb; rw [← hb] at hc; rw [← hc] at hd
        dsimp only at hd
        simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hd
        rw [← hd] at h_lt
        linarith
      have h_prod_le :
          (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true p43) * ∏ p ∈ S_rem, minPrimePower true p ≤ N := by
        rw [h_split_rem]; exact prod_minPrimePower_le h_qpn true (fun _ => h3)
      exact upper_euler_bound_of_fixed (P₀ := 240) h_prod_le (by decide) (by decide)
        (by decide) (by decide) (by decide) W_4_no41_nodup hcard hprime_rem h_euler_rem
        W_43_41_om8_winner_le small_43_41_om8_upper cutoff_43_41_om8_upper bound_43_41_om8_nat
    · have h_omega7 : N.primeFactors.card = 7 := by omega
      have hSrem_card3 : S_rem.card = 3 := by
        rw [Finset.card_erase_of_mem h41_S43, Finset.card_erase_of_mem h43_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
      have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
      have h_hi :=
        abundancy_v3_eq_4_euler_upper h_qpn h3 h3_mem h5_mem hv3_4 h_omega7 hS_prime19
      have h_euler_S1 :
          ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((43 : ℚ) / 42) *
              ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) := by
        have ha := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S43
        have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S
        have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
        rw [← ha] at hb
        rw [← hb] at hc
        dsimp only at hc
        simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hc
        rw [← hc]
        ring
      rw [h_euler_S1] at h_lo h_hi
      by_cases h71 : 71 ∣ N
      · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
        have h71_rem : 71 ∈ S_rem :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
        have hSrem_sub : S_rem ⊆ N.primeFactors :=
          Finset.Subset.trans (Finset.erase_subset _ _)
            (Finset.Subset.trans (Finset.erase_subset _ _)
              (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)))
        exact subcase_1aiii_43_41_71 h_qpn h3 h43 h71 h3_mem h5_mem h41_mem h43_mem
          hv3_4 hv5_6 h_tau hS_prime19 rfl hSrem_card3 hSrem_sub h71_rem hprime_rem
          h_split_rem h_lo h_hi
      · by_cases h89 : 89 ∣ N
        · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
          have h89_rem : 89 ∈ S_rem :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩
          exact subcase_1aiii_43_41_no71_89 h_qpn h3 h3_mem h5_mem h41_mem h43_mem
            hv3_4 hv5_6 h_tau hS_prime19 rfl hSrem_card3 h89_rem hprime_rem h_split_rem
            h_lo h_hi
        · have hprime :
              ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 71, 89] : List ℕ) := by
            intro p hp
            have ⟨hpr, h19, hnot⟩ := hprime_rem p hp
            have hp_dvd :=
              (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2).2.1
            have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
            have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hp_ne71, hp_ne89⟩
          rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with
              ⟨r, hr_mem, hr_bump⟩ | h_all_eq
          · have hr19 : 19 ≤ r := by
              have hr_ne3 : r ≠ 3 := by
                intro heq; subst heq
                have h3e : minPrimeExp true 3 = 4 := by decide
                omega
              have hr_ne5 : r ≠ 5 := by
                intro heq; subst heq
                have h5e : minPrimeExp true 5 = 6 := by decide
                omega
              exact (hS_prime19 r (Finset.mem_erase.mpr ⟨hr_ne5,
                Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩)).2.1
            have h_exists_exp4 : ∃ q ∈ S_rem, 4 ≤ minPrimeExp true q := by
              by_contra hall
              push Not at hall
              have h_ge167 : ∀ p ∈ S_rem, 167 ≤ p := by
                intro p hp
                have ⟨hpr, h19, hnot⟩ := hprime p hp
                by_contra hlt
                have hnotW : p ∉ W_exp2_list := by
                  simp only [W_exp2_list, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
                  omega
                have h4 := checkExpGeFourBelow_sound 19 W_exp2_list 240 exp_ge_four_below_240 p
                  (by omega) (primeCand_of_prime hpr (by omega)) h19 hnotW
                have := hall p hp; omega
              have h_prod_le : ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ((167 : ℚ) / 166) ^ 3 := by
                calc ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1))
                    ≤ ∏ _p ∈ S_rem, ((167 : ℚ) / 166) := by
                      apply Finset.prod_le_prod
                      · intro p hp
                        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hprime p hp).1.two_le
                        exact div_nonneg (by linarith) (by linarith)
                      · intro p hp
                        have := euler_factor_le_of_le (by decide : 2 ≤ 167) (h_ge167 p hp)
                        norm_num at this; exact this
                  _ = ((167 : ℚ) / 166) ^ S_rem.card := Finset.prod_const _
                  _ = ((167 : ℚ) / 166) ^ 3 := by rw [hSrem_card3]
              linarith
            obtain ⟨q, hq_rem, hq_exp4⟩ := h_exists_exp4
            have ⟨hq_pr, hq_19, hq_not⟩ := hprime_rem q hq_rem
            have hq_pow : 67 ^ 4 ≤ minPrimePower true q := by
              by_cases hlt : q < 67
              · exact checkExpGeFourPowerBelow_sound 19 (67 ^ 4) [23, 31, 41, p43] 67
                  exp_ge_four_power_below_67 q hlt (primeCand_of_prime hq_pr (by omega))
                  hq_19 hq_not hq_exp4
              · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                  (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
            set Sremq := S_rem.erase q
            have hcard : W_2_167_list.toFinset.card ≤ Sremq.card := by
              rw [W_2_167_card, Finset.card_erase_of_mem hq_rem, hSrem_card3]
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
                hcard (fun p hp => hprime p (Finset.mem_erase.mp hp).2) W_2_167_le
                small_43_41_no71_no89_2_ge
            have h_nat :
                2875229984422060080513468613367977 ≤
                  19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 *
                    (67 ^ 4 * ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p)) := by decide
            calc 2875229984422060080513468613367977
                ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 *
                    (67 ^ 4 * ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p)) := h_nat
              _ ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 *
                    (minPrimePower true q * ∏ p ∈ Sremq, minPrimePower true p)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub))
              _ = 19 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by
                  rw [Finset.mul_prod_erase S_rem (minPrimePower true) hq_rem, h_split_rem]
              _ ≤ r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
                  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr19 2)
              _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
          · have h_tau_eq :
                N.divisors.card =
                  525 * ∏ p ∈ S_rem, (N.factorization p + 1) := by
              rw [card_divisors_eq_prod_primeFactors hN_ne,
                ← Finset.mul_prod_erase N.primeFactors (fun t => N.factorization t + 1) h3_mem,
                ← Finset.mul_prod_erase S1 (fun t => N.factorization t + 1) h5_S1,
                ← Finset.mul_prod_erase S (fun t => N.factorization t + 1) h43_S,
                ← Finset.mul_prod_erase S43 (fun t => N.factorization t + 1) h41_S43,
                h_all_eq 3 h3_mem, h_all_eq 5 h5_mem, h_all_eq p43 h43_mem, h_all_eq 41 h41_mem]
              have h_base :
                  (minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
                    ((minPrimeExp true p43 + 1) * (minPrimeExp true 41 + 1))) = 525 := by decide
              calc (minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
                      ((minPrimeExp true p43 + 1) * ((minPrimeExp true 41 + 1) *
                        ∏ p ∈ S_rem, (N.factorization p + 1))))
                  = ((minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
                      ((minPrimeExp true p43 + 1) * (minPrimeExp true 41 + 1)))) *
                      ∏ p ∈ S_rem, (N.factorization p + 1) := by ring
                _ = 525 * ∏ p ∈ S_rem, (N.factorization p + 1) := by rw [h_base]
            have h_prod_gt : 5 * 3 ^ (3 - 1) < ∏ p ∈ S_rem, (N.factorization p + 1) := by omega
            rcases exists_two_exp_ge_four_or_one_ge_six_of_prod_gt h_qpn (by decide) hSrem_card3
                h_prod_gt with ⟨q, hq_rem, hq_ge6⟩ | ⟨q1, hq1_rem, q2, hq2_rem, hne12, hq1_ge4, hq2_ge4⟩
            · have hq_mem : q ∈ N.primeFactors :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hq_rem).2).2).2).2
              have hq_exp6 : 6 ≤ minPrimeExp true q := by rw [← h_all_eq q hq_mem]; exact hq_ge6
              have ⟨hq_pr, hq_19, hq_not⟩ := hprime_rem q hq_rem
              have hq_not3 : q ∉ ([23, 31, p43] : List ℕ) := by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
                exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.2⟩
              have hq_pow : 47 ^ 6 ≤ minPrimePower true q := by
                by_cases hlt : q < 47
                · exact exp_ge_six_power_below_47 q (List.mem_range.mpr hlt)
                    (primeCand_of_prime hq_pr (by omega)) hq_19 hq_not3 hq_exp6
                · exact le_trans (Nat.pow_le_pow_left (by omega) 6)
                    (Nat.pow_le_pow_right hq_pr.one_le hq_exp6)
              set Sremq := S_rem.erase q
              have hcard : W_2_167_list.toFinset.card ≤ Sremq.card := by
                rw [W_2_167_card, Finset.card_erase_of_mem hq_rem, hSrem_card3]
              have h_sub :=
                prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
                  hcard (fun p hp => hprime p (Finset.mem_erase.mp hp).2) W_2_167_le
                  small_43_41_no71_no89_2_ge
              have h_nat :
                  2875229984422060080513468613367977 ≤
                    minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true p43 *
                      (47 ^ 6 * ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p) := by decide
              calc 2875229984422060080513468613367977
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true p43 *
                      (47 ^ 6 * ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p) := h_nat
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true p43 *
                      (minPrimePower true q * ∏ p ∈ Sremq, minPrimePower true p) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    rw [Finset.mul_prod_erase S_rem (minPrimePower true) hq_rem, h_split_rem]
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
            · have h_pow67 : ∀ x ∈ S_rem, 4 ≤ N.factorization x → 67 ^ 4 ≤ minPrimePower true x := by
                intro x hx hx4
                have hx_mem : x ∈ N.primeFactors :=
                  (Finset.mem_erase.mp (Finset.mem_erase.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).2).2
                have hx_exp4 : 4 ≤ minPrimeExp true x := by rw [← h_all_eq x hx_mem]; exact hx4
                have ⟨hx_pr, hx_19, hx_not⟩ := hprime_rem x hx
                by_cases hlt : x < 67
                · exact checkExpGeFourPowerBelow_sound 19 (67 ^ 4) [23, 31, 41, p43] 67
                    exp_ge_four_power_below_67 x hlt (primeCand_of_prime hx_pr (by omega))
                    hx_19 hx_not hx_exp4
                · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                    (Nat.pow_le_pow_right hx_pr.one_le hx_exp4)
              have hq1_pow := h_pow67 q1 hq1_rem hq1_ge4
              have hq2_pow := h_pow67 q2 hq2_rem hq2_ge4
              set Sq1 := S_rem.erase q1
              have hq2_Sq1 : q2 ∈ Sq1 := Finset.mem_erase.mpr ⟨hne12.symm, hq2_rem⟩
              set S1' := Sq1.erase q2
              have hS1'_card : S1'.card = 1 := by
                rw [Finset.card_erase_of_mem hq2_Sq1, Finset.card_erase_of_mem hq1_rem, hSrem_card3]
              obtain ⟨u, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
              have hu_rem : u ∈ S_rem :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp (by simp [hS1'_eq] : u ∈ S1')).2).2
              have ⟨hu_pr, hu_19, hu_not⟩ := hprime u hu_rem
              have hu_pow : 167 ^ 2 ≤ minPrimePower true u := by
                by_cases hlt : u < 167
                · exact checkSmallBelowExcl_sound true 19 (167 ^ 2) []
                    [23, 31, 41, p43, 71, 89] 167 (by decide) u hlt
                    (primeCand_of_prime hu_pr (by omega)) hu_19 (by simp) hu_not
                · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
                    (sq_le_minPrimePower true hu_pr.one_le)
              have h_nat :
                  2875229984422060080513468613367977 ≤
                    minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true p43 * (67 ^ 4 * (67 ^ 4 * 167 ^ 2)) := by decide
              calc 2875229984422060080513468613367977
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true p43 * (67 ^ 4 * (67 ^ 4 * 167 ^ 2)) := h_nat
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true p43 *
                      (minPrimePower true q1 * (minPrimePower true q2 * minPrimePower true u)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul hq1_pow (Nat.mul_le_mul hq2_pow hu_pow))
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    rw [← Finset.prod_singleton (minPrimePower true) u, ← hS1'_eq,
                      Finset.mul_prod_erase Sq1 (minPrimePower true) hq2_Sq1,
                      Finset.mul_prod_erase S_rem (minPrimePower true) hq1_rem, h_split_rem]
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · by_cases hom8 : 8 ≤ N.primeFactors.card
    · have hcard : W_4_no41_list.toFinset.card ≤ S_rem.card := by
        rw [W_4_no41_card, Finset.card_erase_of_mem h41_S43, Finset.card_erase_of_mem h43_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide) hcard
          hprime_rem W_4_no41_le small_43_no41_ge
      have h_split_v3 :
          ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
            ∏ p ∈ S_rem, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
        calc ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
                ∏ p ∈ S_rem, minPrimePower true p
            = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true p43 *
                (minPrimePower true 41 * ∏ p ∈ S_rem, minPrimePower true p))) := by ring
          _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
              rw [Finset.mul_prod_erase S43 (minPrimePower true) h41_S43,
                Finset.mul_prod_erase S (minPrimePower true) h43_S,
                Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
      have h_nat :
          2875229984422060080513468613367977 ≤
            ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
              ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide
      calc 2875229984422060080513468613367977
          ≤ ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
              ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := h_nat
        _ ≤ ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
              ∏ p ∈ S_rem, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
    · have h_omega7 : N.primeFactors.card = 7 := by omega
      have hSrem_card3 : S_rem.card = 3 := by
        rw [Finset.card_erase_of_mem h41_S43, Finset.card_erase_of_mem h43_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
      have h_split_v3 :
          ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
            ∏ p ∈ S_rem, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
        calc ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
                ∏ p ∈ S_rem, minPrimePower true p
            = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true p43 *
                (minPrimePower true 41 * ∏ p ∈ S_rem, minPrimePower true p))) := by ring
          _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
              rw [Finset.mul_prod_erase S43 (minPrimePower true) h41_S43,
                Finset.mul_prod_erase S (minPrimePower true) h43_S,
                Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
      have h_euler_rem :
          ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (4001 : ℚ) / 2000 *
            (2 / 3) * (4 / 5) * (40 / 41) * (42 / 43) := by
        have h_le := euler_prod_le_v3_ge_12 h_qpn h3 h3_mem h5_mem hv3_ge12 h_omega7 hS_prime19
        have ha := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S43
        have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S
        have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
        have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
        rw [← ha] at hb; rw [← hb] at hc; rw [← hc] at hd
        dsimp only at hd
        simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hd
        rw [← hd] at h_le
        linarith
      by_cases h7189 : 71 ∣ N ∨ 89 ∣ N
      · have h_case : ∀ x : ℕ, x ∈ S_rem → x = 71 ∨ x = 89 → 2875229984422060080513468613367977 ≤ N := by
          intro x hx_rem hx_eq
          set S2 := S_rem.erase x
          have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem hx_rem, hSrem_card3]
          obtain ⟨p, q, hpq, hS2_eq⟩ := exists_pair_of_card_two hS2_card
          have hp_rem : p ∈ S_rem := (Finset.mem_erase.mp (by simp [hS2_eq] : p ∈ S2)).2
          have hq_rem : q ∈ S_rem := (Finset.mem_erase.mp (by simp [hS2_eq] : q ∈ S2)).2
          have hp_pr := (hprime_rem p hp_rem).1
          have hq_pr := (hprime_rem q hq_rem).1
          have h_ex : ((x : ℚ) / ((x : ℚ) - 1)) *
              (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) =
              ∏ r ∈ S_rem, ((r : ℚ) / ((r : ℚ) - 1)) := by
            rw [← Finset.mul_prod_erase S_rem (fun r => (r : ℚ) / ((r : ℚ) - 1)) hx_rem]
            change _ = ((x : ℚ) / ((x : ℚ) - 1)) * ∏ r ∈ S2, ((r : ℚ) / ((r : ℚ) - 1))
            rw [hS2_eq, Finset.prod_pair (ne_of_lt hpq)]
          have hx_ge : (89 : ℚ) / 88 ≤ (x : ℚ) / ((x : ℚ) - 1) := by
            rcases hx_eq with rfl | rfl <;> norm_num
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
          have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
          have hpq_pos : (0 : ℚ) < ((p : ℚ) - 1) * ((q : ℚ) - 1) :=
            mul_pos (by linarith) (by linarith)
          have hpq_euler_nn : (0 : ℚ) ≤ ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) :=
            mul_nonneg (div_nonneg (by linarith) (by linarith)) (div_nonneg (by linarith) (by linarith))
          have h_pq_le : ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
              (10053 : ℚ) / 10 ^ 4 := by
            have h1 : (89 : ℚ) / 88 * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) ≤
                ∏ r ∈ S_rem, ((r : ℚ) / ((r : ℚ) - 1)) := by
              rw [← h_ex]; exact mul_le_mul_of_nonneg_right hx_ge hpq_euler_nn
            linarith
          have h_pq_ge : 143000 ≤ p * q := by
            have h_clear : (p : ℚ) * (q : ℚ) ≤ (10053 : ℚ) / 10 ^ 4 * (((p : ℚ) - 1) * ((q : ℚ) - 1)) := by
              rw [div_mul_div_comm, div_le_iff₀ hpq_pos] at h_pq_le
              exact h_pq_le
            have h_sum : ((p : ℚ) - 1) + ((q : ℚ) - 1) ≤ (53 : ℚ) / 10 ^ 4 * (((p : ℚ) - 1) * ((q : ℚ) - 1)) := by
              nlinarith
            have h_amgm : 4 * (((p : ℚ) - 1) * ((q : ℚ) - 1)) ≤ (((p : ℚ) - 1) + ((q : ℚ) - 1)) ^ 2 := by
              nlinarith [sq_nonneg (((p : ℚ) - 1) - ((q : ℚ) - 1))]
            have h_lb : (143000 : ℚ) ≤ (p : ℚ) * (q : ℚ) := by nlinarith
            exact_mod_cast h_lb
          have hx_pow : 71 ^ 2 ≤ minPrimePower true x := by
            rcases hx_eq with rfl | rfl <;> decide
          have hpq_pow : 143000 ^ 2 ≤ minPrimePower true p * minPrimePower true q := by
            calc 143000 ^ 2 ≤ (p * q) ^ 2 := Nat.pow_le_pow_left h_pq_ge 2
              _ = p ^ 2 * q ^ 2 := mul_pow p q 2
              _ ≤ minPrimePower true p * minPrimePower true q :=
                  Nat.mul_le_mul (sq_le_minPrimePower true hp_pr.one_le)
                    (sq_le_minPrimePower true hq_pr.one_le)
          have h_nat :
              2875229984422060080513468613367977 ≤
                ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
                  (71 ^ 2 * 143000 ^ 2) := by decide
          calc 2875229984422060080513468613367977
              ≤ ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
                  (71 ^ 2 * 143000 ^ 2) := h_nat
            _ ≤ ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
                  (minPrimePower true x * (minPrimePower true p * minPrimePower true q)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hx_pow hpq_pow)
            _ = (3 ^ 12) * ∏ r ∈ S1, minPrimePower true r := by
                rw [← Finset.prod_pair (ne_of_lt hpq), ← hS2_eq,
                  Finset.mul_prod_erase S_rem (minPrimePower true) hx_rem, h_split_v3]
            _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
        rcases h7189 with h71 | h89
        · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
          exact h_case 71 (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩) (Or.inl rfl)
        · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
          exact h_case 89 (Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩) (Or.inr rfl)
      · push Not at h7189
        have hprime :
            ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 71, 89] : List ℕ) := by
          intro p hp
          have ⟨hpr, h19, hnot⟩ := hprime_rem p hp
          have hp_dvd :=
            (Nat.mem_primeFactors.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2).2.1
          have hp_ne71 : p ≠ 71 := fun heq => h7189.1 (heq ▸ hp_dvd)
          have hp_ne89 : p ≠ 89 := fun heq => h7189.2 (heq ▸ hp_dvd)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hp_ne71, hp_ne89⟩
        have hcard : W_3_167_list.toFinset.card ≤ S_rem.card := by
          rw [W_3_167_card, hSrem_card3]
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
            hcard hprime W_3_167_le small_43_41_no71_no89_ge
        have h_nat :
            2875229984422060080513468613367977 ≤
              ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
                ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := by decide
        calc 2875229984422060080513468613367977
            ≤ ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
                ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := h_nat
          _ ≤ ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
                ∏ p ∈ S_rem, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
          _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
          _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
