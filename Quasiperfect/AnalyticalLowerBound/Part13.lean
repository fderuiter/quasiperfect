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
    (hv5_6 : N.factorization 5 = 6) (h_tau : 19845 ≤ N.divisors.card)
    (h_omega : 7 ≤ N.primeFactors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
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
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide) hcard
          hprime_rem W_4_no41_le small_43_no41_ge
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true p43 *
              ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_43_41_om8
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p :=
            Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_rem
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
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
            have hcard : W_3_167_list.toFinset.card ≤ S_rem.card := by
              rw [W_3_167_card, hSrem_card3]
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
                hcard hprime W_3_167_le small_43_41_no71_no89_ge
            have h_floor :
                1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
              calc 1120715823281223115632126515625
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true p43 *
                      ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := prod_W_43_41_no71_no89
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p :=
                    Nat.mul_le_mul_left _ h_sub
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_rem
            calc 119713742078038346977614370919309
                ≤ 19 ^ 2 * 1120715823281223115632126515625 := by decide
              _ ≤ 19 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
                  Nat.mul_le_mul_left _ h_floor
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
            have h_prod_gt : 3 ^ 3 < ∏ p ∈ S_rem, (N.factorization p + 1) := by omega
            obtain ⟨q, hq_rem, hq_ge4⟩ :=
              exists_exp_ge_four_of_prod_gt_pow_three h_qpn hSrem_card3 h_prod_gt
            have hq_exp4 : 4 ≤ minPrimeExp true q := by
              have hq_mem : q ∈ N.primeFactors :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hq_rem).2).2).2).2
              rw [← h_all_eq q hq_mem]; exact hq_ge4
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
                119713742078038346977614370919309 ≤
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 *
                    (67 ^ 4 * ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p) := by decide
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 *
                    (67 ^ 4 * ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p) := h_nat
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 *
                    (minPrimePower true q * ∏ p ∈ Sremq, minPrimePower true p) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
              _ = minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p := by
                  rw [Finset.mul_prod_erase S_rem (minPrimePower true) hq_rem]
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_rem
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hT_sub : ([3, 5, 41, p43] : List ℕ).toFinset ⊆ N.primeFactors := by
      intro r hr
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact h3_mem
      · exact h5_mem
      · exact h41_mem
      · exact h43_mem
    have h_gt47 :=
      prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 41, p43]) (q_max := 47)
        (by decide) (by decide) (by decide) (by decide) hT_sub ceil_1aiii_43_41_47_nat
    have hcard : W_3_89_list.toFinset.card ≤ S_rem.card := by
      rw [W_3_89_card, Finset.card_erase_of_mem h41_S43, Finset.card_erase_of_mem h43_S,
        Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
      omega
    have hprime53 : ∀ p ∈ S_rem, p.Prime ∧ 53 ≤ p ∧ p ∉ ([] : List ℕ) := by
      intro p hp
      have ha := Finset.mem_erase.mp hp
      have hb := Finset.mem_erase.mp ha.2
      have hc := Finset.mem_erase.mp hb.2
      have hd := Finset.mem_erase.mp hc.2
      have hnotT : p ∉ ([3, 5, 41, p43] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1, hd.1]
      have hgt := h_gt47 p hd.2 hnotT
      have hpr := (Nat.mem_primeFactors.mp hd.2).1
      have h53 : 53 ≤ p := by
        by_contra hlt
        have hcases : p = 48 ∨ p = 49 ∨ p = 50 ∨ p = 51 ∨ p = 52 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd hpr (by decide)
      exact ⟨hpr, h53, by simp⟩
    have h_euler_rem :
        ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (1125152 : ℚ) / 1101875 := by
      have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
      have ha := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S43
      have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S
      have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
      have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
      rw [← ha] at hb
      rw [← hb] at hc
      rw [← hc] at hd
      dsimp only at hd
      simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hd
      rw [← hd] at h_lt
      linarith
    have h_prod_le :
        ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
          ∏ p ∈ S_rem, minPrimePower true p ≤ N := by
      calc ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true p43) *
              ∏ p ∈ S_rem, minPrimePower true p
          = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true p43 *
              (minPrimePower true 41 * ∏ p ∈ S_rem, minPrimePower true p))) := by ring
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
            rw [Finset.mul_prod_erase S43 (minPrimePower true) h41_S43,
              Finset.mul_prod_erase S (minPrimePower true) h43_S,
              Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
    exact upper_euler_bound_of_fixed (P₀ := 288) h_prod_le (by decide) (by decide)
      (by decide) (by decide) (by decide) W_3_89_nodup hcard hprime53 h_euler_rem
      W_43_41_v3_12_winner_le small_43_41_v3_12_upper cutoff_43_41_v3_12_upper bound_43_41_v3_12_nat

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
