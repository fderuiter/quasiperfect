import Quasiperfect.AnalyticalLowerBound.Part22

/-!
# Analytical Lower Bound — Part 22b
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

/-- Subcase 1b, Branch `3, 7, 17 ∣ N; 5, 23, 31, 43 ∤ N; v_3(N) = 4`:
    reaches `1002761148768862109645658188039841 ≤ N` (`≥ 1.00276 × 10^33`) by splitting on `41 ∣ N`,
    `ω ≥ 9` vs `ω = 8`, and actively consuming `τ(N) ≥ 30375` and `Ω(N) ≥ 24`. -/
lemma subcase_1b_7_17_rem_v3_4 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h7_mem : 7 ∈ N.primeFactors) (h17_mem : 17 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4) (h_omega : 8 ≤ N.primeFactors.card)
    (h_tau : 30375 ≤ N.divisors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k))
    (hS17_prime19 : ∀ p ∈ ((N.primeFactors.erase 3).erase 7).erase 17, p.Prime ∧ 19 ≤ p) :
    1002761148768862109645658188039841 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S := N.primeFactors.erase 3
  have h7_S : 7 ∈ S := Finset.mem_erase.mpr ⟨by decide, h7_mem⟩
  set S7 := S.erase 7
  have h17_S7 : 17 ∈ S7 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
  set S17 := S7.erase 17
  have hS17_card : S17.card = N.primeFactors.card - 3 := by
    rw [Finset.card_erase_of_mem h17_S7, Finset.card_erase_of_mem h7_S,
      Finset.card_erase_of_mem h3_mem]; omega
  have hprime : ∀ p ∈ S17, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43] : List ℕ) := by
    intro p hp
    have ⟨hpr, h19⟩ := hS17_prime19 p hp
    have hp_dvd := (Nat.mem_primeFactors.mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
    have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
    have hne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hne31, hne43]⟩
  have h_split3717 :
      (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17) *
        ∏ p ∈ S17, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7),
      Finset.mul_prod_erase S7 (minPrimePower true) h17_S7, mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S (minPrimePower true) h7_S,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have h_euler_rem : ((15552 : ℚ) / 14399) ≤ ∏ p ∈ S17, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
    have ha := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
    have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
    rw [← ha] at hb; dsimp only at hb; rw [← hb] at h_lo; simp only [Nat.cast_ofNat] at h_lo
    linarith
  by_cases h41 : 41 ∣ N
  · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
    have h41_S17 : 41 ∈ S17 := Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
    set S41 := S17.erase 41
    have hS41_card : S41.card = N.primeFactors.card - 4 := by
      rw [Finset.card_erase_of_mem h41_S17, hS17_card]; omega
    have hprime41 : ∀ p ∈ S41, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) := by
      intro p hp
      have ha := Finset.mem_erase.mp hp
      have ⟨hpr, h19, hnot⟩ := hprime p ha.2
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hpr, h19, hnot.1, hnot.2.1, ha.1, hnot.2.2⟩
    have h_split41 :
        (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
          minPrimePower true 41) * ∏ p ∈ S41, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
      rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17),
        Finset.mul_prod_erase S17 (minPrimePower true) h41_S17, h_split3717]
    by_cases hom9 : 9 ≤ N.primeFactors.card
    · have hcard : W_1b_rem_no41_list.toFinset.card ≤ S41.card := by
        rw [W_1b_rem_no41_card, hS41_card]; omega
      have h_e41 : ((622080 : ℚ) / 590359) ≤ ∏ p ∈ S41, ((p : ℚ) / ((p : ℚ) - 1)) := by
        have ha := Finset.mul_prod_erase S17 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S17
        dsimp only at ha; rw [← ha] at h_euler_rem; simp only [Nat.cast_ofNat] at h_euler_rem
        linarith
      exact lower_euler_bound_of_fixed (P₀ := 268)
        (le_trans (le_of_eq h_split41) (prod_minPrimePower_le h_qpn true (fun _ => h3)))
        (by decide) (by decide) (by decide) (by decide) W_1b_rem_no41_nodup hcard hprime41 h_e41
        W_1b_rem_no41_winner_le small_1b_rem_no41_lag cutoff_1b_rem_no41_lag bound_1b_rem_41_om9_nat
    · have hom8 : N.primeFactors.card = 8 := by omega
      rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨q, hq_mem, hq_bump⟩ | h_all_eq
      · have hcard : W_1b_rem_v3_4_list.toFinset.card ≤ S17.card := by
          rw [W_1b_rem_v3_4_card, hS17_card]; omega
        have h_floor : 119713742078038346977614370919309 ≤
            ∏ p ∈ N.primeFactors, minPrimePower true p :=
          lower_euler_bound_of_fixed (P₀ := 168) (le_of_eq h_split3717) (by decide) (by decide)
            (by decide) (by decide) W_1b_rem_v3_4_nodup hcard hprime h_euler_rem
            W_1b_7_17_rem_v3_4_winner_le small_1b_7_17_rem_v3_4_lag cutoff_1b_7_17_rem_v3_4_lag
            bound_1b_7_17_rem_v3_4_nat
        have h_17sq : 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
          by_cases hq3 : q = 3
          · subst hq3
            have : minPrimeExp true 3 = 4 := by decide
            omega
          · by_cases hq7 : q = 7
            · subst hq7
              have hv7 : 8 ≤ N.factorization 7 := by
                rcases val_7_eq_4_or_ge_8 h_qpn h3 h7_mem with h4 | h8
                · have : minPrimeExp true 7 = 4 := by decide
                  omega
                · exact h8
              have h7_sp : 7 ^ 4 * ∏ p ∈ N.primeFactors, minPrimePower true p =
                  7 ^ 8 * ∏ p ∈ N.primeFactors.erase 7, minPrimePower true p := by
                rw [← Finset.mul_prod_erase N.primeFactors (minPrimePower true) h7_mem, ← mul_assoc]
                have h7e : 7 ^ 4 * minPrimePower true 7 = 7 ^ 8 := by decide
                rw [h7e]
              exact le_trans (Nat.mul_le_mul_right _ (by decide : 17 ^ 2 ≤ 7 ^ 4))
                (h7_sp ▸ prod_minPrimePower_le_with_prime h_qpn h3 h7_mem hv7)
            · have hq17 : 17 ≤ q := by
                by_cases h17q : q = 17
                · omega
                · exact le_trans (by decide : 17 ≤ 19) (hS17_prime19 q (Finset.mem_erase.mpr
                    ⟨h17q, Finset.mem_erase.mpr ⟨hq7, Finset.mem_erase.mpr ⟨hq3, hq_mem⟩⟩⟩)).2
              exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq17 2))
                (prod_minPrimePower_mul_sq_le h_qpn h3 hq_mem hq_bump)
        calc 1002761148768862109645658188039841
            ≤ 17 ^ 2 * 119713742078038346977614370919309 := by decide
          _ ≤ 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := Nat.mul_le_mul_left _ h_floor
          _ ≤ N := h_17sq
      · have hS41_card4 : S41.card = 4 := by omega
        have h_tau_S41 : 135 ≤ ∏ p ∈ S41, (N.factorization p + 1) := by
          have h_div := Nat.card_divisors hN_ne
          rw [← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
            ← Finset.mul_prod_erase S (fun p => N.factorization p + 1) h7_S,
            ← Finset.mul_prod_erase S7 (fun p => N.factorization p + 1) h17_S7,
            ← Finset.mul_prod_erase S17 (fun p => N.factorization p + 1) h41_S17,
            h_all_eq 3 h3_mem, h_all_eq 7 h7_mem, h_all_eq 17 h17_mem, h_all_eq 41 h41_mem] at h_div
          have hbase : (minPrimeExp true 3 + 1) * ((minPrimeExp true 7 + 1) *
              ((minPrimeExp true 17 + 1) * (minPrimeExp true 41 + 1))) = 225 := by decide
          have hdiv' : N.divisors.card = 225 * ∏ p ∈ S41, (N.factorization p + 1) := by
            rw [h_div]; rw [← hbase]; ring
          omega
        have h_sum_S41 : 12 ≤ ∑ p ∈ S41, N.factorization p := by
          have hsum : N.factorization.sum (fun _ k => k) = 12 + ∑ p ∈ S41, N.factorization p := by
            rw [Finsupp.sum, Nat.support_factorization,
              ← Finset.add_sum_erase N.primeFactors N.factorization h3_mem,
              ← Finset.add_sum_erase S N.factorization h7_S,
              ← Finset.add_sum_erase S7 N.factorization h17_S7,
              ← Finset.add_sum_erase S17 N.factorization h41_S17,
              h_all_eq 3 h3_mem, h_all_eq 7 h7_mem, h_all_eq 17 h17_mem, h_all_eq 41 h41_mem]
            have hbase : minPrimeExp true 3 + (minPrimeExp true 7 +
                (minPrimeExp true 17 + minPrimeExp true 41)) = 12 := by decide
            change minPrimeExp true 3 + (minPrimeExp true 7 + (minPrimeExp true 17 +
              (minPrimeExp true 41 + ∑ p ∈ S41, N.factorization p))) =
                12 + ∑ p ∈ S41, N.factorization p
            omega
          omega
        have h_ex1 : ∃ q ∈ S41, 4 ≤ N.factorization q := by
          by_contra hall
          push Not at hall
          have hprod_le : ∏ p ∈ S41, (N.factorization p + 1) ≤ 3 ^ 4 := by
            calc ∏ p ∈ S41, (N.factorization p + 1)
                ≤ ∏ _p ∈ S41, 3 := Finset.prod_le_prod' (fun p hp => by
                  have hlt := hall p hp; obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p; omega)
              _ = 3 ^ S41.card := Finset.prod_const _
              _ = 3 ^ 4 := by rw [hS41_card4]
          omega
        obtain ⟨q, hq_S41, hq_ge4⟩ := h_ex1
        have hq_mem : q ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S41).2).2).2).2
        have hq_exp4 : 4 ≤ minPrimeExp true q := by rw [← h_all_eq q hq_mem]; exact hq_ge4
        by_cases hq_ge6 : 6 ≤ N.factorization q
        · have hq_exp6 : 6 ≤ minPrimeExp true q := by rw [← h_all_eq q hq_mem]; exact hq_ge6
          have ⟨hq_pr, hq_19, hq_not⟩ := hprime41 q hq_S41
          have hq_pow : 47 ^ 6 ≤ minPrimePower true q := by
            by_cases hlt : q < 47
            · exact exp_ge_six_power_below_47 q (List.mem_range.mpr hlt)
                (primeCand_of_prime hq_pr (by omega)) hq_19
                (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
                    exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.2⟩) hq_exp6
            · exact le_trans (Nat.pow_le_pow_left (by omega) 6)
                (Nat.pow_le_pow_right hq_pr.one_le hq_exp6)
          set Sq := S41.erase q
          have hcard : W_3_71_list.toFinset.card ≤ Sq.card := by
            rw [W_3_71_card, Finset.card_erase_of_mem hq_S41, hS41_card4]
          have h_sub := prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 167 ^ 2)
            (P₀ := 168) (by decide) (by decide) (by decide) hcard
            (fun p hp => hprime41 p (Finset.mem_erase.mp hp).2) (by decide) (by decide)
          calc 1002761148768862109645658188039841
              ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 41) *
                  (47 ^ 6 * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p) := by decide
            _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 41) *
                  (minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
            _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 41) * ∏ p ∈ S41, minPrimePower true p := by
                rw [Finset.mul_prod_erase S41 (minPrimePower true) hq_S41]
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split41
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · have hq_eq4 : N.factorization q = 4 := by
            obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q; omega
          set Sq := S41.erase q
          have hSq_card3 : Sq.card = 3 := by rw [Finset.card_erase_of_mem hq_S41, hS41_card4]
          have h_sum_Sq : 2 * 3 < ∑ p ∈ Sq, N.factorization p := by
            rw [← Finset.add_sum_erase S41 N.factorization hq_S41] at h_sum_S41
            change 12 ≤ N.factorization q + ∑ p ∈ Sq, N.factorization p at h_sum_S41
            omega
          obtain ⟨r, hr_Sq, hr_ge4⟩ :=
            exists_exp_ge_four_of_sum_gt_two_mul h_qpn hSq_card3 h_sum_Sq
          have hr_S41 := (Finset.mem_erase.mp hr_Sq).2
          have hr_mem : r ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp hr_S41).2).2).2).2
          have hr_exp4 : 4 ≤ minPrimeExp true r := by rw [← h_all_eq r hr_mem]; exact hr_ge4
          have h_pow67 : ∀ x ∈ S41, 4 ≤ minPrimeExp true x → 67 ^ 4 ≤ minPrimePower true x := by
            intro x hx hx4
            have ⟨hx_pr, hx_19, hx_not⟩ := hprime41 x hx
            by_cases hlt : x < 67
            · exact small_exp4_ge_67_pow4 x (List.mem_range.mpr hlt)
                (primeCand_of_prime hx_pr (by omega)) hx_19 hx_not hx4
            · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                (Nat.pow_le_pow_right hx_pr.one_le hx4)
          set Sqr := Sq.erase r
          have hcard : ([71, 89] : List ℕ).toFinset.card ≤ Sqr.card := by
            rw [show ([71, 89] : List ℕ).toFinset.card = 2 by decide,
              Finset.card_erase_of_mem hr_Sq, hSq_card3]
          have h_sub := prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 89 ^ 2)
            (P₀ := 90) (by decide) (by decide) (by decide) hcard
            (fun p hp => hprime41 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2)
            (by decide) (by decide)
          calc 1002761148768862109645658188039841
              ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 41) *
                  (67 ^ 4 * (67 ^ 4 * ∏ p ∈ ([71, 89] : List ℕ).toFinset, minPrimePower true p)) := by
                decide
            _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 41) *
                  (minPrimePower true q * (minPrimePower true r *
                    ∏ p ∈ Sqr, minPrimePower true p)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (h_pow67 q hq_S41 hq_exp4)
                  (Nat.mul_le_mul (h_pow67 r hr_S41 hr_exp4) h_sub))
            _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 41) * ∏ p ∈ S41, minPrimePower true p := by
                rw [Finset.mul_prod_erase Sq (minPrimePower true) hr_Sq,
                  Finset.mul_prod_erase S41 (minPrimePower true) hq_S41]
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split41
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hcard : W_1b_rem_no41_list.toFinset.card ≤ S17.card := by
      rw [W_1b_rem_no41_card, hS17_card]; omega
    have hprime_no41 : ∀ p ∈ S17, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) := by
      intro p hp
      have ⟨hpr, h19, hnot⟩ := hprime p hp
      have hp_dvd := (Nat.mem_primeFactors.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
      have hne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hpr, h19, hnot.1, hnot.2.1, hne41, hnot.2.2⟩
    exact lower_euler_bound_of_fixed (P₀ := 268)
      (le_trans (le_of_eq h_split3717) (prod_minPrimePower_le h_qpn true (fun _ => h3)))
      (by decide) (by decide) (by decide) (by decide) W_1b_rem_no41_nodup hcard hprime_no41
      h_euler_rem W_1b_rem_no41_winner_le small_1b_rem_no41_lag cutoff_1b_rem_no41_lag
      bound_1b_rem_no41_nat

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
