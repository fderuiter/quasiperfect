import Quasiperfect.AnalyticalLowerBound.Part13

/-!
# Analytical Lower Bound — Part 14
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

/-- Subcase 1a-iii, Branch 5 (`31 ∤ N, 43 ∣ N, 41 ∤ N`): splits on `val_3_mod_12`, `ω ≥ 8` vs
    `ω = 7`, and `67 ∣ N` to reach `119713742078038346977614370919309 ≤ N`. -/
lemma subcase_1aiii_43_no41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : ¬(31 ∣ N)) (h43 : p43 ∣ N) (h41 : ¬(41 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h_omega : 7 ≤ N.primeFactors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h43_mem : p43 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
  have h43_S : p43 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩
  set S43 := S.erase p43
  have hprime43 : ∀ p ∈ S43, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have ⟨hpr, h19, hne23⟩ := hS_prime19 p ha.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
    have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hp_ne31, hp_ne41, ha.1]⟩
  have h_split43 :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
        ∏ p ∈ S43, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
      Finset.mul_prod_erase S (minPrimePower true) h43_S,
      mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · by_cases hom8 : 8 ≤ N.primeFactors.card
    · have hcard : W_5_no41_list.toFinset.card ≤ S43.card := by
        rw [W_5_no41_card, Finset.card_erase_of_mem h43_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide) hcard
          hprime43 W_5_no41_le small_43_no41_om8_ge
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
              ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := prod_W_43_no41_om8
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
              ∏ p ∈ S43, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split43
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · have hS43_card : S43.card = 4 := by
        rw [Finset.card_erase_of_mem h43_S, Finset.card_erase_of_mem h5_S1,
          Finset.card_erase_of_mem h3_mem]
        omega
      by_cases h67 : 67 ∣ N
      · have h67_mem : 67 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h67, hN_ne⟩
        have h67_S43 : 67 ∈ S43 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h67_mem⟩⟩⟩
        set S67 := S43.erase 67
        have hcard : W_3_71_list.toFinset.card ≤ S67.card := by
          rw [W_3_71_card, Finset.card_erase_of_mem h67_S43, hS43_card]
        have hprime67 :
            ∀ p ∈ S67, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have ⟨hpr, h19, hnot⟩ := hprime43 p ha.2
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, ha.1⟩
        have h_euler_rem :
            ∏ p ∈ S67, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (9282504 : ℚ) / 9003125 := by
          have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
          have ha := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h67_S43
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
            (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
              minPrimePower true 67) * ∏ p ∈ S67, minPrimePower true p ≤ N := by
          calc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                  minPrimePower true 67) * ∏ p ∈ S67, minPrimePower true p
              = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43),
                  Finset.mul_prod_erase S43 (minPrimePower true) h67_S43, h_split43]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        exact upper_euler_bound_of_fixed (P₀ := 199) h_prod_le (by decide) (by decide)
          (by decide) (by decide) (by decide) W_3_71_nodup hcard hprime67 h_euler_rem
          W_43_no41_67_winner_le small_43_no41_67_upper cutoff_43_no41_67_upper
          bound_43_no41_67_nat
      · have h_exists_exp4 : ∃ q ∈ S43, 4 ≤ minPrimeExp true q := by
          by_contra hall
          push Not at hall
          set W4 := W_4_no41_list.toFinset
          have hW4_card : W4.card = 4 := W_4_no41_card
          let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
          have hf_nn : ∀ p, 2 ≤ p → (0 : ℚ) ≤ f p := by
            intro p hp
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
            exact div_nonneg (by linarith) (by linarith)
          have h_out_ge240 : ∀ p ∈ S43 \ W4, 240 ≤ p := by
            intro p hp
            have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
            have ⟨hpr, h19, hnotEx⟩ := hprime43 p hpS
            by_contra hlt
            have hlt240 : p < 240 := Nat.lt_of_not_ge hlt
            have hnotW5 : p ∉ W_exp2_list := by
              have hne41 : p ≠ 41 := by simp at hnotEx; exact hnotEx.2.2.1
              have hnot4 : p ∉ W_4_no41_list := fun h => hpnotW (List.mem_toFinset.mpr h)
              simp only [W_exp2_list, W_4_no41_list, List.mem_cons, List.not_mem_nil,
                or_false] at hnot4 ⊢
              tauto
            have hexp := checkExpGeFourBelow_sound 19 W_exp2_list 240 exp_ge_four_below_240 p
              hlt240 (primeCand_of_prime hpr (by omega)) h19 hnotW5
            have := hall p hpS
            omega
          have hcard_diff : (S43 \ W4).card = (W4 \ S43).card := by
            have h1 := Finset.card_inter_add_card_sdiff S43 W4
            have h2 := Finset.card_inter_add_card_sdiff W4 S43
            rw [Finset.inter_comm] at h2
            omega
          have h_prod_le : ∏ p ∈ S43, f p ≤ ∏ p ∈ W4, f p := by
            rw [← Finset.prod_inter_mul_prod_diff S43 W4 f,
              ← Finset.prod_inter_mul_prod_diff W4 S43 f, Finset.inter_comm W4 S43]
            have h_inn : (0 : ℚ) ≤ ∏ p ∈ S43 ∩ W4, f p :=
              Finset.prod_nonneg (fun p hp => hf_nn p (hprime43 p (Finset.mem_inter.mp hp).1).1.two_le)
            apply mul_le_mul_of_nonneg_left _ h_inn
            calc ∏ p ∈ S43 \ W4, f p
                ≤ ∏ _p ∈ S43 \ W4, f 239 := by
                  apply Finset.prod_le_prod
                  · intro p hp; exact hf_nn p (hprime43 p (Finset.mem_sdiff.mp hp).1).1.two_le
                  · intro p hp
                    have := h_out_ge240 p hp
                    exact euler_factor_le_of_le (by decide) (by omega)
              _ = (f 239) ^ (S43 \ W4).card := Finset.prod_const _
              _ = (f 239) ^ (W4 \ S43).card := by rw [hcard_diff]
              _ = ∏ _p ∈ W4 \ S43, f 239 := (Finset.prod_const _).symm
              _ ≤ ∏ p ∈ W4 \ S43, f p := by
                  apply Finset.prod_le_prod
                  · intro _ _; exact hf_nn 239 (by decide)
                  · intro p hp
                    have hpW : p ∈ W_4_no41_list.toFinset := (Finset.mem_sdiff.mp hp).1
                    have hb : ∀ x ∈ W_4_no41_list.toFinset, 2 ≤ x ∧ x ≤ 239 := by decide
                    exact euler_factor_le_of_le (hb p hpW).1 (hb p hpW).2
          have h_W4_val : ∏ p ∈ W4, f p = f 71 * (f 89 * (f 167 * f 239)) := by
            rw [List.prod_toFinset f (by decide : W_4_no41_list.Nodup)]
            simp [W_4_no41_list]
          have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
          have h_S1_eq : ∏ p ∈ S1, f p = f 5 * (f p43 * ∏ p ∈ S43, f p) := by
            rw [Finset.mul_prod_erase S f h43_S, Finset.mul_prod_erase S1 f h5_S1]
          have h_le_num :
              ((121 : ℚ) / 81) * (f 5 * (f p43 * ∏ p ∈ W4, f p)) ≤ (2 : ℚ) := by
            rw [h_W4_val]
            simp only [f, p43]
            norm_num
          have h_le_all :
              ((121 : ℚ) / 81) * (f 5 * (f p43 * ∏ p ∈ S43, f p)) ≤
                ((121 : ℚ) / 81) * (f 5 * (f p43 * ∏ p ∈ W4, f p)) := by
            have hc_nn : (0 : ℚ) ≤ ((121 : ℚ) / 81) * (f 5 * f p43) := by
              simp only [f, p43]; norm_num
            have h1 : ((121 : ℚ) / 81) * (f 5 * (f p43 * ∏ p ∈ S43, f p)) =
                (((121 : ℚ) / 81) * (f 5 * f p43)) * ∏ p ∈ S43, f p := by ring
            have h2 : ((121 : ℚ) / 81) * (f 5 * (f p43 * ∏ p ∈ W4, f p)) =
                (((121 : ℚ) / 81) * (f 5 * f p43)) * ∏ p ∈ W4, f p := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_left h_prod_le hc_nn
          change (2 : ℚ) < ((121 : ℚ) / 81) * ∏ p ∈ S1, f p at h_lo
          rw [h_S1_eq] at h_lo
          linarith
        obtain ⟨q, hq_S43, hq_exp4⟩ := h_exists_exp4
        have ⟨hq_pr, hq_19, hq_not_excl⟩ := hprime43 q hq_S43
        have hq_ne67 : q ≠ 67 := by
          have hq_dvd :=
            (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp hq_S43).2).2).2).2.1
          exact fun heq => h67 (heq ▸ hq_dvd)
        have hq_not_excl' : q ∉ ([23, 31, 41, p43, 67] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not_excl ⊢
          exact ⟨hq_not_excl.1, hq_not_excl.2.1, hq_not_excl.2.2.1, hq_not_excl.2.2.2, hq_ne67⟩
        have hq_pow_ge : 79 ^ 4 ≤ minPrimePower true q := by
          by_cases hlt : q < 79
          · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
              exp_ge_four_power_below_79_no41 q hlt (primeCand_of_prime hq_pr (by omega))
              hq_19 hq_not_excl' hq_exp4
          · have hge : 79 ≤ q := Nat.le_of_not_lt hlt
            calc 79 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hge 4
              _ ≤ q ^ minPrimeExp true q := Nat.pow_le_pow_right hq_pr.one_le hq_exp4
        set Sq := S43.erase q
        have hcard : W_3_71_list.toFinset.card ≤ Sq.card := by
          rw [W_3_71_card, Finset.card_erase_of_mem hq_S43, hS43_card]
        have hprime_q : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) :=
          fun p hp => hprime43 p (Finset.mem_erase.mp hp).2
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide) hcard
            hprime_q W_3_71_le small_43_41_ge3
        have h_split_q :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
              minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43),
            Finset.mul_prod_erase S43 (minPrimePower true) hq_S43, h_split43]
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 * (79 ^ 4) *
                ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := prod_W_43_no41_exp4_no67
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_q
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hcard : W_4_no41_list.toFinset.card ≤ S43.card := by
      rw [W_4_no41_card, Finset.card_erase_of_mem h43_S,
        Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
      omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide) hcard
        hprime43 W_4_no41_le small_43_no41_ge
    have h_split_v3 :
        (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
          ∏ p ∈ S43, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
      rw [mul_assoc (3 ^ 12 * minPrimePower true 5),
        Finset.mul_prod_erase S (minPrimePower true) h43_S,
        mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
    calc 119713742078038346977614370919309
        ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
            ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_43_no41_v3_12
      _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
            ∏ p ∈ S43, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
      _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
