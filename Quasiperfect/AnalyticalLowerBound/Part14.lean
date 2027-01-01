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
    `ω = 7`, and `exists_bump_or_all_eq_minPrimeExp` with `τ(N) ≥ 25515` to reach `≥ 2.8752 × 10^33`. -/
lemma subcase_1aiii_43_no41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : ¬(31 ∣ N)) (h43 : p43 ∣ N) (h41 : ¬(41 ∣ N))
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
      calc 2875229984422060080513468613367977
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
      have h_exists_exp4 : ∃ q ∈ S43, 4 ≤ minPrimeExp true q := by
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
          rw [h_W4_val]; simp only [f, p43]; norm_num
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
      have h_pow67 : ∀ q ∈ S43, 4 ≤ minPrimeExp true q → 67 ^ 4 ≤ minPrimePower true q := by
        intro q hq hq4
        have ⟨hq_pr, hq_19, hq_not⟩ := hprime43 q hq
        by_cases hlt : q < 67
        · exact checkExpGeFourPowerBelow_sound 19 (67 ^ 4) [23, 31, 41, p43] 67
            exp_ge_four_power_below_67 q hlt (primeCand_of_prime hq_pr (by omega))
            hq_19 hq_not hq4
        · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
            (Nat.pow_le_pow_right hq_pr.one_le hq4)
      rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨r, hr_mem, hr_bump⟩ | hall
      · have hr19 : 19 ≤ r := by
          have hr_ne3 : r ≠ 3 := by
            intro h; subst h; rw [hv3_4] at hr_bump
            have : minPrimeExp true 3 = 4 := by decide
            omega
          have hr_ne5 : r ≠ 5 := by
            intro h; subst h; rw [hv5_6] at hr_bump
            have : minPrimeExp true 5 = 6 := by decide
            omega
          exact (hS_prime19 r (Finset.mem_erase.mpr ⟨hr_ne5,
            Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩)).2.1
        obtain ⟨q, hq_S43, hq_exp4⟩ := h_exists_exp4
        have hq_pow := h_pow67 q hq_S43 hq_exp4
        set Sq := S43.erase q
        have hcard : W_3_71_list.toFinset.card ≤ Sq.card := by
          rw [W_3_71_card, Finset.card_erase_of_mem hq_S43, hS43_card]
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide) hcard
            (fun p hp => hprime43 p (Finset.mem_erase.mp hp).2) W_3_71_le small_43_41_ge3
        have h_nat :
            2875229984422060080513468613367977 ≤
              19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                (67 ^ 4) * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p) := by decide
        calc 2875229984422060080513468613367977
            ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                (67 ^ 4) * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p) := h_nat
          _ ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow) h_sub)
          _ = 19 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by
              rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43),
                Finset.mul_prod_erase S43 (minPrimePower true) hq_S43, h_split43]
          _ ≤ r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr19 2)
          _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
      · have h_tau_split :
            N.divisors.card = 175 * ∏ p ∈ S43, (N.factorization p + 1) := by
          rw [card_divisors_eq_prod_primeFactors hN_ne,
            ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
            ← Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
            ← Finset.mul_prod_erase S (fun p => N.factorization p + 1) h43_S,
            hv3_4, hv5_6, hall p43 h43_mem]
          have h43e : minPrimeExp true p43 = 4 := by decide
          rw [h43e]; ring
        have h_prod_gt : 5 * 3 ^ (4 - 1) < ∏ p ∈ S43, (N.factorization p + 1) := by omega
        rcases exists_two_exp_ge_four_or_one_ge_six_of_prod_gt h_qpn (by decide) hS43_card
            h_prod_gt with ⟨q, hq_S43, hq_ge6⟩ | ⟨q1, hq1_S43, q2, hq2_S43, hne12, hq1_ge4, hq2_ge4⟩
        · have hq_mem : q ∈ N.primeFactors :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S43).2).2).2
          have hq_exp6 : 6 ≤ minPrimeExp true q := by rw [← hall q hq_mem]; exact hq_ge6
          have ⟨hq_pr, hq_19, hq_not⟩ := hprime43 q hq_S43
          have hq_not3 : q ∉ ([23, 31, p43] : List ℕ) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
            exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.2⟩
          have hq_pow : 47 ^ 6 ≤ minPrimePower true q := by
            by_cases hlt : q < 47
            · exact exp_ge_six_power_below_47 q (List.mem_range.mpr hlt)
                (primeCand_of_prime hq_pr (by omega)) hq_19 hq_not3 hq_exp6
            · exact le_trans (Nat.pow_le_pow_left (by omega) 6)
                (Nat.pow_le_pow_right hq_pr.one_le hq_exp6)
          set Sq := S43.erase q
          have hcard : W_3_71_list.toFinset.card ≤ Sq.card := by
            rw [W_3_71_card, Finset.card_erase_of_mem hq_S43, hS43_card]
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide)
              hcard (fun p hp => hprime43 p (Finset.mem_erase.mp hp).2) W_3_71_le small_43_41_ge3
          have h_nat :
              2875229984422060080513468613367977 ≤
                minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 * (47 ^ 6) *
                  ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := by decide
          calc 2875229984422060080513468613367977
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 * (47 ^ 6) *
                  ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := h_nat
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                  minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow) h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43),
                  Finset.mul_prod_erase S43 (minPrimePower true) hq_S43, h_split43]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · have hq1_mem : q1 ∈ N.primeFactors :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq1_S43).2).2).2
          have hq2_mem : q2 ∈ N.primeFactors :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq2_S43).2).2).2
          have hq1_pow := h_pow67 q1 hq1_S43 (by rw [← hall q1 hq1_mem]; exact hq1_ge4)
          have hq2_pow := h_pow67 q2 hq2_S43 (by rw [← hall q2 hq2_mem]; exact hq2_ge4)
          set Sq1 := S43.erase q1
          have hq2_Sq1 : q2 ∈ Sq1 := Finset.mem_erase.mpr ⟨hne12.symm, hq2_S43⟩
          set S2 := Sq1.erase q2
          have hS2_card : S2.card = 2 := by
            rw [Finset.card_erase_of_mem hq2_Sq1, Finset.card_erase_of_mem hq1_S43, hS43_card]
          obtain ⟨u, v, huv, hS2_eq⟩ := exists_pair_of_card_two hS2_card
          have hu_S43 : u ∈ S43 :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (by simp [hS2_eq] : u ∈ S2)).2).2
          have hv_S43 : v ∈ S43 :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (by simp [hS2_eq] : v ∈ S2)).2).2
          have h_pow71 : ∀ x ∈ S43, 71 ^ 2 ≤ minPrimePower true x := by
            intro x hx
            have ⟨hx_pr, hx_19, hx_not⟩ := hprime43 x hx
            by_cases hlt : x < 71
            · exact checkSmallBelowExcl_sound true 19 (71 ^ 2) [] [23, 31, 41, p43] 71
                (by decide) x hlt (primeCand_of_prime hx_pr (by omega)) hx_19 (by simp) hx_not
            · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
                (sq_le_minPrimePower true hx_pr.one_le)
          have hu_pow := h_pow71 u hu_S43
          have hv_pow := h_pow71 v hv_S43
          have h_nat :
              2875229984422060080513468613367977 ≤
                minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                  (67 ^ 4 * (67 ^ 4 * (71 ^ 2 * 71 ^ 2))) := by decide
          calc 2875229984422060080513468613367977
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                  (67 ^ 4 * (67 ^ 4 * (71 ^ 2 * 71 ^ 2))) := h_nat
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true p43 *
                  (minPrimePower true q1 * (minPrimePower true q2 *
                    (minPrimePower true u * minPrimePower true v))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq1_pow
                  (Nat.mul_le_mul hq2_pow (Nat.mul_le_mul hu_pow hv_pow)))
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [← Finset.prod_pair (ne_of_lt huv), ← hS2_eq,
                  Finset.mul_prod_erase Sq1 (minPrimePower true) hq2_Sq1,
                  Finset.mul_prod_erase S43 (minPrimePower true) hq1_S43, h_split43]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · by_cases hom8 : 8 ≤ N.primeFactors.card
    · have hcard : W_5_no41_list.toFinset.card ≤ S43.card := by
        rw [W_5_no41_card, Finset.card_erase_of_mem h43_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide) hcard
          hprime43 W_5_no41_le small_43_no41_om8_ge
      have h_split_v3 :
          (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
            ∏ p ∈ S43, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
        rw [mul_assoc (3 ^ 12 * minPrimePower true 5),
          Finset.mul_prod_erase S (minPrimePower true) h43_S,
          mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
      have h_nat :
          2875229984422060080513468613367977 ≤
            (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
              ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := by decide
      calc 2875229984422060080513468613367977
          ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
              ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := h_nat
        _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 *
              ∏ p ∈ S43, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
    · have hS43_card : S43.card = 4 := by
        rw [Finset.card_erase_of_mem h43_S, Finset.card_erase_of_mem h5_S1,
          Finset.card_erase_of_mem h3_mem]
        omega
      have h_exists_exp4 : ∃ q ∈ S43, 4 ≤ minPrimeExp true q := by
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
          have hnotW5 : p ∉ W_exp2_list := by
            have hne41 : p ≠ 41 := by simp at hnotEx; exact hnotEx.2.2.1
            have hnot4 : p ∉ W_4_no41_list := fun h => hpnotW (List.mem_toFinset.mpr h)
            simp only [W_exp2_list, W_4_no41_list, List.mem_cons, List.not_mem_nil,
              or_false] at hnot4 ⊢
            tauto
          have hexp := checkExpGeFourBelow_sound 19 W_exp2_list 240 exp_ge_four_below_240 p
            (Nat.lt_of_not_ge hlt) (primeCand_of_prime hpr (by omega)) h19 hnotW5
          have := hall p hpS; omega
        have hcard_diff : (S43 \ W4).card = (W4 \ S43).card := by
          have h1 := Finset.card_inter_add_card_sdiff S43 W4
          have h2 := Finset.card_inter_add_card_sdiff W4 S43
          rw [Finset.inter_comm] at h2; omega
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
                · intro p hp; exact euler_factor_le_of_le (by decide) (by have := h_out_ge240 p hp; omega)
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
        have h_gt2 := qpn_two_lt_euler_prod h_qpn
        have h_N_eq : ∏ p ∈ N.primeFactors, f p = f 3 * (f 5 * (f p43 * ∏ p ∈ S43, f p)) := by
          rw [Finset.mul_prod_erase S f h43_S, Finset.mul_prod_erase S1 f h5_S1,
            Finset.mul_prod_erase N.primeFactors f h3_mem]
        have h_le_num : f 3 * (f 5 * (f p43 * ∏ p ∈ W4, f p)) ≤ (2 : ℚ) := by
          rw [h_W4_val]; simp only [f, p43]; norm_num
        have h_le_all :
            f 3 * (f 5 * (f p43 * ∏ p ∈ S43, f p)) ≤ f 3 * (f 5 * (f p43 * ∏ p ∈ W4, f p)) := by
          have hc_nn : (0 : ℚ) ≤ f 3 * (f 5 * f p43) := by simp only [f, p43]; norm_num
          have h1 : f 3 * (f 5 * (f p43 * ∏ p ∈ S43, f p)) =
              (f 3 * (f 5 * f p43)) * ∏ p ∈ S43, f p := by ring
          have h2 : f 3 * (f 5 * (f p43 * ∏ p ∈ W4, f p)) =
              (f 3 * (f 5 * f p43)) * ∏ p ∈ W4, f p := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left h_prod_le hc_nn
        change (2 : ℚ) < ∏ p ∈ N.primeFactors, f p at h_gt2
        rw [h_N_eq] at h_gt2
        linarith
      obtain ⟨q, hq_S43, hq_exp4⟩ := h_exists_exp4
      have ⟨hq_pr, hq_19, hq_not⟩ := hprime43 q hq_S43
      have hq_pow : 67 ^ 4 ≤ minPrimePower true q := by
        by_cases hlt : q < 67
        · exact checkExpGeFourPowerBelow_sound 19 (67 ^ 4) [23, 31, 41, p43] 67
            exp_ge_four_power_below_67 q hlt (primeCand_of_prime hq_pr (by omega))
            hq_19 hq_not hq_exp4
        · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
            (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
      set Sq := S43.erase q
      have hcard : W_3_71_list.toFinset.card ≤ Sq.card := by
        rw [W_3_71_card, Finset.card_erase_of_mem hq_S43, hS43_card]
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide) hcard
          (fun p hp => hprime43 p (Finset.mem_erase.mp hp).2) W_3_71_le small_43_41_ge3
      have h_split_v3 :
          (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 * minPrimePower true q *
            ∏ p ∈ Sq, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
        rw [mul_assoc (3 ^ 12 * minPrimePower true 5 * minPrimePower true p43),
          Finset.mul_prod_erase S43 (minPrimePower true) hq_S43,
          mul_assoc (3 ^ 12 * minPrimePower true 5),
          Finset.mul_prod_erase S (minPrimePower true) h43_S,
          mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
      have h_nat :
          2875229984422060080513468613367977 ≤
            (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 * (67 ^ 4) *
              ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := by decide
      calc 2875229984422060080513468613367977
          ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 * (67 ^ 4) *
              ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p := h_nat
        _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true p43 * minPrimePower true q *
              ∏ p ∈ Sq, minPrimePower true p :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow) h_sub
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

lemma exists_exp4_of_omega7_div_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hS_card : ((N.primeFactors.erase 3).erase 5).card = 5)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    ∃ q ∈ (N.primeFactors.erase 3).erase 5, 4 ≤ minPrimeExp true q := by
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  by_contra hall
  push Not at hall
  set W5 := W_exp2_list.toFinset
  let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
  have hf_nn : ∀ p, 2 ≤ p → (0 : ℚ) ≤ f p := fun p hp => by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  have hS_out : ∀ p ∈ S \ W5, 240 ≤ p := by
    intro p hp
    have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpr, h19, _⟩ := hS_prime19 p hpS
    by_contra hlt
    have h4 := checkExpGeFourBelow_sound 19 W_exp2_list 240 exp_ge_four_below_240 p
      (by omega) (primeCand_of_prime hpr (by omega)) h19
      (fun h => hpnotW (List.mem_toFinset.mpr h))
    have := hall p hpS; omega
  have hcard_diff : (S \ W5).card = (W5 \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S W5
    have h2 := Finset.card_inter_add_card_sdiff W5 S
    have hW5 : W5.card = 5 := by decide
    rw [Finset.inter_comm] at h2; omega
  have h_prod_le : ∏ p ∈ S, f p ≤ ∏ p ∈ W5, f p := by
    rw [← Finset.prod_inter_mul_prod_diff S W5 f,
      ← Finset.prod_inter_mul_prod_diff W5 S f, Finset.inter_comm W5 S]
    apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg
      (fun p hp => hf_nn p (hS_prime19 p (Finset.mem_inter.mp hp).1).1.two_le))
    calc ∏ p ∈ S \ W5, f p
        ≤ ∏ _p ∈ S \ W5, f 239 := Finset.prod_le_prod
          (fun p hp => hf_nn p (hS_prime19 p (Finset.mem_sdiff.mp hp).1).1.two_le)
          (fun p hp => euler_factor_le_of_le (by decide) (by have := hS_out p hp; omega))
      _ = (f 239) ^ (S \ W5).card := Finset.prod_const _
      _ = (f 239) ^ (W5 \ S).card := by rw [hcard_diff]
      _ = ∏ _p ∈ W5 \ S, f 239 := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ W5 \ S, f p := Finset.prod_le_prod (fun _ _ => hf_nn 239 (by decide))
          (fun p hp => by
            have hb : ∀ x ∈ W_exp2_list.toFinset, 2 ≤ x ∧ x ≤ 239 := by decide
            exact euler_factor_le_of_le (hb p (Finset.mem_sdiff.mp hp).1).1
              (hb p (Finset.mem_sdiff.mp hp).1).2)
  have h_euler_N : ∏ p ∈ N.primeFactors, f p = f 3 * (f 5 * ∏ p ∈ S, f p) := by
    rw [Finset.mul_prod_erase S1 f h5_S1, Finset.mul_prod_erase N.primeFactors f h3_mem]
  have h_euler_W5 : ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, f p = f 3 * (f 5 * ∏ p ∈ W5, f p) := by
    rw [List.toFinset_cons, Finset.prod_insert (by decide : (3 : ℕ) ∉ (5 :: W_exp2_list).toFinset),
      List.toFinset_cons, Finset.prod_insert (by decide : (5 : ℕ) ∉ W5)]
  have h_gt2 := qpn_two_lt_euler_prod h_qpn
  have hlt_W5 : ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, f p < 2 := euler_W_exp2_lt_two
  have h35_nn : (0 : ℚ) ≤ f 3 * f 5 := mul_nonneg (hf_nn 3 (by decide)) (hf_nn 5 (by decide))
  have hle := mul_le_mul_of_nonneg_left h_prod_le h35_nn
  change (2 : ℚ) < ∏ p ∈ N.primeFactors, f p at h_gt2
  rw [h_euler_N] at h_gt2; rw [h_euler_W5] at hlt_W5; linarith

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
