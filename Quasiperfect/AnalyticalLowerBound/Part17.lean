import Quasiperfect.AnalyticalLowerBound.Part16

/-!
# Analytical Lower Bound — Part 17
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
lemma subcase_1aiii_no67_bump {N r : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : ¬(67 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23)
    (h_exists_exp4 : ∃ q ∈ (N.primeFactors.erase 3).erase 5, 4 ≤ minPrimeExp true q)
    (hr_mem : r ∈ N.primeFactors) (hr_bump : minPrimeExp true r + 2 ≤ N.factorization r) :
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
  have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
  have h_hi :=
    abundancy_v3_eq_4_euler_upper h_qpn h3 h3_mem h5_mem hv3_4 h_omega7 hS_prime19
  let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
  have hf_nn : ∀ p, 2 ≤ p → (0 : ℚ) ≤ f p := by
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  have h_base :
      8000000000000000000000000000000 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
    by_cases h79 : 79 ∣ N
    · have h79_mem : 79 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h79, hN_ne⟩
      have h79_S : 79 ∈ S :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h79_mem⟩⟩
      set S79 := S.erase 79
      have hS79_card : S79.card = 4 := by rw [Finset.card_erase_of_mem h79_S, hS_card_eq]
      have h_exists_q2 : ∃ q₂ ∈ S79, 4 ≤ minPrimeExp true q₂ := by
        by_contra hall
        push Not at hall
        set W4 := W_43_list.toFinset
        have hW4_card : W4.card = 4 := W_43_card
        by_cases heq : S79 = W4
        · have h_S1_eq : ∏ p ∈ S1, f p = f 5 * (f 79 * ∏ p ∈ W4, f p) := by
            rw [← heq, Finset.mul_prod_erase S f h79_S, Finset.mul_prod_erase S1 f h5_S1]
          have h_W4_val : ∏ p ∈ W4, f p = f 41 * (f 71 * (f 89 * f 167)) := by
            rw [List.prod_toFinset f (by decide : W_43_list.Nodup)]
            simp [W_43_list]
          change ∏ p ∈ S1, f p ≤ (669443 : ℚ) / 500000 at h_hi
          rw [h_S1_eq, h_W4_val] at h_hi
          simp only [f] at h_hi
          norm_num at h_hi
        · have hdiff_pos : 1 ≤ (S79 \ W4).card := by
            by_contra h0
            have hempty : S79 \ W4 = ∅ := Finset.card_eq_zero.mp (by omega)
            have hsub : S79 ⊆ W4 := Finset.sdiff_eq_empty_iff_subset.mp hempty
            exact heq (Finset.eq_of_subset_of_card_le hsub (by omega))
          have hcard_diff : (S79 \ W4).card = (W4 \ S79).card := by
            have h1 := Finset.card_inter_add_card_sdiff S79 W4
            have h2 := Finset.card_inter_add_card_sdiff W4 S79
            rw [Finset.inter_comm] at h2
            omega
          have h_out_ge239 : ∀ p ∈ S79 \ W4, 239 ≤ p := by
            intro p hp
            have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
            have ⟨hpr, h19, _⟩ := hS_prime19 p (Finset.mem_erase.mp hpS).2
            by_contra hlt
            have hlt239 : p < 239 := Nat.lt_of_not_ge hlt
            have hnotL : p ∉ W_43_list := fun h => hpnotW (List.mem_toFinset.mpr h)
            have hexp := checkExpGeFourBelow_sound 19 W_43_list 239 exp_ge_four_below_239 p
              hlt239 (primeCand_of_prime hpr (by omega)) h19 hnotL
            have := hall p hpS
            omega
          have h_prod_S79_le : ∏ p ∈ S79, f p ≤ f 41 * f 71 * f 89 * f 239 := by
            have h_W4_val : ∏ p ∈ W4, f p = f 41 * (f 71 * (f 89 * f 167)) := by
              rw [List.prod_toFinset f (by decide : W_43_list.Nodup)]
              simp [W_43_list]
            have h_ratio_le : (f 239) ^ (S79 \ W4).card * (f 167) ≤
                (f 167) ^ (W4 \ S79).card * (f 239) := by
              rw [← hcard_diff]
              have hk : ∃ m, (S79 \ W4).card = m + 1 := ⟨(S79 \ W4).card - 1, by omega⟩
              rcases hk with ⟨m, hm⟩
              rw [hm, pow_succ, pow_succ]
              have hle_base : f 239 ≤ f 167 := euler_factor_le_of_le (by decide) (by decide)
              have hpow_le : (f 239) ^ m ≤ (f 167) ^ m :=
                pow_le_pow_left₀ (hf_nn 239 (by decide)) hle_base m
              have hmul_nn : (0 : ℚ) ≤ f 239 * f 167 :=
                mul_nonneg (hf_nn 239 (by decide)) (hf_nn 167 (by decide))
              nlinarith
            have h_diff_S79 : ∏ p ∈ S79 \ W4, f p ≤ (f 239) ^ (S79 \ W4).card := by
              calc ∏ p ∈ S79 \ W4, f p
                  ≤ ∏ _p ∈ S79 \ W4, f 239 := by
                    apply Finset.prod_le_prod
                    · intro p hp
                      exact hf_nn p
                        (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2).1.two_le
                    · intro p hp
                      exact euler_factor_le_of_le (by decide) (h_out_ge239 p hp)
                _ = (f 239) ^ (S79 \ W4).card := Finset.prod_const _
            have h_diff_W4 : (f 167) ^ (W4 \ S79).card ≤ ∏ p ∈ W4 \ S79, f p := by
              calc (f 167) ^ (W4 \ S79).card
                  = ∏ _p ∈ W4 \ S79, f 167 := (Finset.prod_const _).symm
                _ ≤ ∏ p ∈ W4 \ S79, f p := by
                    apply Finset.prod_le_prod
                    · intro _ _; exact hf_nn 167 (by decide)
                    · intro p hp
                      have hpW : p ∈ W_43_list.toFinset := (Finset.mem_sdiff.mp hp).1
                      have hb : ∀ x ∈ W_43_list.toFinset, 2 ≤ x ∧ x ≤ 167 := by decide
                      exact euler_factor_le_of_le (hb p hpW).1 (hb p hpW).2
            have h_inter_nn : (0 : ℚ) ≤ ∏ p ∈ S79 ∩ W4, f p :=
              Finset.prod_nonneg (fun p hp =>
                hf_nn p (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_inter.mp hp).1).2).1.two_le)
            have h_mul_ineq :
                (∏ p ∈ S79, f p) * f 167 ≤ (∏ p ∈ W4, f p) * f 239 := by
              rw [← Finset.prod_inter_mul_prod_diff S79 W4 f,
                ← Finset.prod_inter_mul_prod_diff W4 S79 f, Finset.inter_comm W4 S79]
              calc (∏ p ∈ S79 ∩ W4, f p) * (∏ p ∈ S79 \ W4, f p) * f 167
                  = (∏ p ∈ S79 ∩ W4, f p) * ((∏ p ∈ S79 \ W4, f p) * f 167) := by ring
                _ ≤ (∏ p ∈ S79 ∩ W4, f p) * ((f 239) ^ (S79 \ W4).card * f 167) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right h_diff_S79 (hf_nn 167 (by decide))) h_inter_nn
                _ ≤ (∏ p ∈ S79 ∩ W4, f p) * ((f 167) ^ (W4 \ S79).card * f 239) :=
                    mul_le_mul_of_nonneg_left h_ratio_le h_inter_nn
                _ ≤ (∏ p ∈ S79 ∩ W4, f p) * ((∏ p ∈ W4 \ S79, f p) * f 239) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right h_diff_W4 (hf_nn 239 (by decide))) h_inter_nn
                _ = (∏ p ∈ S79 ∩ W4, f p) * (∏ p ∈ W4 \ S79, f p) * f 239 := by ring
            rw [h_W4_val] at h_mul_ineq
            have hf167_pos : (0 : ℚ) < f 167 := by simp only [f]; norm_num
            nlinarith
          have h_S1_eq : ∏ p ∈ S1, f p = f 5 * (f 79 * ∏ p ∈ S79, f p) := by
            rw [Finset.mul_prod_erase S f h79_S, Finset.mul_prod_erase S1 f h5_S1]
          have h_num :
              ((121 : ℚ) / 81) * (f 5 * (f 79 * (f 41 * f 71 * f 89 * f 239))) ≤ (2 : ℚ) := by
            simp only [f]; norm_num
          change (2 : ℚ) < ((121 : ℚ) / 81) * ∏ p ∈ S1, f p at h_lo
          rw [h_S1_eq] at h_lo
          have hc_nn : (0 : ℚ) ≤ ((121 : ℚ) / 81) * (f 5 * f 79) := by simp only [f]; norm_num
          have h_le_all :
              ((121 : ℚ) / 81) * (f 5 * (f 79 * ∏ p ∈ S79, f p)) ≤
                ((121 : ℚ) / 81) * (f 5 * (f 79 * (f 41 * f 71 * f 89 * f 239))) := by
            have h1 : ((121 : ℚ) / 81) * (f 5 * (f 79 * ∏ p ∈ S79, f p)) =
                (((121 : ℚ) / 81) * (f 5 * f 79)) * ∏ p ∈ S79, f p := by ring
            have h2 : ((121 : ℚ) / 81) * (f 5 * (f 79 * (f 41 * f 71 * f 89 * f 239))) =
                (((121 : ℚ) / 81) * (f 5 * f 79)) * (f 41 * f 71 * f 89 * f 239) := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_left h_prod_S79_le hc_nn
          linarith
      obtain ⟨q₂, hq₂_S79, hq₂_exp4⟩ := h_exists_q2
      have hq₂_S : q₂ ∈ S := (Finset.mem_erase.mp hq₂_S79).2
      have ⟨hq₂_pr, hq₂_19, _⟩ := hS_prime19 q₂ hq₂_S
      have hq₂_not_excl : q₂ ∉ ([23, 31, p43, 67, 79] : List ℕ) := by
        have hnot := hS_not_excl q₂ hq₂_S
        have hne79 : q₂ ≠ 79 := (Finset.mem_erase.mp hq₂_S79).1
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
        exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hne79⟩
      have hq₂_pow_ge : 83 ^ 4 ≤ minPrimePower true q₂ := by
        by_cases hlt : q₂ < 83
        · exact checkExpGeFourPowerBelow_sound 19 (83 ^ 4) [23, 31, p43, 67, 79] 83
            exp_ge_four_power_below_83 q₂ hlt (primeCand_of_prime hq₂_pr (by omega))
            hq₂_19 hq₂_not_excl hq₂_exp4
        · have hge : 83 ≤ q₂ := Nat.le_of_not_lt hlt
          calc 83 ^ 4 ≤ q₂ ^ 4 := Nat.pow_le_pow_left hge 4
            _ ≤ q₂ ^ minPrimeExp true q₂ := Nat.pow_le_pow_right hq₂_pr.one_le hq₂_exp4
      set Srem3 := S79.erase q₂
      have hcard : W_3_41_list.toFinset.card ≤ Srem3.card := by
        rw [W_3_41_card, Finset.card_erase_of_mem hq₂_S79, hS79_card]
      have hprime : ∀ p ∈ Srem3, p.Prime ∧ 19 ≤ p := fun p hp =>
        ⟨(hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1,
          (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff (P₀ := 90) (by decide) (by decide) (by decide) hcard
          hprime W_3_41_le small_3_41_ge
      have h_split :
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 *
            minPrimePower true q₂ * ∏ p ∈ Srem3, minPrimePower true p =
          ∏ p ∈ N.primeFactors, minPrimePower true p := by
        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79),
          Finset.mul_prod_erase S79 (minPrimePower true) hq₂_S79,
          mul_assoc (minPrimePower true 3 * minPrimePower true 5),
          Finset.mul_prod_erase S (minPrimePower true) h79_S, h_split35]
      calc 8000000000000000000000000000000
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 * (83 ^ 4) *
              ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := by decide
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 *
              minPrimePower true q₂ * ∏ p ∈ Srem3, minPrimePower true p :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hq₂_pow_ge) h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
    · by_cases hsmall : ∃ q ∈ S, q < 79 ∧ 4 ≤ minPrimeExp true q
      · obtain ⟨q, hq_S, hq_lt79, hq_exp4⟩ := hsmall
        have ⟨hq_pr, hq_19, _⟩ := hS_prime19 q hq_S
        have hq_pow_ge : 47 ^ 6 ≤ minPrimePower true q :=
          checkExpGeFourPowerBelow_sound 19 (47 ^ 6) [23, 31, p43, 67] 79
            exp_ge_four_power_below_79_small q hq_lt79 (primeCand_of_prime hq_pr (by omega))
            hq_19 (hS_not_excl q hq_S) hq_exp4
        set Sq := S.erase q
        have hcard : W_43_list.toFinset.card ≤ Sq.card := by
          rw [W_43_card, Finset.card_erase_of_mem hq_S, hS_card_eq]
        have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p := fun p hp =>
          ⟨(hS_prime19 p (Finset.mem_erase.mp hp).2).1,
            (hS_prime19 p (Finset.mem_erase.mp hp).2).2.1⟩
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff (P₀ := 168) (by decide) (by decide) (by decide) hcard
            hprime W_43_le small_43_ge
        have h_split :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
              ∏ p ∈ Sq, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
            Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split35]
        calc 8000000000000000000000000000000
            ≤ minPrimePower true 3 * minPrimePower true 5 * (47 ^ 6) *
                ∏ p ∈ W_43_list.toFinset, minPrimePower true p := by decide
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
                ∏ p ∈ Sq, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
      · push Not at hsmall
        have h_exp4_ge83 : ∀ p ∈ S, 4 ≤ minPrimeExp true p → 83 ≤ p := by
          intro p hp hexp
          have hge79 : 79 ≤ p := by
            by_contra hlt
            have := hsmall p hp (Nat.lt_of_not_ge hlt)
            omega
          have hp_pr := (hS_prime19 p hp).1
          have hp_dvd :=
            (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
          have hne79 : p ≠ 79 := fun heq => h79 (heq ▸ hp_dvd)
          by_contra hlt83
          have hcases : p = 80 ∨ p = 81 ∨ p = 82 := by omega
          rcases hcases with rfl | rfl | rfl <;> exact absurd hp_pr (by decide)
        obtain ⟨q₁, hq₁_S, hq₁_exp4⟩ := h_exists_exp4
        have hq₁_ge83 : 83 ≤ q₁ := h_exp4_ge83 q₁ hq₁_S hq₁_exp4
        have hq₁_pr := (hS_prime19 q₁ hq₁_S).1
        have hq₁_pow_ge : 83 ^ 4 ≤ minPrimePower true q₁ :=
          le_trans (Nat.pow_le_pow_left hq₁_ge83 4)
            (Nat.pow_le_pow_right hq₁_pr.one_le hq₁_exp4)
        set Sq₁ := S.erase q₁
        have hSq₁_card : Sq₁.card = 4 := by rw [Finset.card_erase_of_mem hq₁_S, hS_card_eq]
        have h_exists_q2 : ∃ q₂ ∈ Sq₁, 4 ≤ minPrimeExp true q₂ := by
          by_contra hall
          push Not at hall
          set W4 := W_43_list.toFinset
          have hW4_card : W4.card = 4 := W_43_card
          have h_out_ge168 : ∀ p ∈ Sq₁ \ W4, 168 ≤ p := by
            intro p hp
            have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
            have ⟨hpr, h19, _⟩ := hS_prime19 p (Finset.mem_erase.mp hpS).2
            by_contra hlt
            have hlt168 : p < 168 := Nat.lt_of_not_ge hlt
            have hnotL : p ∉ W_43_list := fun h => hpnotW (List.mem_toFinset.mpr h)
            have hexp := checkExpGeFourBelow_sound 19 W_43_list 168 exp_ge_four_below_168 p
              hlt168 (primeCand_of_prime hpr (by omega)) h19 hnotL
            have := hall p hpS
            omega
          have hcard_diff : (Sq₁ \ W4).card = (W4 \ Sq₁).card := by
            have h1 := Finset.card_inter_add_card_sdiff Sq₁ W4
            have h2 := Finset.card_inter_add_card_sdiff W4 Sq₁
            rw [Finset.inter_comm] at h2
            omega
          have h_prod_le : ∏ p ∈ Sq₁, f p ≤ ∏ p ∈ W4, f p := by
            rw [← Finset.prod_inter_mul_prod_diff Sq₁ W4 f,
              ← Finset.prod_inter_mul_prod_diff W4 Sq₁ f, Finset.inter_comm W4 Sq₁]
            have h_inn : (0 : ℚ) ≤ ∏ p ∈ Sq₁ ∩ W4, f p :=
              Finset.prod_nonneg (fun p hp =>
                hf_nn p (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_inter.mp hp).1).2).1.two_le)
            apply mul_le_mul_of_nonneg_left _ h_inn
            calc ∏ p ∈ Sq₁ \ W4, f p
                ≤ ∏ _p ∈ Sq₁ \ W4, f 167 := by
                  apply Finset.prod_le_prod
                  · intro p hp
                    exact hf_nn p
                      (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2).1.two_le
                  · intro p hp
                    have := h_out_ge168 p hp
                    exact euler_factor_le_of_le (by decide) (by omega)
              _ = (f 167) ^ (Sq₁ \ W4).card := Finset.prod_const _
              _ = (f 167) ^ (W4 \ Sq₁).card := by rw [hcard_diff]
              _ = ∏ _p ∈ W4 \ Sq₁, f 167 := (Finset.prod_const _).symm
              _ ≤ ∏ p ∈ W4 \ Sq₁, f p := by
                  apply Finset.prod_le_prod
                  · intro _ _; exact hf_nn 167 (by decide)
                  · intro p hp
                    have hpW : p ∈ W_43_list.toFinset := (Finset.mem_sdiff.mp hp).1
                    have hb : ∀ x ∈ W_43_list.toFinset, 2 ≤ x ∧ x ≤ 167 := by decide
                    exact euler_factor_le_of_le (hb p hpW).1 (hb p hpW).2
          have h_W4_val : ∏ p ∈ W4, f p = f 41 * (f 71 * (f 89 * f 167)) := by
            rw [List.prod_toFinset f (by decide : W_43_list.Nodup)]
            simp [W_43_list]
          have hq₁_f_le : f q₁ ≤ f 83 := euler_factor_le_of_le (by decide) hq₁_ge83
          have h_S1_eq : ∏ p ∈ S1, f p = f 5 * (f q₁ * ∏ p ∈ Sq₁, f p) := by
            rw [Finset.mul_prod_erase S f hq₁_S, Finset.mul_prod_erase S1 f h5_S1]
          have h_Sq₁_nn : (0 : ℚ) ≤ ∏ p ∈ Sq₁, f p :=
            Finset.prod_nonneg (fun p hp =>
              hf_nn p (hS_prime19 p (Finset.mem_erase.mp hp).2).1.two_le)
          have h_mul_le : f q₁ * ∏ p ∈ Sq₁, f p ≤ f 83 * ∏ p ∈ W4, f p :=
            mul_le_mul hq₁_f_le h_prod_le h_Sq₁_nn (hf_nn 83 (by decide))
          have h_num :
              ((121 : ℚ) / 81) * (f 5 * (f 83 * (f 41 * (f 71 * (f 89 * f 167))))) ≤ (2 : ℚ) := by
            simp only [f]; norm_num
          change (2 : ℚ) < ((121 : ℚ) / 81) * ∏ p ∈ S1, f p at h_lo
          rw [h_S1_eq] at h_lo
          rw [h_W4_val] at h_mul_le
          have hc_nn : (0 : ℚ) ≤ ((121 : ℚ) / 81) * f 5 := by simp only [f]; norm_num
          have h_le_all :
              ((121 : ℚ) / 81) * (f 5 * (f q₁ * ∏ p ∈ Sq₁, f p)) ≤
                ((121 : ℚ) / 81) * (f 5 * (f 83 * (f 41 * (f 71 * (f 89 * f 167))))) := by
            have h1 : ((121 : ℚ) / 81) * (f 5 * (f q₁ * ∏ p ∈ Sq₁, f p)) =
                (((121 : ℚ) / 81) * f 5) * (f q₁ * ∏ p ∈ Sq₁, f p) := by ring
            have h2 : ((121 : ℚ) / 81) * (f 5 * (f 83 * (f 41 * (f 71 * (f 89 * f 167))))) =
                (((121 : ℚ) / 81) * f 5) * (f 83 * (f 41 * (f 71 * (f 89 * f 167)))) := by ring
            rw [h1, h2]
            exact mul_le_mul_of_nonneg_left h_mul_le hc_nn
          linarith
        obtain ⟨q₂, hq₂_Sq₁, hq₂_exp4⟩ := h_exists_q2
        have hq₂_S : q₂ ∈ S := (Finset.mem_erase.mp hq₂_Sq₁).2
        have hq₂_ge83 : 83 ≤ q₂ := h_exp4_ge83 q₂ hq₂_S hq₂_exp4
        have hq₂_pr := (hS_prime19 q₂ hq₂_S).1
        have hq₂_pow_ge : 83 ^ 4 ≤ minPrimePower true q₂ :=
          le_trans (Nat.pow_le_pow_left hq₂_ge83 4)
            (Nat.pow_le_pow_right hq₂_pr.one_le hq₂_exp4)
        set Srem3 := Sq₁.erase q₂
        have hcard : W_3_41_list.toFinset.card ≤ Srem3.card := by
          rw [W_3_41_card, Finset.card_erase_of_mem hq₂_Sq₁, hSq₁_card]
        have hprime : ∀ p ∈ Srem3, p.Prime ∧ 19 ≤ p := fun p hp =>
          ⟨(hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1,
            (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1⟩
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff (P₀ := 90) (by decide) (by decide) (by decide) hcard
            hprime W_3_41_le small_3_41_ge
        have h_split :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q₁ *
              minPrimePower true q₂ * ∏ p ∈ Srem3, minPrimePower true p =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q₁),
            Finset.mul_prod_erase Sq₁ (minPrimePower true) hq₂_Sq₁,
            mul_assoc (minPrimePower true 3 * minPrimePower true 5),
            Finset.mul_prod_erase S (minPrimePower true) hq₁_S, h_split35]
        calc 8000000000000000000000000000000
            ≤ minPrimePower true 3 * minPrimePower true 5 * (83 ^ 4) * (83 ^ 4) *
                ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := by decide
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q₁ *
                minPrimePower true q₂ * ∏ p ∈ Srem3, minPrimePower true p :=
              Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq₁_pow_ge) hq₂_pow_ge) h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
  have hr_ne3 : r ≠ 3 := by
    intro h; subst h; rw [hv3_4] at hr_bump
    have : minPrimeExp true 3 = 4 := by decide
    omega
  have hr_ne5 : r ≠ 5 := by
    intro h; subst h; rw [hv5_6] at hr_bump
    have : minPrimeExp true 5 = 6 := by decide
    omega
  have hr_S : r ∈ S := Finset.mem_erase.mpr ⟨hr_ne5, Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩
  have hr_ge19 : 19 ≤ r := (hS_prime19 r hr_S).2.1
  calc 2875229984422060080513468613367977
      ≤ 19 ^ 2 * 8000000000000000000000000000000 := by decide
    _ ≤ r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hr_ge19 2) h_base
    _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump

/-- If `S` has 5 primes dividing `N` and `729 ≤ ∏_{p ∈ S} (v_p(N) + 1)`, then either
    some prime has `v_p ≥ 8`, or two distinct primes have `v_{q1} ≥ 6, v_{q2} ≥ 4`,
    or three distinct primes have `v_{qi} ≥ 4`. -/
lemma exists_tau_729_cases {N : ℕ} (h_qpn : IsQuasiperfect N) {S : Finset ℕ}
    (hcard : S.card = 5) (hprod : 729 ≤ ∏ p ∈ S, (N.factorization p + 1)) :
    (∃ q ∈ S, 8 ≤ N.factorization q) ∨
    (∃ q1 ∈ S, ∃ q2 ∈ S, q1 ≠ q2 ∧ 6 ≤ N.factorization q1 ∧ 4 ≤ N.factorization q2) ∨
    (∃ q1 ∈ S, ∃ q2 ∈ S, ∃ q3 ∈ S,
      q1 ≠ q2 ∧ q1 ≠ q3 ∧ q2 ≠ q3 ∧
      4 ≤ N.factorization q1 ∧ 4 ≤ N.factorization q2 ∧ 4 ≤ N.factorization q3) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨h_lt8, h_no64, h_no444⟩ := hnot
  have h_le6 : ∀ p ∈ S, N.factorization p ≤ 6 := by
    intro p hp
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
    have := h_lt8 p hp
    omega
  by_cases h6 : ∃ q ∈ S, 6 ≤ N.factorization q
  · obtain ⟨q, hq_S, hq6⟩ := h6
    have hrest : ∀ p ∈ S.erase q, N.factorization p + 1 ≤ 3 := by
      intro p hp
      have hpS := (Finset.mem_erase.mp hp).2
      have hne := (Finset.mem_erase.mp hp).1
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
      have := h_no64 q hq_S p hpS hne.symm hq6
      omega
    have h_le : ∏ p ∈ S, (N.factorization p + 1) ≤ 7 * 3 ^ 4 := by
      rw [← Finset.mul_prod_erase S (fun p => N.factorization p + 1) hq_S]
      have h1 : N.factorization q + 1 ≤ 7 := by have := h_le6 q hq_S; omega
      have h2 : ∏ p ∈ S.erase q, (N.factorization p + 1) ≤ 3 ^ 4 := by
        calc ∏ p ∈ S.erase q, (N.factorization p + 1)
            ≤ ∏ _p ∈ S.erase q, 3 := Finset.prod_le_prod' hrest
          _ = 3 ^ (S.erase q).card := Finset.prod_const _
          _ = 3 ^ 4 := by rw [Finset.card_erase_of_mem hq_S, hcard]
      exact Nat.mul_le_mul h1 h2
    omega
  · push Not at h6
    have h_le4 : ∀ p ∈ S, N.factorization p + 1 ≤ 5 := by
      intro p hp
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
      have := h6 p hp
      omega
    set T := S.filter (fun p => 4 ≤ N.factorization p)
    have hT_card_le : T.card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ T.card := by omega
      obtain ⟨q1, hq1_T⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨q2, hq2_T1⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hq1_T]; omega : 0 < (T.erase q1).card)
      obtain ⟨q3, hq3_T2⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hq2_T1, Finset.card_erase_of_mem hq1_T]; omega :
          0 < ((T.erase q1).erase q2).card)
      have hq1 := Finset.mem_filter.mp hq1_T
      have hq2 := Finset.mem_filter.mp (Finset.mem_erase.mp hq2_T1).2
      have hq3 := Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq3_T2).2).2
      have hlt := h_no444 q1 hq1.1 q2 hq2.1 q3 hq3.1
        (Finset.mem_erase.mp hq2_T1).1.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp hq3_T2).2).1.symm
        (Finset.mem_erase.mp hq3_T2).1.symm hq1.2 hq2.2
      have := hq3.2; omega
    have h_split :
        ∏ p ∈ S, (N.factorization p + 1) =
          (∏ p ∈ T, (N.factorization p + 1)) * ∏ p ∈ S \ T, (N.factorization p + 1) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.filter_subset _ S)]
    have hT_le : ∏ p ∈ T, (N.factorization p + 1) ≤ 5 ^ T.card := by
      calc ∏ p ∈ T, (N.factorization p + 1)
          ≤ ∏ _p ∈ T, 5 := Finset.prod_le_prod' (fun p hp => h_le4 p (Finset.mem_filter.mp hp).1)
        _ = 5 ^ T.card := Finset.prod_const _
    have hST_le : ∏ p ∈ S \ T, (N.factorization p + 1) ≤ 3 ^ (S \ T).card := by
      calc ∏ p ∈ S \ T, (N.factorization p + 1)
          ≤ ∏ _p ∈ S \ T, 3 := Finset.prod_le_prod' (fun p hp => by
            have ⟨hpS, hpnotT⟩ := Finset.mem_sdiff.mp hp
            have hlt4 : ¬(4 ≤ N.factorization p) := fun h => hpnotT (Finset.mem_filter.mpr ⟨hpS, h⟩)
            obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
            omega)
        _ = 3 ^ (S \ T).card := Finset.prod_const _
    have hST_card : (S \ T).card = 5 - T.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ S), hcard]
    have h_num : 5 ^ T.card * 3 ^ (5 - T.card) ≤ 675 := by
      have hc : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
      rcases hc with h | h | h <;> rw [h] <;> decide
    have h_le : ∏ p ∈ S, (N.factorization p + 1) ≤ 675 := by
      rw [h_split]
      exact le_trans (Nat.mul_le_mul hT_le (hST_card ▸ hST_le)) h_num
    omega

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
