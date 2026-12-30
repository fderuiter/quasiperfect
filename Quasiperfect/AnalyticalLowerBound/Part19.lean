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
    and for `v_3 = 4` splits on `exists_bump_or_all_eq_minPrimeExp` with `τ(N) ≥ 19845`
    to reach `119713742078038346977614370919309 ≤ N`. -/
lemma subcase_1aiii_no67 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : ¬(67 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv5_6 : N.factorization 5 = 6) (h_tau : 19845 ≤ N.divisors.card)
    (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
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
  have h_exists_exp4 : ∃ q ∈ S, 4 ≤ minPrimeExp true q := by
    by_contra hall
    push Not at hall
    set W5 := W_exp2_list.toFinset
    have hW5_card : W5.card = 5 := by decide
    let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
    have hf_nonneg : ∀ p, 2 ≤ p → (0 : ℚ) ≤ f p := by
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      exact div_nonneg (by linarith) (by linarith)
    have hS_out_ge240 : ∀ p ∈ S \ W5, 240 ≤ p := by
      intro p hp
      have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
      have ⟨hpr, h19, _⟩ := hS_prime19 p hpS
      by_contra hlt
      have hlt240 : p < 240 := Nat.lt_of_not_ge hlt
      have hnotL : p ∉ W_exp2_list := fun h => hpnotW (List.mem_toFinset.mpr h)
      have hexp4 := checkExpGeFourBelow_sound 19 W_exp2_list 240 exp_ge_four_below_240 p
        hlt240 (primeCand_of_prime hpr (by omega)) h19 hnotL
      have hlt4 := hall p hpS
      omega
    have hcard_eq_diff : (S \ W5).card = (W5 \ S).card := by
      have h1 := Finset.card_inter_add_card_sdiff S W5
      have h2 := Finset.card_inter_add_card_sdiff W5 S
      rw [Finset.inter_comm] at h2
      omega
    have h_prod_S_le : ∏ p ∈ S, f p ≤ ∏ p ∈ W5, f p := by
      rw [← Finset.prod_inter_mul_prod_diff S W5 f,
        ← Finset.prod_inter_mul_prod_diff W5 S f, Finset.inter_comm W5 S]
      have h_inter_nn : (0 : ℚ) ≤ ∏ p ∈ S ∩ W5, f p :=
        Finset.prod_nonneg (fun p hp => hf_nonneg p (hS_prime19 p (Finset.mem_inter.mp hp).1).1.two_le)
      apply mul_le_mul_of_nonneg_left _ h_inter_nn
      calc ∏ p ∈ S \ W5, f p
          ≤ ∏ _p ∈ S \ W5, f 239 := by
            apply Finset.prod_le_prod
            · intro p hp; exact hf_nonneg p (hS_prime19 p (Finset.mem_sdiff.mp hp).1).1.two_le
            · intro p hp
              have := hS_out_ge240 p hp
              exact euler_factor_le_of_le (by decide) (by omega)
        _ = (f 239) ^ (S \ W5).card := Finset.prod_const _
        _ = (f 239) ^ (W5 \ S).card := by rw [hcard_eq_diff]
        _ = ∏ _p ∈ W5 \ S, f 239 := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ W5 \ S, f p := by
            apply Finset.prod_le_prod
            · intro _ _; exact hf_nonneg 239 (by decide)
            · intro p hp
              have hpW : p ∈ W_exp2_list.toFinset := (Finset.mem_sdiff.mp hp).1
              have hp_bounds : ∀ x ∈ W_exp2_list.toFinset, 2 ≤ x ∧ x ≤ 239 := by decide
              exact euler_factor_le_of_le (hp_bounds p hpW).1 (hp_bounds p hpW).2
    have h_euler_N : ∏ p ∈ N.primeFactors, f p = f 3 * (f 5 * ∏ p ∈ S, f p) := by
      rw [Finset.mul_prod_erase S1 f h5_S1, Finset.mul_prod_erase N.primeFactors f h3_mem]
    have h_euler_W5 : ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, f p = f 3 * (f 5 * ∏ p ∈ W5, f p) := by
      have h3_not : (3 : ℕ) ∉ (5 :: W_exp2_list).toFinset := by decide
      have h5_not : (5 : ℕ) ∉ W5 := by decide
      rw [List.toFinset_cons, Finset.prod_insert h3_not,
        List.toFinset_cons, Finset.prod_insert h5_not]
    have h_lt2 : ∏ p ∈ N.primeFactors, f p < 2 := by
      rw [h_euler_N]
      have h35_nn : (0 : ℚ) ≤ f 3 * f 5 :=
        mul_nonneg (hf_nonneg 3 (by decide)) (hf_nonneg 5 (by decide))
      have hle : f 3 * (f 5 * ∏ p ∈ S, f p) ≤ f 3 * (f 5 * ∏ p ∈ W5, f p) := by
        have h1 : f 3 * (f 5 * ∏ p ∈ S, f p) = (f 3 * f 5) * ∏ p ∈ S, f p := by ring
        have h2 : f 3 * (f 5 * ∏ p ∈ W5, f p) = (f 3 * f 5) * ∏ p ∈ W5, f p := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left h_prod_S_le h35_nn
      have hlt_W5 : ∏ p ∈ (3 :: 5 :: W_exp2_list).toFinset, f p < 2 := euler_W_exp2_lt_two
      linarith
    have h_gt2 := qpn_two_lt_euler_prod h_qpn
    linarith
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
    have h_hi :=
      abundancy_v3_eq_4_euler_upper h_qpn h3 h3_mem h5_mem hv3_4 h_omega7 hS_prime19
    let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
    have hf_nn : ∀ p, 2 ≤ p → (0 : ℚ) ≤ f p := by
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      exact div_nonneg (by linarith) (by linarith)
    rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨r, hr_mem, hr_bump⟩ | hall
    · exact subcase_1aiii_no67_bump h_qpn h3 h23 h31 h43 h67 h3_mem h5_mem hv3_4 hv5_6 h_omega7
        hS_prime19 h_exists_exp4 hr_mem hr_bump
    · exact subcase_1aiii_no67_tau h_qpn h3 h23 h31 h43 h67 h3_mem h5_mem hv3_4 hv5_6 h_tau h_omega7 hS_prime19 hall
  · obtain ⟨q, hq_S, hq_exp4⟩ := h_exists_exp4
    have ⟨hq_prime, hq_19, _⟩ := hS_prime19 q hq_S
    have hq_pow_ge : 79 ^ 4 ≤ minPrimePower true q := by
      by_cases hlt : q < 79
      · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, p43, 67] 79
          exp_ge_four_power_below_79 q hlt (primeCand_of_prime hq_prime (by omega))
          hq_19 (hS_not_excl q hq_S) hq_exp4
      · have hge : 79 ≤ q := Nat.le_of_not_lt hlt
        calc 79 ^ 4 ≤ q ^ 4 := Nat.pow_le_pow_left hge 4
          _ ≤ q ^ minPrimeExp true q := Nat.pow_le_pow_right hq_prime.one_le hq_exp4
    set Sq := S.erase q
    have hcard : W_43_list.toFinset.card ≤ Sq.card := by
      rw [W_43_card, Finset.card_erase_of_mem hq_S, hS_card_eq]
    have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p := fun p hp =>
      ⟨(hS_prime19 p (Finset.mem_erase.mp hp).2).1,
        (hS_prime19 p (Finset.mem_erase.mp hp).2).2.1⟩
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff (P₀ := 168) (by decide) (by decide) (by decide) hcard
        hprime W_43_le small_43_ge
    have h_split_v3 :
        (3 ^ 12) * minPrimePower true 5 * minPrimePower true q *
          ∏ p ∈ Sq, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
      rw [mul_assoc (3 ^ 12 * minPrimePower true 5),
        Finset.mul_prod_erase S (minPrimePower true) hq_S,
        mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
    calc 119713742078038346977614370919309
        ≤ (3 ^ 12) * minPrimePower true 5 * (79 ^ 4) *
            ∏ p ∈ W_43_list.toFinset, minPrimePower true p := prod_W_om7_v3_12_exp4
      _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true q *
            ∏ p ∈ Sq, minPrimePower true p :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
      _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

end WithFloorTable

/-- Subcase 1a-iii: every quasiperfect number divisible by `3` and `5` with `17 ∤ N`,
    `23 ∤ N`, `τ(N) ≥ 19845`, and `Ω(N) ≥ 22` satisfies
    `119713742078038346977614370919309 ≤ N` (`> 1.1971 × 10^32`), combining `v_31(N) ≥ 6`,
    `val_3_mod_12` and `val_5_mod_10` splitting, `ω = 7` vs `ω ≥ 8` splitting,
    the tight `v_3 = 4` upper Euler ceiling `abundancy_v3_eq_4_euler_upper`, and `τ(N) ≥ 19845`. -/
theorem qpn_lower_bound_div_3_5_not_17_23 (h_bounds : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h17 : ¬(17 ∣ N)) (h23 : ¬(23 ∣ N))
    (h_tau : 19845 ≤ N.divisors.card)
    (_h_bigOmega : 22 ≤ N.factorization.sum (fun _ k => k)) :
    119713742078038346977614370919309 ≤ N := by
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
    · exact subcase_1aiii_31_41 h_qpn h3 h31 h41 h3_mem h5_mem h_omega hS_prime19
    · exact subcase_1aiii_31_no41 h_qpn h3 h31 h41 h3_mem h5_mem h_omega hS_prime19
  · by_cases hv5_6 : N.factorization 5 = 6
    · by_cases h43 : p43 ∣ N
      · by_cases h41 : 41 ∣ N
        · exact subcase_1aiii_43_41 h_qpn h3 h31 h43 h41 h3_mem h5_mem hv5_6 h_tau h_omega hS_prime19
        · exact subcase_1aiii_43_no41 h_qpn h3 h31 h43 h41 h3_mem h5_mem h_omega hS_prime19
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
          · have hcard : W_om8_v3_4_list.toFinset.card ≤ S.card := by
              rw [W_om8_v3_4_card, Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
              omega
            have h_euler_rem :
                (648 : ℚ) / 605 ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
              have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
              have hc := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
              rw [← hc] at h_lo
              simp only [Nat.cast_ofNat] at h_lo
              linarith
            have h_prod_le :
                (minPrimePower true 3 * minPrimePower true 5) *
                  ∏ p ∈ S, minPrimePower true p ≤ N := by
              rw [h_split35]
              exact prod_minPrimePower_le h_qpn true (fun _ => h3)
            exact lower_euler_bound_of_fixed (P₀ := 303) h_prod_le (by decide) (by decide)
              (by decide) (by decide) W_om8_v3_4_nodup hcard hprime h_euler_rem
              W_om8_v3_4_winner_le small_om8_v3_4_lag cutoff_om8_v3_4_lag bound_om8_v3_4_nat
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
            calc 119713742078038346977614370919309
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
                · have hcard : W_4_no41_list.toFinset.card ≤ S67.card := by
                    rw [W_4_no41_card, hS67_card]
                  have h_sub :=
                    prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide)
                      (by decide) hcard hprime W_4_no41_le small_67_no41_ge
                  have h_base :
                      1120715823281223115632126515625 ≤
                        ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    calc 1120715823281223115632126515625
                        ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                            ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_67_no41
                      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                            ∏ p ∈ S67, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
                      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
                  have hr_ne3 : r ≠ 3 := by
                    intro h; subst h; rw [hv3_4] at hr_bump
                    have : minPrimeExp true 3 = 4 := by decide
                    omega
                  have hr_ne5 : r ≠ 5 := by
                    intro h; subst h; rw [hv5_6] at hr_bump
                    have : minPrimeExp true 5 = 6 := by decide
                    omega
                  have hr_S : r ∈ S :=
                    Finset.mem_erase.mpr ⟨hr_ne5, Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩
                  have hr_ge19 : 19 ≤ r := (hS_prime19 r hr_S).2.1
                  calc 119713742078038346977614370919309
                      ≤ 19 ^ 2 * 1120715823281223115632126515625 := by decide
                    _ ≤ r ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
                        Nat.mul_le_mul (Nat.pow_le_pow_left hr_ge19 2) h_base
                    _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
                · have h_tau_split :
                      N.divisors.card = 175 * ∏ p ∈ S67, (N.factorization p + 1) := by
                    rw [card_divisors_eq_prod_primeFactors hN_ne,
                      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
                      ← Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
                      ← Finset.mul_prod_erase S (fun p => N.factorization p + 1) h67_S,
                      hv3_4, hv5_6, hall 67 h67_mem]
                    have h67e : minPrimeExp true 67 = 4 := by decide
                    rw [h67e]
                    ring
                  have h_prod_gt : 3 ^ 4 < ∏ p ∈ S67, (N.factorization p + 1) := by omega
                  obtain ⟨q, hq_S67, hq_ge4⟩ :=
                    exists_exp_ge_four_of_prod_gt_pow_three h_qpn hS67_card h_prod_gt
                  have hq_mem : q ∈ N.primeFactors :=
                    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S67).2).2).2
                  have hq_exp4 : 4 ≤ minPrimeExp true q := by rw [← hall q hq_mem]; exact hq_ge4
                  have ⟨hq_pr, hq_19, hq_not⟩ := hprime q hq_S67
                  have hq_pow_ge : 79 ^ 4 ≤ minPrimePower true q := by
                    by_cases hlt : q < 79
                    · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
                        exp_ge_four_power_below_79_no41 q hlt (primeCand_of_prime hq_pr (by omega))
                        hq_19 hq_not hq_exp4
                    · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                        (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
                  set Sq := S67.erase q
                  have hcard : W_3_71_list.toFinset.card ≤ Sq.card := by
                    rw [W_3_71_card, Finset.card_erase_of_mem hq_S67, hS67_card]
                  have hprime_q :
                      ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67] : List ℕ) :=
                    fun p hp => hprime p (Finset.mem_erase.mp hp).2
                  have h_sub :=
                    prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide)
                      (by decide) hcard hprime_q W_3_71_le small_67_41_ge3
                  have h_split_q :
                      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                        minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p =
                      ∏ p ∈ N.primeFactors, minPrimePower true p := by
                    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 *
                      minPrimePower true 67),
                      Finset.mul_prod_erase S67 (minPrimePower true) hq_S67, h_split]
                  calc 119713742078038346977614370919309
                      ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                          (79 ^ 4) * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p :=
                        prod_W_67_no41_case2
                    _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 67 *
                          minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p :=
                        Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
                    _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split_q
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
                calc 119713742078038346977614370919309
                    ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 67 *
                        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_67_no41_v3_12
                  _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 67 *
                        ∏ p ∈ S67, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
                  _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
                  _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
          · exact subcase_1aiii_no67 h_qpn h3 h23 h31 h43 h67 h3_mem h5_mem hv5_6 h_tau
              h_omega7 hS_prime19
    · have hv5_16 : 16 ≤ N.factorization 5 := val_5_ne_6_imp_ge_16 h_qpn h5_mem hv5_6
      have hcard : W_exp2_list.toFinset.card ≤ S.card := by
        have hW5 : W_exp2_list.toFinset.card = 5 := by decide
        rw [hW5, Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have hprime : ∀ p ∈ S, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31] : List ℕ) := by
        intro p hp
        have ⟨hpr, h19, hne23⟩ := hS_prime19 p hp
        have hp_dvd :=
          (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
        have hp_ne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
        exact ⟨hpr, h19, by simp [hne23, hp_ne31]⟩
      have hW_le : ∀ p ∈ W_exp2_list.toFinset, minPrimePower true p ≤ 57121 := by decide
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide) hcard
          hprime hW_le small_v5_16_ge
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
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * (5 ^ 16) *
              ∏ p ∈ W_exp2_list.toFinset, minPrimePower true p := prod_W_v5_16
        _ ≤ minPrimePower true 3 * (5 ^ 16) *
              ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := h_split_v5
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
    119713742078038346977614370919309 * 3 ^ 350 *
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
