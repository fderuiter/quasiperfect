import Quasiperfect.AnalyticalLowerBound.Part23

/-!
# Analytical Lower Bound — Part 24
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

/-- Subcase 1b: every quasiperfect number with `3 ∣ N` and `5 ∤ N` satisfies
    `1002761148768862109645658188039841 ≤ N` (`> 1.00276 × 10^33`), splitting on
    `7, 13, 17, 23, 31, 43`, `val_3_mod_12`, `val_7_eq_4_or_ge_8`, and `41, 71, 89`, combining
    `qpn_div_3_not_div_5_omega_ge_8` (`ω(N) ≥ 8`), `qpn_tau_ge_30375_div_3_not_div_5`,
    `qpn_bigOmega_ge_24_div_3_not_div_5`, `exists_prime_dvd_ge_103`, `qpn_two_lt_euler_prod`,
    and `qpn_totient_bound_div_3`. -/
theorem qpn_lower_bound_div_3_not_div_5_of_omega
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) (h_omega : 8 ≤ N.primeFactors.card)
    (h_tau : 30375 ≤ N.divisors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k))
    (h_lpf103 : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 103 ≤ p) :
    1002761148768862109645658188039841 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  set S := N.primeFactors.erase 3
  have hS_card7 : 7 ≤ S.card := by
    rw [Finset.card_erase_of_mem h3_mem]
    omega
  have hS_prime7 : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hmem.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp hmem.2).2.1
    have hp_odd := qpn_prime_odd h_qpn hmem.2
    have hp_ne3 : p ≠ 3 := hmem.1
    have hp_ne5 : p ≠ 5 := fun heq => h5 (heq ▸ hp_dvd)
    have hp_two : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  have h_split3 :
      minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p :=
    Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem
  have h_euler_S :
      ((4 : ℚ) / (3 : ℚ)) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_euler := qpn_two_lt_euler_prod h_qpn
    have h_split :
        ((3 : ℚ) / ((3 : ℚ) - 1)) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
          ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
      Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
    rw [← h_split] at h_euler
    linarith
  by_cases h7 : 7 ∣ N
  · have h7_mem : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hN_ne⟩
    have h7_S : 7 ∈ S := Finset.mem_erase.mpr ⟨by decide, h7_mem⟩
    set S7 := S.erase 7
    have hS7_card6 : 6 ≤ S7.card := by
      rw [Finset.card_erase_of_mem h7_S]
      omega
    have hS7_prime11 : ∀ p ∈ S7, p.Prime ∧ 11 ≤ p := by
      intro p hp
      have h1 := Finset.mem_erase.mp hp
      have ⟨hpr, h7p⟩ := hS_prime7 p h1.2
      have hne7 : p ≠ 7 := h1.1
      have h11 : 11 ≤ p := by
        by_contra hlt
        have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
        rcases hcases with rfl | rfl | rfl <;> exact absurd hpr (by decide)
      exact ⟨hpr, h11⟩
    have h_split37 :
        (minPrimePower true 3 * minPrimePower true 7) * ∏ p ∈ S7, minPrimePower true p =
          ∏ p ∈ N.primeFactors, minPrimePower true p := by
      rw [mul_assoc, Finset.mul_prod_erase S (minPrimePower true) h7_S, h_split3]
    by_cases h17 : 17 ∣ N
    · have h17_mem : 17 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hN_ne⟩
      have h17_S7 : 17 ∈ S7 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
      set S17 := S7.erase 17
      have hT3717_sub : ([3, 7, 17] : List ℕ).toFinset ⊆ N.primeFactors := by
        intro r hr
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact h3_mem
        · exact h7_mem
        · exact h17_mem
      have h_gt13 :=
        prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 17]) (q_max := 13)
          (by decide) (by decide) (by decide) (by decide) hT3717_sub ceil_1b_7_17_13_nat
      have hS17_prime19 : ∀ p ∈ S17, p.Prime ∧ 19 ≤ p := by
        intro p hp
        have ha := Finset.mem_erase.mp hp
        have hb := Finset.mem_erase.mp ha.2
        have hc := Finset.mem_erase.mp hb.2
        have hnotT : p ∉ ([3, 7, 17] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1]
        have hgt := h_gt13 p hc.2 hnotT
        have hpr := (Nat.mem_primeFactors.mp hc.2).1
        have h19 : 19 ≤ p := by
          by_contra hlt
          have hcases : p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 18 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hpr (by decide)
        exact ⟨hpr, h19⟩
      have h_split3717 :
          (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17) *
            ∏ p ∈ S17, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7),
          Finset.mul_prod_erase S7 (minPrimePower true) h17_S7, h_split37]
      by_cases h23 : 23 ∣ N
      · exact qpn_lower_bound_div_3_not_div_5_div_7_17_23 h_qpn h3 h_omega h_bigOmega h7 h17 h23 hS17_prime19
      · by_cases h31 : 31 ∣ N
        · have h31_mem : 31 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31, hN_ne⟩
          have h31_S17 : 31 ∈ S17 :=
            Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h31_mem⟩⟩⟩
          set S31 := S17.erase 31
          have hT31_sub : ([3, 7, 17, 31] : List ℕ).toFinset ⊆ N.primeFactors := by
            intro r hr
            simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · exact h3_mem
            · exact h7_mem
            · exact h17_mem
            · exact h31_mem
          have h_gt19 :=
            prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 17, 31]) (q_max := 19)
              (by decide) (by decide) (by decide) (by decide) hT31_sub ceil_1b_7_17_31_19_nat
          have hcard : W_43_list.toFinset.card ≤ S31.card := by
            rw [W_43_card, Finset.card_erase_of_mem h31_S17, Finset.card_erase_of_mem h17_S7]
            omega
          have hprime : ∀ p ∈ S31, p.Prime ∧ 20 ≤ p ∧ p ∉ ([23, 31] : List ℕ) := by
            intro p hp
            have ha := Finset.mem_erase.mp hp
            have hb := Finset.mem_erase.mp ha.2
            have hc := Finset.mem_erase.mp hb.2
            have hd := Finset.mem_erase.mp hc.2
            have hnotT : p ∉ ([3, 7, 17, 31] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1, hd.1]
            have hgt := h_gt19 p hd.2 hnotT
            have hp_dvd := (Nat.mem_primeFactors.mp hd.2).2.1
            have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
            exact ⟨(Nat.mem_primeFactors.mp hd.2).1, by omega, by simp [hne23, ha.1]⟩
          have h_euler_rem :
              ∏ p ∈ S31, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (482208 : ℚ) / 461125 := by
            have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
            have ha := Finset.mul_prod_erase S17 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h31_S17
            have hb := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
            have hc := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
            have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
            rw [← ha] at hb
            rw [← hb] at hc
            rw [← hc] at hd
            dsimp only at hd
            rw [← hd] at h_lt
            simp only [Nat.cast_ofNat] at h_lt
            linarith
          have h_prod_le :
              (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true 31) * ∏ p ∈ S31, minPrimePower true p ≤ N := by
            calc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                    minPrimePower true 31) * ∏ p ∈ S31, minPrimePower true p
                = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                  rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17),
                    Finset.mul_prod_erase S17 (minPrimePower true) h31_S17, h_split3717]
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
          by_cases h41 : 41 ∣ N
          · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
            have h41_S31 : 41 ∈ S31 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
              ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩⟩
            set S41 := S31.erase 41
            have hS41_card : ([167, 239, 311] : List ℕ).toFinset.card ≤ S41.card := by
              rw [show ([167, 239, 311] : List ℕ).toFinset.card = 3 by decide,
                Finset.card_erase_of_mem h41_S31, Finset.card_erase_of_mem h31_S17,
                Finset.card_erase_of_mem h17_S7]
              omega
            have h_euler_41 :
                ∏ p ∈ S41, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (3857664 : ℚ) / 3781225 := by
              have ha := Finset.mul_prod_erase S31 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S31
              dsimp only at ha; rw [← ha] at h_euler_rem; simp only [Nat.cast_ofNat] at h_euler_rem
              linarith
            have hprime41 : ∀ p ∈ S41, p.Prime ∧ 51 ≤ p ∧ p ∉ ([] : List ℕ) := by
              intro p hp
              have hpr := (hprime p (Finset.mem_erase.mp hp).2).1
              have hp_le : (p : ℚ) / ((p : ℚ) - 1) ≤ ∏ t ∈ S41, ((t : ℚ) / ((t : ℚ) - 1)) := by
                rw [← Finset.mul_prod_erase S41 (fun t => (t : ℚ) / ((t : ℚ) - 1)) hp]
                have h1 : (1 : ℚ) ≤ ∏ t ∈ S41.erase p, ((t : ℚ) / ((t : ℚ) - 1)) :=
                  Finset.one_le_prod (fun t ht => by
                    have ht2 : (2 : ℚ) ≤ (t : ℚ) := by
                      exact_mod_cast (hprime t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1.two_le
                    rw [one_le_div (by linarith)]; linarith)
                have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpr.two_le
                have hp_nn : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
                nlinarith
              have hle := le_trans hp_le h_euler_41
              have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpr.two_le
              rw [div_le_iff₀ (by linarith)] at hle; norm_num at hle
              have h50 : (50 : ℚ) < (p : ℚ) := by linarith
              have : 50 < p := by exact_mod_cast h50
              exact ⟨hpr, by omega, by simp⟩
            have h_prod_41 :
                (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 31 * minPrimePower true 41) *
                  ∏ p ∈ S41, minPrimePower true p ≤ N := by
              rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true 31), Finset.mul_prod_erase S31 (minPrimePower true) h41_S31]
              exact h_prod_le
            exact upper_euler_bound_of_fixed (P₀ := 520) h_prod_41 (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) hS41_card hprime41 h_euler_41
              (by decide : checkUpperWinnerLe true 310 262493 [167, 239, 311] = true)
              (by decide : checkUpperLagrangianBelow true 51 310 262493 [167, 239, 311] [] 520 = true)
              (by decide : 262493 * (520 - 1) ^ 310 ≤ 520 ^ 2 * 520 ^ 310)
              (by decide : 1002761148768862109645658188039841 * 3857664 ^ 310 *
                (([167, 239, 311] : List ℕ).map (fun p => (p - 1) ^ 310)).prod ≤
                (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 31 * minPrimePower true 41) * 3781225 ^ 310 *
                (([167, 239, 311] : List ℕ).map (fun p => minPrimePower true p * p ^ 310)).prod)
          · have hcard_no41 : W_4_no41_list.toFinset.card ≤ S31.card := by
              rw [W_4_no41_card, Finset.card_erase_of_mem h31_S17, Finset.card_erase_of_mem h17_S7]
              omega
            have hprime_no41 : ∀ p ∈ S31, p.Prime ∧ 20 ≤ p ∧ p ∉ ([23, 31, 41] : List ℕ) := by
              intro p hp
              have ⟨hpr, h20, hnot⟩ := hprime p hp
              have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2).2.1
              have hne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h20, hnot.1, hnot.2, hne41⟩
            have h_sub := prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 239 ^ 2)
              (P₀ := 240) (by decide) (by decide) (by decide) hcard_no41 hprime_no41
              (by decide) (by decide)
            calc 1002761148768862109645658188039841
                ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                    minPrimePower true 31) *
                    ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide
              _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                    minPrimePower true 31) * ∏ p ∈ S31, minPrimePower true p :=
                  Nat.mul_le_mul_left _ h_sub
              _ ≤ N := h_prod_le
        · by_cases h43 : p43 ∣ N
          · exact subcase_1b_7_17_43 h_qpn h3 h23 h31 h43 h3_mem h7_mem h17_mem h_omega
              h_bigOmega hS17_prime19 h_lpf103
          · have hprime : ∀ p ∈ S17, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43] : List ℕ) := by
              intro p hp
              have ⟨hpr, h19⟩ := hS17_prime19 p hp
              have hp_dvd :=
                (Nat.mem_primeFactors.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
              have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
              have hne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
              have hne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
              exact ⟨hpr, h19, by simp [hne23, hne31, hne43]⟩
            rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
            · exact subcase_1b_7_17_rem_v3_4 h_qpn h3 h23 h31 h43 h3_mem h7_mem h17_mem
                hv3_4 h_omega h_tau h_bigOmega hS17_prime19
            · have hcard : W_exp2_list.toFinset.card ≤ S17.card := by
                rw [W_exp2_card, Finset.card_erase_of_mem h17_S7]
                omega
              have h_euler_rem :
                  ((128 : ℚ) / 119) ≤ ∏ p ∈ S17, ((p : ℚ) / ((p : ℚ) - 1)) := by
                have h_euler := qpn_two_lt_euler_prod h_qpn
                have ha := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
                have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
                have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
                rw [← ha] at hb
                rw [← hb] at hc
                dsimp only at hc
                rw [← hc] at h_euler
                simp only [Nat.cast_ofNat] at h_euler
                linarith
              have h_prod_le :
                  ((3 ^ 12) * minPrimePower true 7 * minPrimePower true 17) *
                    ∏ p ∈ S17, minPrimePower true p ≤ N := by
                calc ((3 ^ 12) * minPrimePower true 7 * minPrimePower true 17) *
                        ∏ p ∈ S17, minPrimePower true p
                    = (3 ^ 12) * (minPrimePower true 7 * (minPrimePower true 17 *
                        ∏ p ∈ S17, minPrimePower true p)) := by ring
                  _ = (3 ^ 12) * ∏ p ∈ S, minPrimePower true p := by
                      rw [Finset.mul_prod_erase S7 (minPrimePower true) h17_S7,
                        Finset.mul_prod_erase S (minPrimePower true) h7_S]
                  _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
              exact lower_euler_bound_of_fixed (P₀ := 240) h_prod_le (by decide) (by decide)
                (by decide) (by decide) W_exp2_nodup hcard hprime h_euler_rem
                W_1b_7_17_rem_winner_le small_1b_7_17_rem_lag cutoff_1b_7_17_rem_lag
                bound_1b_7_17_rem_v3_12_nat
    · by_cases h13 : 13 ∣ N
      · have h13_mem : 13 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hN_ne⟩
        have h13_S7 : 13 ∈ S7 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h13_mem⟩⟩
        set S13 := S7.erase 13
        have hT13_sub : ([3, 7, 13] : List ℕ).toFinset ⊆ N.primeFactors := by
          intro r hr
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · exact h3_mem
          · exact h7_mem
          · exact h13_mem
        have h_gt17 :=
          prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 13]) (q_max := 17)
            (by decide) (by decide) (by decide) (by decide) hT13_sub ceil_1b_7_13_17_nat
        have hcard : W_1b_7_13_list.toFinset.card ≤ S13.card := by
          rw [W_1b_7_13_card, Finset.card_erase_of_mem h13_S7]; omega
        have hprime : ∀ p ∈ S13, p.Prime ∧ 19 ≤ p ∧ p ∉ ([17] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have hb := Finset.mem_erase.mp ha.2
          have hc := Finset.mem_erase.mp hb.2
          have hnotT : p ∉ ([3, 7, 13] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1]
          have hgt := h_gt17 p hc.2 hnotT
          have hpr := (Nat.mem_primeFactors.mp hc.2).1
          have hodd := qpn_prime_odd h_qpn hc.2
          exact ⟨hpr, by omega, by simp [show p ≠ 17 by omega]⟩
        have h_euler_rem :
            ∏ p ∈ S13, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (60276 : ℚ) / 56875 := by
          have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
          have ha := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h13_S7
          have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
          have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
          rw [← ha] at hb
          rw [← hb] at hc
          dsimp only at hc
          rw [← hc] at h_lt
          simp only [Nat.cast_ofNat] at h_lt
          linarith
        exact subcase_1b_7_13_no17 h_qpn h3 h3_mem h7_mem h13_mem h_omega hprime h_euler_rem
      · have hcard : W_1b_7_no13_no17_list.toFinset.card ≤ S7.card := by
          rw [W_1b_7_no13_no17_card]
          exact hS7_card6
        have hprime : ∀ p ∈ S7, p.Prime ∧ 11 ≤ p ∧ p ∉ ([13, 17] : List ℕ) := by
          intro p hp
          have ⟨hpr, h11⟩ := hS7_prime11 p hp
          have hp_dvd :=
            (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
          have hne13 : p ≠ 13 := fun heq => h13 (heq ▸ hp_dvd)
          have hne17 : p ≠ 17 := fun heq => h17 (heq ▸ hp_dvd)
          exact ⟨hpr, h11, by simp [hne13, hne17]⟩
        have h_euler_S7 : ((8 : ℚ) / 7) ≤ ∏ p ∈ S7, ((p : ℚ) / ((p : ℚ) - 1)) := by
          have h_split :
              ((7 : ℚ) / (7 - 1)) * ∏ p ∈ S7, ((p : ℚ) / ((p : ℚ) - 1)) =
                ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) :=
            Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
          rw [← h_split] at h_euler_S
          linarith
        have h_prod_le :
            (minPrimePower true 3 * minPrimePower true 7) * ∏ p ∈ S7, minPrimePower true p ≤ N := by
          rw [h_split37]
          exact prod_minPrimePower_le h_qpn true (fun _ => h3)
        exact lower_euler_bound_of_fixed (P₀ := 168) h_prod_le (by decide) (by decide)
          (by decide) (by decide) W_1b_7_no13_no17_nodup hcard hprime h_euler_S7
          W_1b_7_no13_no17_winner_le small_1b_7_no13_no17_lag cutoff_1b_7_no13_no17_lag
          bound_1b_7_no13_no17_nat
  · have hcard : W_1b_no7_list.toFinset.card ≤ S.card := by
      rw [W_1b_no7_card]
      exact hS_card7
    have hprime : ∀ p ∈ S, p.Prime ∧ 11 ≤ p ∧ p ∉ ([] : List ℕ) := by
      intro p hp
      have ⟨hpr, h7p⟩ := hS_prime7 p hp
      have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).2.1
      have hne7 : p ≠ 7 := fun heq => h7 (heq ▸ hp_dvd)
      have h11 : 11 ≤ p := by
        by_contra hlt
        have hcases : p = 8 ∨ p = 9 ∨ p = 10 := by omega
        rcases hcases with rfl | rfl | rfl <;> exact absurd hpr (by decide)
      exact ⟨hpr, h11, by simp⟩
    have h_prod_le : minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p ≤ N := by
      rw [h_split3]
      exact prod_minPrimePower_le h_qpn true (fun _ => h3)
    exact lower_euler_bound_of_fixed (P₀ := 90) h_prod_le (by decide) (by decide)
      (by decide) (by decide) W_1b_no7_nodup hcard hprime h_euler_S
      W_1b_no7_winner_le small_1b_no7_lag cutoff_1b_no7_lag bound_1b_no7_nat

/-! ### Branch 2: `3 ∤ N` and `5 ∣ N` (`E(N) > 2`, `ω(N) ≥ 10`, `P^+(N) ≥ 103`, `P_2^+(N) ≥ 71`, `N ≥ 5.279 × 10^43`) -/

/-- Seven Lagrangian-optimal prime factors other than `5` when `gcd(N, 3) = 1`, `5 ∣ N`,
    and `ω(N) ≥ 10` at multiplier `a = 368` and threshold `M = 27`:
    `[7, 11, 13, 17, 23, 31, 41]`. -/
def W_div5_sub1_list : List ℕ := [7, 11, 13, 17, 23, 31, 41]

/-- Nine-prime Branch 2 witness set coupling `W_div5_sub1_list` with the two largest prime
    factor witnesses `p_2 ≥ 71` and `q ≥ 103`. -/
def W_div5_list : List ℕ := [7, 11, 13, 17, 23, 31, 41, 71, 103]

lemma W_div5_sub1_nodup : W_div5_sub1_list.Nodup := by decide

lemma W_div5_sub1_card : W_div5_sub1_list.toFinset.card = 7 := by decide

lemma W_div5_nodup : W_div5_list.Nodup := by decide

lemma W_div5_sub1_winner_le : checkWinnerLe false 368 27 W_div5_sub1_list = true := by decide

lemma small_div5_sub1_lag :
    checkLagrangianBelow false 7 368 27 W_div5_sub1_list 71 = true := by
  decide

lemma cutoff_div5_sub1_lag : 27 * 71 ^ 368 ≤ 71 ^ 2 * (71 - 1) ^ 368 := by decide

lemma bound_div5_nat :
    52793773194670210165164823551526804746745958 * 5 ^ 368 *
      (W_div5_list.map (fun p => p ^ 368)).prod ≤
    minPrimePower false 5 * 8 ^ 368 *
      (W_div5_list.map (fun p => minPrimePower false p * (p - 1) ^ 368)).prod := by
  decide

end UALBF.QPN.AnalyticalLowerBound
