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
    `119713742078038346977614370919309 ≤ N` (`> 1.1971 × 10^32`), splitting on
    `7, 13, 17, 23, 31, 43`, `val_3_mod_12`, `val_7_eq_4_or_ge_8`, and `41, 71, 89`, combining
    `qpn_div_3_not_div_5_omega_ge_8` (`ω(N) ≥ 8`), `qpn_tau_ge_30375_div_3_not_div_5`,
    `qpn_bigOmega_ge_24_div_3_not_div_5`, `qpn_two_lt_euler_prod`,
    and `qpn_totient_bound_div_3`. -/
theorem qpn_lower_bound_div_3_not_div_5_of_omega
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) (h_omega : 8 ≤ N.primeFactors.card)
    (_h_tau : 30375 ≤ N.divisors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k)) :
    119713742078038346977614370919309 ≤ N := by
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
          exact upper_euler_bound_of_fixed (P₀ := 232) h_prod_le (by decide) (by decide)
            (by decide) (by decide) (by decide) W_43_nodup hcard hprime h_euler_rem
            W_1b_7_17_31_winner_le small_1b_7_17_31_upper cutoff_1b_7_17_31_upper bound_1b_7_17_31_nat
        · by_cases h43 : p43 ∣ N
          · exact subcase_1b_7_17_43 h_qpn h3 h23 h31 h43 h3_mem h7_mem h17_mem h_omega
              h_bigOmega hS17_prime19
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
            · have hcard : W_1b_rem_v3_4_list.toFinset.card ≤ S17.card := by
                rw [W_1b_rem_v3_4_card, Finset.card_erase_of_mem h17_S7]
                omega
              have h_euler_rem :
                  ((15552 : ℚ) / 14399) ≤ ∏ p ∈ S17, ((p : ℚ) / ((p : ℚ) - 1)) := by
                have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
                have ha := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
                have hb := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
                rw [← ha] at hb
                dsimp only at hb
                rw [← hb] at h_lo
                simp only [Nat.cast_ofNat] at h_lo
                linarith
              have h_prod_le :
                  (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17) *
                    ∏ p ∈ S17, minPrimePower true p ≤ N := by
                rw [h_split3717]
                exact prod_minPrimePower_le h_qpn true (fun _ => h3)
              exact lower_euler_bound_of_fixed (P₀ := 168) h_prod_le (by decide) (by decide)
                (by decide) (by decide) W_1b_rem_v3_4_nodup hcard hprime h_euler_rem
                W_1b_7_17_rem_v3_4_winner_le small_1b_7_17_rem_v3_4_lag
                cutoff_1b_7_17_rem_v3_4_lag bound_1b_7_17_rem_v3_4_nat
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
        have h_prod_le :
            (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13) *
              ∏ p ∈ S13, minPrimePower true p ≤ N := by
          calc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13) *
                  ∏ p ∈ S13, minPrimePower true p
              = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7),
                  Finset.mul_prod_erase S7 (minPrimePower true) h13_S7, h_split37]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        exact upper_euler_bound_of_fixed (P₀ := 272) h_prod_le (by decide) (by decide)
          (by decide) (by decide) (by decide) W_1b_7_13_nodup hcard hprime h_euler_rem
          W_1b_7_13_winner_le small_1b_7_13_upper cutoff_1b_7_13_upper bound_1b_7_13_nat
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

/-! ### Branch 2: `3 ∤ N` and `5 ∣ N` (`E(N) > 2`, `P^+(N) ≥ 101`, `P_2^+(N) ≥ 67`, `N ≥ 9.508 × 10^42`) -/

/-- Six sub-unit Lagrangian-optimal prime factors other than `5` when `gcd(N, 3) = 1` and `5 ∣ N`
    at multiplier `a = 400` and threshold `M = 1`: `[7, 13, 17, 23, 31, 41]`. -/
def W_div5_sub1_list : List ℕ := [7, 13, 17, 23, 31, 41]

/-- Eight-prime Branch 2 witness set coupling `W_div5_sub1_list` with the two largest prime
    factor witnesses `p_2 ≥ 71` (minimizing `g(p)` over `p ≥ 67`) and `q ≥ 103`
    (minimizing `g(q)` over `q ≥ 101`, since `minPrimeExp false 101 = 30`). -/
def W_div5_list : List ℕ := [7, 13, 17, 23, 31, 41, 71, 103]

lemma W_div5_sub1_nodup : W_div5_sub1_list.Nodup := by decide

lemma W_div5_nodup : W_div5_list.Nodup := by decide

lemma W_div5_sub1_winner_le : checkWinnerLe false 400 1 W_div5_sub1_list = true := by decide

lemma small_div5_sub1_lag :
    checkLagrangianBelow false 7 400 1 W_div5_sub1_list 71 = true := by
  decide

lemma cutoff_div5_sub1_lag : 1 * 71 ^ 400 ≤ 71 ^ 2 * (71 - 1) ^ 400 := by decide

lemma p2_71_le_18 : minPrimePower false 71 * (71 - 1) ^ 400 ≤ 18 * 71 ^ 400 := by decide

lemma small_p2_ge_18 : checkLagrangianBelow false 67 400 18 [] 71 = true := by decide

lemma q_103_le_215 :
    minPrimePower false 103 * (103 - 1) ^ 400 ≤ 215 * 103 ^ 400 := by
  decide

lemma q_101_ge_215 :
    215 * 101 ^ 400 ≤ minPrimePower false 101 * (101 - 1) ^ 400 := by
  decide

lemma bound_div5_nat :
    9508200523760651921964618676503453068678419 * 5 ^ 400 *
      (W_div5_list.map (fun p => p ^ 400)).prod ≤
    minPrimePower false 5 * 8 ^ 400 *
      (W_div5_list.map (fun p => minPrimePower false p * (p - 1) ^ 400)).prod := by
  decide

end UALBF.QPN.AnalyticalLowerBound
