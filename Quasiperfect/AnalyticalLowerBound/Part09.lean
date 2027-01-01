import Quasiperfect.AnalyticalLowerBound.Part08

/-!
# Analytical Lower Bound — Part 9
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

/-- Subcase 1a-ii: every quasiperfect number divisible by `3`, `5`, and `23` with
    `25515 ≤ τ(N)` and `24 ≤ Ω(N)` satisfies `2875229984422060080513468613367977 ≤ N`
    (`> 2.8752 × 10^33`), coupling `val_3_mod_12`, the `47 ∣ N` and `71 ∣ N` Euler-ceiling splits,
    `ω = 7` vs `ω ≥ 8`, `τ(N) ≥ 25515`, and `Ω(N) ≥ 24`. -/
theorem qpn_lower_bound_div_3_5_23 (h_bounds : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h23 : 23 ∣ N)
    (h_tau : 25515 ≤ N.divisors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k)) :
    2875229984422060080513468613367977 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h23_mem : 23 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hN_ne⟩
  have h_omega : 7 ≤ N.primeFactors.card := by
    have h := qpn_hagis1982_omega_bound_of_cert h_bounds h_qpn
    simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h
    exact h
  have hT_sub : ([3, 5, 23] : List ℕ).toFinset ⊆ N.primeFactors := by
    intro r hr; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> assumption
  have h_gt41 :=
    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23]) (q_max := 41)
      (by decide) (by decide) (by decide) (by decide) hT_sub ceil_1aii_nat
  set S1 := N.primeFactors.erase 3
  set S2 := S1.erase 5
  set S := S2.erase 23
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h23_S2 : 23 ∈ S2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩
  have h_split3523 :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ S, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, mul_assoc, Finset.mul_prod_erase S2 (minPrimePower true) h23_S2,
      Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have h_close_small : ∀ (q qmax : ℕ), q.Prime → q ≠ 3 → q ≠ 5 → q ≠ 23 → q ∣ N →
      2 ≤ qmax → ([3, 5, 23, q] : List ℕ).Nodup →
      (∀ r ∈ ([3, 5, 23, q] : List ℕ), 2 ≤ r) → qmax ∉ ([3, 5, 23, q] : List ℕ) →
      UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([qmax, 3, 5, 23, q]).map (fun r => r - 1)).prod ≤
        UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([qmax, 3, 5, 23, q]).prod →
      2875229984422060080513468613367977 ≤
        minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
          minPrimePower true q * ((qmax + 1) ^ 2) ^ 3 →
      2875229984422060080513468613367977 ≤ N := by
    intro q qmax hq_pr hq3 hq5 hq23 hq hqm2 hnod hge2 hnotmem hceil hnat
    have hq_mem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq, hN_ne⟩
    have hq_S : q ∈ S := Finset.mem_erase.mpr ⟨hq23, Finset.mem_erase.mpr ⟨hq5, Finset.mem_erase.mpr ⟨hq3, hq_mem⟩⟩⟩
    have hTq_sub : ([3, 5, 23, q] : List ℕ).toFinset ⊆ N.primeFactors := by
      intro r hr; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    have h_gtq := prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, q]) (q_max := qmax)
      hnod hge2 hqm2 hnotmem hTq_sub hceil
    set Sq := S.erase q
    have hSq_card : 3 ≤ Sq.card := by
      rw [Finset.card_erase_of_mem hq_S, Finset.card_erase_of_mem h23_S2,
        Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]; omega
    have h_prodq : ((qmax + 1) ^ 2) ^ 3 ≤ ∏ p ∈ Sq, minPrimePower true p := by
      calc ((qmax + 1) ^ 2) ^ 3 ≤ ((qmax + 1) ^ 2) ^ Sq.card := Nat.pow_le_pow_right (by nlinarith) hSq_card
        _ = ∏ _p ∈ Sq, (qmax + 1) ^ 2 := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ Sq, minPrimePower true p := by
            apply Finset.prod_le_prod'; intro p hp
            have h1 := Finset.mem_erase.mp hp; have h2 := Finset.mem_erase.mp h1.2
            have h3' := Finset.mem_erase.mp h2.2; have h4' := Finset.mem_erase.mp h3'.2
            have hgt := h_gtq p h4'.2 (by simp [h1.1, h2.1, h3'.1, h4'.1])
            exact le_trans (Nat.pow_le_pow_left (by omega) 2)
              (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp h4'.2).1.one_le (minPrimeExp_ge_two true p))
    calc 2875229984422060080513468613367977
        ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true q * ((qmax + 1) ^ 2) ^ 3 := hnat
      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
            minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p := Nat.mul_le_mul_left _ h_prodq
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
            Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split3523]
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  by_cases h43 : p43 ∣ N
  · exact h_close_small p43 873 (by decide) (by decide) (by decide) (by decide) h43
      (by decide) (by decide) (by decide) (by decide) ceil_1aii_43_873_nat prod_1aii_43_uncond
  by_cases h47 : 47 ∣ N
  · exact h_close_small 47 315 (by decide) (by decide) (by decide) (by decide) h47
      (by decide) (by decide) (by decide) (by decide) ceil_1aii_47_315_nat prod_1aii_47_uncond
  have hS_prime53 : ∀ p ∈ S, p.Prime ∧ 53 ≤ p ∧ p ∉ ([] : List ℕ) := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp; have h2 := Finset.mem_erase.mp h1.2
    have h3' := Finset.mem_erase.mp h2.2
    have hpr := (Nat.mem_primeFactors.mp h3'.2).1
    have hgt := h_gt41 p h3'.2 (by simp [h1.1, h2.1, h3'.1])
    have hp_ne43 : p ≠ p43 := fun heq => h43 (heq ▸ (Nat.mem_primeFactors.mp h3'.2).2.1)
    have hp_ne47 : p ≠ 47 := fun heq => h47 (heq ▸ (Nat.mem_primeFactors.mp h3'.2).2.1)
    have h53 : 53 ≤ p := by
      by_contra hlt; have hlt' : p < 53 := Nat.lt_of_not_ge hlt
      interval_cases p <;> first | exact absurd hpr (by decide) | exact hp_ne43 rfl | exact hp_ne47 rfl
    exact ⟨hpr, h53, by simp⟩
  have h_gt89_of_71 : 71 ∣ N → ∀ p ∈ N.primeFactors, p ∉ ([3, 5, 23, 71] : List ℕ).toFinset → 89 < p := by
    intro h71
    have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
    have hT71_sub : ([3, 5, 23, 71] : List ℕ).toFinset ⊆ N.primeFactors := by
      intro r hr; simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    exact prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 71]) (q_max := 89)
      (by decide) (by decide) (by decide) (by decide) hT71_sub ceil_1aii_71_89_nat
  have h_euler_S : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (221012 : ℚ) / 215625 := by
    have h_all := euler_prod_lt_ceil_div_3 h_qpn h3
    have h_split_e : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((23 : ℚ) / 22) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
      have ha := Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h23_S2
      have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
      have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
      rw [← ha] at hb; rw [← hb] at hc; dsimp only at hc; simp only [Nat.cast_ofNat] at hc
      rw [← hc]; ring
    rw [h_split_e] at h_all; linarith
  have h_v3_12_close : 12 ≤ N.factorization 3 → 2875229984422060080513468613367977 ≤ N := by
    intro hv3_ge12
    have h_split_v3 :
        (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
          ∏ p ∈ S, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
      calc (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p
          = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true 23 *
              ∏ p ∈ S, minPrimePower true p)) := by simp only [mul_assoc]
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
            rw [Finset.mul_prod_erase S2 (minPrimePower true) h23_S2,
              Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
    by_cases h71 : 71 ∣ N
    · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
      have h71_S : 71 ∈ S :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
      have h_gt89 := h_gt89_of_71 h71
      set S71 := S.erase 71
      have hcard : ([167, 239, 311] : List ℕ).toFinset.card ≤ S71.card := by
        rw [show ([167, 239, 311] : List ℕ).toFinset.card = 3 by decide,
          Finset.card_erase_of_mem h71_S, Finset.card_erase_of_mem h23_S2,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]; omega
      have hprime : ∀ p ∈ S71, p.Prime ∧ 90 ≤ p ∧ p ∉ ([] : List ℕ) := by
        intro p hp
        have h1 := Finset.mem_erase.mp hp; have h2 := Finset.mem_erase.mp h1.2
        have h3' := Finset.mem_erase.mp h2.2; have h4' := Finset.mem_erase.mp h3'.2
        have := h_gt89 p h4'.2 (by simp [h1.1, h2.1, h3'.1, h4'.1])
        exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp⟩
      have h_euler_S71 : ∏ p ∈ S71, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (3094168 : ℚ) / 3061875 := by
        have hs := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_S
        dsimp only at hs; simp only [Nat.cast_ofNat] at hs; rw [← hs] at h_euler_S; linarith
      have h_prod_le :
          ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 * minPrimePower true 71) *
            ∏ p ∈ S71, minPrimePower true p ≤ N := by
        rw [mul_assoc ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 23),
          Finset.mul_prod_erase S (minPrimePower true) h71_S, h_split_v3]
        exact prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
      exact upper_euler_bound_of_fixed (P₀ := 431) h_prod_le (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) hcard hprime h_euler_S71
        (by decide) small_1aii_v3_12_71_upper (by decide) bound_1aii_v3_12_71_nat
    · have hcard : W_1aii_list.toFinset.card ≤ S.card := by
        rw [W_1aii_card, Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
          Finset.card_erase_of_mem h3_mem]; omega
      have hprime : ∀ p ∈ S, p.Prime ∧ 53 ≤ p ∧ p ∉ ([71] : List ℕ) := by
        intro p hp
        have ⟨hpr, h53, _⟩ := hS_prime53 p hp
        have hp_dvd := (Nat.mem_primeFactors.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
        exact ⟨hpr, h53, by simp [show p ≠ 71 from fun heq => h71 (heq ▸ hp_dvd)]⟩
      have h_prod_le :
          ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 23) *
            ∏ p ∈ S, minPrimePower true p ≤ N := by
        rw [h_split_v3]; exact prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
      exact upper_euler_bound_of_fixed (P₀ := 544) h_prod_le (by decide) (by decide)
        (by decide) (by decide) (by decide) W_1aii_nodup hcard hprime h_euler_S
        (by decide) small_1aii_v3_12_no71_upper (by decide) bound_1aii_v3_12_no71_nat
  have h_v5_16_close : 16 ≤ N.factorization 5 → 2875229984422060080513468613367977 ≤ N := by
    intro hv5_ge16
    have hcard : W_1aii_v3_12_list.toFinset.card ≤ S.card := by
      rw [W_1aii_v3_12_card, Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
        Finset.card_erase_of_mem h3_mem]; omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
        hcard (fun p hp => let ⟨hpr, h53, hne⟩ := hS_prime53 p hp; ⟨hpr, by omega, hne⟩)
        W_1aii_v3_12_le small_1aii_v3_12
    have h3_e5 : 3 ∈ N.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
    have h23_e53 : 23 ∈ (N.primeFactors.erase 5).erase 3 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩
    have hS_eq : ((N.primeFactors.erase 5).erase 3).erase 23 = S := by
      ext p; simp only [S, S2, S1, Finset.mem_erase]; tauto
    calc 2875229984422060080513468613367977
        ≤ (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
            ∏ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p := prod_1aii_v5_16_hi
      _ ≤ (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
            ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
      _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
          rw [← hS_eq]; simp only [mul_assoc]
          rw [Finset.mul_prod_erase ((N.primeFactors.erase 5).erase 3) (minPrimePower true) h23_e53,
            Finset.mul_prod_erase (N.primeFactors.erase 5) (minPrimePower true) h3_e5]
      _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h5_mem hv5_ge16
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · by_cases hv5_6 : N.factorization 5 = 6
    · by_cases hom8 : 8 ≤ N.primeFactors.card
      · by_cases h71 : 71 ∣ N
        · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
          have h71_S : 71 ∈ S :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
          have h_gt89 := h_gt89_of_71 h71
          set S71 := S.erase 71
          have hcard : ([167, 239, 311, 353] : List ℕ).toFinset.card ≤ S71.card := by
            rw [show ([167, 239, 311, 353] : List ℕ).toFinset.card = 4 by decide,
              Finset.card_erase_of_mem h71_S, Finset.card_erase_of_mem h23_S2,
              Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]; omega
          have hpr : ∀ p ∈ S71, p.Prime ∧ 90 ≤ p ∧ p ∉ ([] : List ℕ) := by
            intro p hp
            have h1 := Finset.mem_erase.mp hp; have h2 := Finset.mem_erase.mp h1.2
            have h3' := Finset.mem_erase.mp h2.2; have h4' := Finset.mem_erase.mp h3'.2
            have := h_gt89 p h4'.2 (by simp [h1.1, h2.1, h3'.1, h4'.1])
            exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp⟩
          have h_sub := prod_minPrimePower_ge_of_cutoff_excl (P₀ := 354) (by decide) (by decide) (by decide)
            hcard hpr (by decide : ∀ p ∈ ([167, 239, 311, 353] : List ℕ).toFinset, minPrimePower true p ≤ 124609)
            small_1aii_om8_71
          calc 2875229984422060080513468613367977
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  minPrimePower true 71 * ∏ p ∈ ([167, 239, 311, 353] : List ℕ).toFinset, minPrimePower true p := prod_1aii_om8_71
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  minPrimePower true 71 * ∏ p ∈ S71, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
                  Finset.mul_prod_erase S (minPrimePower true) h71_S, h_split3523]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · have hcard : ([89, 167, 239, 311, 353] : List ℕ).toFinset.card ≤ S.card := by
            rw [show ([89, 167, 239, 311, 353] : List ℕ).toFinset.card = 5 by decide,
              Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
              Finset.card_erase_of_mem h3_mem]; omega
          have hpr : ∀ p ∈ S, p.Prime ∧ 53 ≤ p ∧ p ∉ ([71] : List ℕ) := by
            intro p hp
            have ⟨hpr, h53, _⟩ := hS_prime53 p hp
            have hp_dvd := (Nat.mem_primeFactors.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
            exact ⟨hpr, h53, by simp [show p ≠ 71 from fun heq => h71 (heq ▸ hp_dvd)]⟩
          have h_sub := prod_minPrimePower_ge_of_cutoff_excl (P₀ := 354) (by decide) (by decide) (by decide)
            hcard hpr (by decide : ∀ p ∈ ([89, 167, 239, 311, 353] : List ℕ).toFinset, minPrimePower true p ≤ 124609)
            small_1aii_om8_no71
          calc 2875229984422060080513468613367977
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  ∏ p ∈ ([89, 167, 239, 311, 353] : List ℕ).toFinset, minPrimePower true p := prod_1aii_om8_no71
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split3523
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · exact qpn_lower_bound_div_3_5_23_omega7 h_qpn h3 h5 h23 h_tau h_bigOmega hv3_4 hv5_6 h_omega hom8 hS_prime53
    · exact h_v5_16_close (val_5_ne_6_imp_ge_16 h_qpn h5_mem hv5_6)
  · exact h_v3_12_close hv3_ge12

/-! #### Subcase 1a-iii: `3 ∣ N`, `5 ∣ N`, `17 ∤ N`, `23 ∤ N` (`N ≥ 119713742078038346977614370919309`) -/

section WithFloorTable
set_option linter.unusedSectionVars false
variable [FloorTableValid]

lemma ceil_1aiii_13_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([13, 3, 5]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([13, 3, 5]).prod := by
  decide

lemma ceil_1aiii_31_41_83_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([83, 3, 5, 31, 41]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([83, 3, 5, 31, 41]).prod := by
  decide

lemma ceil_1aiii_43_41_47_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([47, 3, 5, 41, p43]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([47, 3, 5, 41, p43]).prod := by
  decide

lemma ceil_no67_59_41_71_89_167_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM *
        (([167, 3, 5, 41, 59, 71, 89]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([167, 3, 5, 41, 59, 71, 89]).prod := by
  decide

def W_3_71_list : List ℕ := [71, 89, 167]

lemma W_3_71_nodup : W_3_71_list.Nodup := by decide

lemma W_3_71_card : W_3_71_list.toFinset.card = 3 := by decide

lemma W_3_71_le : ∀ p ∈ W_3_71_list.toFinset, minPrimePower true p ≤ 27889 := by decide

def W_3_89_list : List ℕ := [89, 167, 239]

lemma W_3_89_nodup : W_3_89_list.Nodup := by decide

lemma W_3_89_card : W_3_89_list.toFinset.card = 3 := by decide

lemma W_3_89_le : ∀ p ∈ W_3_89_list.toFinset, minPrimePower true p ≤ 57121 := by decide

def W_3_167_list : List ℕ := [167, 239, 311]

lemma W_3_167_card : W_3_167_list.toFinset.card = 3 := by decide

lemma W_3_167_le : ∀ p ∈ W_3_167_list.toFinset, minPrimePower true p ≤ 96721 := by decide

def W_2_167_list : List ℕ := [167, 239]

lemma W_2_167_card : W_2_167_list.toFinset.card = 2 := by decide

lemma W_2_167_le : ∀ p ∈ W_2_167_list.toFinset, minPrimePower true p ≤ 57121 := by decide

def W_2_239_list : List ℕ := [239, 311]

lemma W_2_239_card : W_2_239_list.toFinset.card = 2 := by decide

lemma W_2_239_le : ∀ p ∈ W_2_239_list.toFinset, minPrimePower true p ≤ 96721 := by decide

def W_3_41_list : List ℕ := [41, 71, 89]

lemma W_3_41_card : W_3_41_list.toFinset.card = 3 := by decide

lemma W_3_41_le : ∀ p ∈ W_3_41_list.toFinset, minPrimePower true p ≤ 7921 := by decide

lemma small_3_41_ge : checkSmallBelow true 19 7921 W_3_41_list 90 = true := by decide

def W_4_no41_list : List ℕ := [71, 89, 167, 239]

lemma W_4_no41_nodup : W_4_no41_list.Nodup := by decide

lemma W_4_no41_card : W_4_no41_list.toFinset.card = 4 := by decide

lemma W_4_no41_le : ∀ p ∈ W_4_no41_list.toFinset, minPrimePower true p ≤ 57121 := by decide

def W_4_89_list : List ℕ := [89, 167, 239, 311]

lemma W_4_89_card : W_4_89_list.toFinset.card = 4 := by decide

lemma W_4_89_le : ∀ p ∈ W_4_89_list.toFinset, minPrimePower true p ≤ 96721 := by decide

def W_5_no41_list : List ℕ := [71, 89, 167, 239, 311]

lemma W_5_no41_card : W_5_no41_list.toFinset.card = 5 := by decide

lemma W_5_no41_le : ∀ p ∈ W_5_no41_list.toFinset, minPrimePower true p ≤ 96721 := by decide

def W_om8_list : List ℕ := [41, 71, 89, 167, 239, 311]

lemma W_om8_card : W_om8_list.toFinset.card = 6 := by decide

lemma W_om8_le : ∀ p ∈ W_om8_list.toFinset, minPrimePower true p ≤ 96721 := by decide

def W_43_list : List ℕ := [41, 71, 89, 167]

lemma W_43_card : W_43_list.toFinset.card = 4 := by decide

lemma W_43_le : ∀ p ∈ W_43_list.toFinset, minPrimePower true p ≤ 27889 := by decide

lemma small_43_ge : checkSmallBelow true 19 27889 W_43_list 168 = true := by decide

def W_exp2_list : List ℕ := [41, 71, 89, 167, 239]

lemma W_exp2_le : ∀ p ∈ W_exp2_list.toFinset, minPrimePower true p ≤ 57121 := by decide

def W_31_41_list : List ℕ := [239, 311, 353]

lemma W_31_41_nodup : W_31_41_list.Nodup := by decide

lemma W_31_41_card : W_31_41_list.toFinset.card = 3 := by decide

lemma W_31_41_winner_le :
    checkUpperWinnerLe true 500 514720 W_31_41_list = true := by decide

lemma small_31_41_upper :
    checkUpperLagrangianBelow true 89 500 514720 W_31_41_list [] 354 = true := by decide

lemma cutoff_31_41_upper : 514720 * (354 - 1) ^ 500 ≤ 354 ^ 2 * 354 ^ 500 := by decide

lemma bound_31_41_nat :
    647000000000000000000000000000000 * 160736 ^ 500 *
      (W_31_41_list.map (fun p => (p - 1) ^ 500)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
      minPrimePower true 41) * 158875 ^ 500 *
      (W_31_41_list.map (fun p => minPrimePower true p * p ^ 500)).prod := by decide

lemma small_31_no41_ge :
    checkSmallBelowExcl true 19 57121 W_4_no41_list [23, 31, 41] 240 = true := by decide

lemma prod_W_31_no41_v3_12 :
    2875229984422060080513468613367977 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide

lemma small_31_no41_om8_ge :
    checkSmallBelowExcl true 19 96721 W_5_no41_list [23, 31, 41] 312 = true := by decide

lemma prod_W_31_no41_om8 :
    2875229984422060080513468613367977 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := by decide

lemma small_31_no41_no71_ge :
    checkSmallBelowExcl true 19 96721 W_4_89_list [23, 31, 41, 71] 312 = true := by decide

lemma prod_W_31_no41_no71 :
    247792000000000000000000000000000 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ W_4_89_list.toFinset, minPrimePower true p := by decide

lemma small_31_no41_71_no89_ge :
    checkSmallBelowExcl true 19 96721 W_3_167_list [23, 31, 41, 71, 89] 312 = true := by decide

lemma prod_W_31_no41_71_no89 :
    247792000000000000000000000000000 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        minPrimePower true 71 * ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := by decide

lemma small_31_no41_71_89_no167_ge :
    checkSmallBelowExcl true 19 96721 W_2_239_list [23, 31, 41, 71, 89, 167] 312 = true := by decide

lemma prod_W_31_no41_71_89_no167 :
    247792000000000000000000000000000 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        minPrimePower true 71 * minPrimePower true 89 *
        ∏ p ∈ W_2_239_list.toFinset, minPrimePower true p := by decide

lemma small_31_no41_71_89_167_ge43_4 :
    checkSmallBelowExcl true 19 (p43 ^ 4) [] [23, 31, 41, 71, 89, 167] 229 = true := by decide

lemma small_v5_16_ge :
    checkSmallBelowExcl true 19 57121 W_exp2_list [23, 31] 240 = true := by decide

lemma prod_W_v5_16 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * (5 ^ 16) *
        ∏ p ∈ W_exp2_list.toFinset, minPrimePower true p := by decide

lemma small_43_41_ge3 :
    checkSmallBelowExcl true 19 27889 W_3_71_list [23, 31, 41, p43] 168 = true := by decide

lemma W_43_41_v3_12_winner_le :
    checkUpperWinnerLe true 300 234953 W_3_89_list = true := by decide

lemma small_43_41_v3_12_upper :
    checkUpperLagrangianBelow true 53 300 234953 W_3_89_list [] 288 = true := by decide

lemma cutoff_43_41_v3_12_upper : 234953 * (288 - 1) ^ 300 ≤ 288 ^ 2 * 288 ^ 300 := by decide

lemma bound_43_41_v3_12_nat :
    119713742078038346977614370919309 * 1125152 ^ 300 *
      (W_3_89_list.map (fun p => (p - 1) ^ 300)).prod ≤
    ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 *
      minPrimePower true p43) * 1101875 ^ 300 *
      (W_3_89_list.map (fun p => minPrimePower true p * p ^ 300)).prod := by decide

lemma small_43_no41_ge :
    checkSmallBelowExcl true 19 57121 W_4_no41_list [23, 31, 41, p43] 240 = true := by decide

lemma prod_W_43_41_om8 :
    119713742078038346977614370919309 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide

lemma small_43_41_no71_no89_ge :
    checkSmallBelowExcl true 19 96721 W_3_167_list [23, 31, 41, p43, 71, 89] 312 = true := by
  decide

lemma prod_W_43_41_no71_no89 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := by decide

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
