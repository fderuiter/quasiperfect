import Quasiperfect.AnalyticalLowerBound.Part07

/-!
# Analytical Lower Bound — Part 8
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

lemma qpn_lower_bound_div_3_5_23_omega7 [FloorTableValid] {N : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h23 : 23 ∣ N)
    (h_tau : 19845 ≤ N.divisors.card)
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (h_omega : 7 ≤ N.primeFactors.card) (hom8 : ¬(8 ≤ N.primeFactors.card))
    (hS_prime : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase 23, p.Prime ∧ 42 ≤ p ∧ p ∉ ([] : List ℕ)) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h23_mem : 23 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hN_ne⟩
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
  have h_omega7 : N.primeFactors.card = 7 := by omega
  have hS_card4 : S.card = 4 := by
    rw [Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
      Finset.card_erase_of_mem h3_mem, h_omega7]
  rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨q, hq_pf, hq_bump⟩ | hall_eq
  · have hq_ge23 : 23 ≤ q := by
      by_cases hq3 : q = 3
      · rw [hq3] at hq_bump
        have : minPrimeExp true 3 = 4 := by decide
        omega
      · by_cases hq5 : q = 5
        · rw [hq5] at hq_bump
          have : minPrimeExp true 5 = 6 := by decide
          omega
        · by_cases hq23 : q = 23
          · omega
          · have hq_S : q ∈ S := Finset.mem_erase.mpr
              ⟨hq23, Finset.mem_erase.mpr ⟨hq5, Finset.mem_erase.mpr ⟨hq3, hq_pf⟩⟩⟩
            have := (hS_prime q hq_S).2.1
            omega
    have h_base_prod :
        1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
      have h_lo_S1 := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
      have h_euler_S1 :
          ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((5 : ℚ) / 4) * ((23 : ℚ) / 22) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
        have ha := Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h23_S2
        have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
        rw [← ha] at hb
        dsimp only at hb
        simp only [Nat.cast_ofNat] at hb
        rw [← hb]
        ring
      rw [h_euler_S1] at h_lo_S1
      have h_hi_S := euler_S_1aii_v3_4_omega7 h_qpn h3 h3_mem h5_mem h23_mem hv3_4 h_omega7 hS_prime
      by_cases h71 : 71 ∣ N
      · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
        have h71_S : 71 ∈ S :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
        have hT71_sub : ([3, 5, 23, 71] : List ℕ).toFinset ⊆ N.primeFactors := by
          intro r hr
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact h3_mem
          · exact h5_mem
          · exact h23_mem
          · exact h71_mem
        have h_gt89 :=
          prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 71]) (q_max := 89)
            (by decide) (by decide) (by decide) (by decide) hT71_sub ceil_1aii_71_89_nat
        set S71 := S.erase 71
        have hS71_card3 : S71.card = 3 := by rw [Finset.card_erase_of_mem h71_S, hS_card4]
        have h_split71 :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * ∏ p ∈ S71, minPrimePower true p =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
            Finset.mul_prod_erase S (minPrimePower true) h71_S, h_split3523]
        by_cases h167 : 167 ∣ N
        · have h167_mem : 167 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h167, hN_ne⟩
          have h167_S71 : 167 ∈ S71 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h167_mem⟩⟩⟩⟩
          exact subcase_1aii_71_167 h_qpn h3 hS_card4 h71_S h167_S71 hS_prime h_split71 h_lo_S1 h_hi_S
        · have hcard : W_1aii_71_no167_list.toFinset.card ≤ S71.card := by
            rw [W_1aii_71_no167_card, hS71_card3]
          have hprime : ∀ p ∈ S71, p.Prime ∧ 90 ≤ p ∧ p ∉ ([167] : List ℕ) := by
            intro p hp
            have h1 := Finset.mem_erase.mp hp
            have h2 := Finset.mem_erase.mp h1.2
            have h3' := Finset.mem_erase.mp h2.2
            have h4' := Finset.mem_erase.mp h3'.2
            have hnotT : p ∉ ([3, 5, 23, 71] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1, h4'.1]
            have hgt := h_gt89 p h4'.2 hnotT
            have hp_dvd := (Nat.mem_primeFactors.mp h4'.2).2.1
            have hp_ne167 : p ≠ 167 := fun heq => h167 (heq ▸ hp_dvd)
            exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp [hp_ne167]⟩
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (P₀ := 354) (by decide) (by decide) (by decide)
              hcard hprime W_1aii_71_no167_le small_1aii_71_no167
          calc 1120715823281223115632126515625
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  minPrimePower true 71 *
                  ∏ p ∈ W_1aii_71_no167_list.toFinset, minPrimePower true p := prod_1aii_71_no167
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  minPrimePower true 71 * ∏ p ∈ S71, minPrimePower true p :=
                Nat.mul_le_mul_left _ h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split71
      · by_cases h89 : 89 ∣ N
        · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
          have h89_S : 89 ∈ S :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩
          have hT89_sub : ([3, 5, 23, 89] : List ℕ).toFinset ⊆ N.primeFactors := by
            intro r hr
            simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl
            · exact h3_mem
            · exact h5_mem
            · exact h23_mem
            · exact h89_mem
          have h_gt73 :=
            prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 89]) (q_max := 73)
              (by decide) (by decide) (by decide) (by decide) hT89_sub ceil_1aii_89_73_nat
          have hS89_prime : ∀ p ∈ S.erase 89, p.Prime ∧ 74 ≤ p ∧ p ≠ 89 := by
            intro p hp
            have h1 := Finset.mem_erase.mp hp
            have h2 := Finset.mem_erase.mp h1.2
            have h3' := Finset.mem_erase.mp h2.2
            have h4' := Finset.mem_erase.mp h3'.2
            have hnotT : p ∉ ([3, 5, 23, 89] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1, h4'.1]
            have hgt := h_gt73 p h4'.2 hnotT
            exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, h1.1⟩
          have h_split89 :
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                minPrimePower true 89 * ∏ p ∈ S.erase 89, minPrimePower true p =
              ∏ p ∈ N.primeFactors, minPrimePower true p := by
            rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
              Finset.mul_prod_erase S (minPrimePower true) h89_S, h_split3523]
          exact subcase_1aii_89 h_qpn h3 hS_card4 h89_S hS89_prime h_split89 h_lo_S1 h_hi_S
        · have hcard : W_1aii_no71_no89_list.toFinset.card ≤ S.card := by
            rw [W_1aii_no71_no89_card, hS_card4]
          have hprime : ∀ p ∈ S, p.Prime ∧ 42 ≤ p ∧ p ∉ ([71, 89] : List ℕ) := by
            intro p hp
            have ⟨hpr, h42, _⟩ := hS_prime p hp
            have hp_dvd :=
              (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
            have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
            have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
            exact ⟨hpr, h42, by simp [hp_ne71, hp_ne89]⟩
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (P₀ := 354) (by decide) (by decide) (by decide)
              hcard hprime W_1aii_no71_no89_le small_1aii_no71_no89
          calc 1120715823281223115632126515625
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  ∏ p ∈ W_1aii_no71_no89_list.toFinset, minPrimePower true p := prod_1aii_no71_no89
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split3523
    calc 119713742078038346977614370919309
        ≤ 23 ^ 2 * 1120715823281223115632126515625 := by decide
      _ ≤ q ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hq_ge23 2) h_base_prod
      _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hq_pf hq_bump
  · have hv23_4 : N.factorization 23 = 4 := by
      rw [hall_eq 23 h23_mem]; decide
    have h_tau_S : 3 ^ 4 < ∏ p ∈ S, (N.factorization p + 1) := by
      have h_tau_eq := card_divisors_eq_prod_primeFactors hN_ne
      have h_split_tau :
          (N.factorization 3 + 1) * ((N.factorization 5 + 1) * ((N.factorization 23 + 1) *
            ∏ p ∈ S, (N.factorization p + 1))) =
          ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
        rw [Finset.mul_prod_erase S2 (fun p => N.factorization p + 1) h23_S2,
          Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
          Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem]
      rw [h_tau_eq, ← h_split_tau, hv3_4, hv5_6, hv23_4] at h_tau
      omega
    obtain ⟨q, hq_S, hq_ge4⟩ := exists_exp_ge_four_of_prod_gt_pow_three h_qpn hS_card4 h_tau_S
    have hq_pf : q ∈ N.primeFactors :=
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_S))
    have hq_min4 : 4 ≤ minPrimeExp true q := by rwa [← hall_eq q hq_pf]
    by_cases h71 : 71 ∣ N
    · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
      have h71_S : 71 ∈ S :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
      have hT71_sub : ([3, 5, 23, 71] : List ℕ).toFinset ⊆ N.primeFactors := by
        intro r hr
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        · exact h3_mem
        · exact h5_mem
        · exact h23_mem
        · exact h71_mem
      have h_gt89 :=
        prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 71]) (q_max := 89)
          (by decide) (by decide) (by decide) (by decide) hT71_sub ceil_1aii_71_89_nat
      have hq_ne71 : q ≠ 71 := by
        intro heq; rw [heq] at hq_min4; exact absurd hq_min4 (by decide)
      set S71 := S.erase 71
      have hq_S71 : q ∈ S71 := Finset.mem_erase.mpr ⟨hq_ne71, hq_S⟩
      have hq_ge90 : 90 ≤ q := by
        have hnotT : q ∉ ([3, 5, 23, 71] : List ℕ).toFinset := by
          have h1 := Finset.mem_erase.mp hq_S
          have h2 := Finset.mem_erase.mp h1.2
          have h3' := Finset.mem_erase.mp h2.2
          simp [hq_ne71, h1.1, h2.1, h3'.1]
        have := h_gt89 q hq_pf hnotT; omega
      have hq_pow : 90 ^ 4 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq_ge90 4)
          (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq_pf).1.one_le hq_min4)
      set S71q := S71.erase q
      have hcard : ([167, 239] : List ℕ).toFinset.card ≤ S71q.card := by
        have h2c : ([167, 239] : List ℕ).toFinset.card = 2 := by decide
        rw [h2c, Finset.card_erase_of_mem hq_S71, Finset.card_erase_of_mem h71_S, hS_card4]
      have hprime : ∀ p ∈ S71q, p.Prime ∧ 90 ≤ p ∧ p ∉ ([] : List ℕ) := by
        intro p hp
        have hp_S71 := Finset.mem_of_mem_erase hp
        have h1 := Finset.mem_erase.mp hp_S71
        have h2 := Finset.mem_erase.mp h1.2
        have h3' := Finset.mem_erase.mp h2.2
        have h4' := Finset.mem_erase.mp h3'.2
        have hnotT : p ∉ ([3, 5, 23, 71] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1, h4'.1]
        have hgt := h_gt89 p h4'.2 hnotT
        exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
          hcard hprime (by decide : ∀ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p ≤ 57121)
          small_1aii_ge167_2
      have h_nat :
          119713742078038346977614370919309 ≤
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * (90 ^ 4 * ∏ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p) := by
        decide
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * (90 ^ 4 * ∏ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p) := h_nat
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
              minPrimePower true 71 * (minPrimePower true q * ∏ p ∈ S71q, minPrimePower true p) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
            rw [Finset.mul_prod_erase S71 (minPrimePower true) hq_S71,
              mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
              Finset.mul_prod_erase S (minPrimePower true) h71_S, h_split3523]
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · by_cases h89 : 89 ∣ N
      · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
        have h89_S : 89 ∈ S :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩
        have hT89_sub : ([3, 5, 23, 89] : List ℕ).toFinset ⊆ N.primeFactors := by
          intro r hr
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl
          · exact h3_mem
          · exact h5_mem
          · exact h23_mem
          · exact h89_mem
        have h_gt73 :=
          prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 89]) (q_max := 73)
            (by decide) (by decide) (by decide) (by decide) hT89_sub ceil_1aii_89_73_nat
        have hq_ne89 : q ≠ 89 := by
          intro heq; rw [heq] at hq_min4; exact absurd hq_min4 (by decide)
        set S89 := S.erase 89
        have hq_S89 : q ∈ S89 := Finset.mem_erase.mpr ⟨hq_ne89, hq_S⟩
        have hq_ge74 : 74 ≤ q := by
          have hnotT : q ∉ ([3, 5, 23, 89] : List ℕ).toFinset := by
            have h1 := Finset.mem_erase.mp hq_S
            have h2 := Finset.mem_erase.mp h1.2
            have h3' := Finset.mem_erase.mp h2.2
            simp [hq_ne89, h1.1, h2.1, h3'.1]
          have := h_gt73 q hq_pf hnotT; omega
        have hq_pow : 74 ^ 4 ≤ minPrimePower true q :=
          le_trans (Nat.pow_le_pow_left hq_ge74 4)
            (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq_pf).1.one_le hq_min4)
        set S89q := S89.erase q
        have hcard : ([167, 239] : List ℕ).toFinset.card ≤ S89q.card := by
          have h2c : ([167, 239] : List ℕ).toFinset.card = 2 := by decide
          rw [h2c, Finset.card_erase_of_mem hq_S89, Finset.card_erase_of_mem h89_S, hS_card4]
        have hprime : ∀ p ∈ S89q, p.Prime ∧ 74 ≤ p ∧ p ∉ ([89] : List ℕ) := by
          intro p hp
          have hp_S89 := Finset.mem_of_mem_erase hp
          have h1 := Finset.mem_erase.mp hp_S89
          have h2 := Finset.mem_erase.mp h1.2
          have h3' := Finset.mem_erase.mp h2.2
          have h4' := Finset.mem_erase.mp h3'.2
          have hnotT : p ∉ ([3, 5, 23, 89] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1, h4'.1]
          have hgt := h_gt73 p h4'.2 hnotT
          exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp [h1.1]⟩
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
            hcard hprime (by decide : ∀ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p ≤ 57121)
            small_1aii_89_ge167_2
        have h_nat :
            119713742078038346977614370919309 ≤
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                minPrimePower true 89 * (74 ^ 4 * ∏ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p) := by
          decide
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                minPrimePower true 89 * (74 ^ 4 * ∏ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p) := h_nat
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                minPrimePower true 89 * (minPrimePower true q * ∏ p ∈ S89q, minPrimePower true p) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
              rw [Finset.mul_prod_erase S89 (minPrimePower true) hq_S89,
                mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
                Finset.mul_prod_erase S (minPrimePower true) h89_S, h_split3523]
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · have hq_ge42 : 42 ≤ q := (hS_prime q hq_S).2.1
        have hq_pow : 42 ^ 4 ≤ minPrimePower true q :=
          le_trans (Nat.pow_le_pow_left hq_ge42 4)
            (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq_pf).1.one_le hq_min4)
        set Sq := S.erase q
        have hcard : ([167, 239, 311] : List ℕ).toFinset.card ≤ Sq.card := by
          have h3c : ([167, 239, 311] : List ℕ).toFinset.card = 3 := by decide
          rw [h3c, Finset.card_erase_of_mem hq_S, hS_card4]
        have hprime : ∀ p ∈ Sq, p.Prime ∧ 42 ≤ p ∧ p ∉ ([71, 89] : List ℕ) := by
          intro p hp
          have hp_S := Finset.mem_of_mem_erase hp
          have ⟨hpr, h42, _⟩ := hS_prime p hp_S
          have hp_dvd :=
            (Nat.mem_primeFactors.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp_S).2).2).2).2.1
          have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
          have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
          exact ⟨hpr, h42, by simp [hp_ne71, hp_ne89]⟩
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
            hcard hprime (by decide : ∀ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p ≤ 96721)
            small_1aii_no7189_ge167_3
        have h_nat :
            119713742078038346977614370919309 ≤
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                (42 ^ 4 * ∏ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p) := by
          decide
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                (42 ^ 4 * ∏ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p) := h_nat
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                (minPrimePower true q * ∏ p ∈ Sq, minPrimePower true p) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
              rw [Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split3523]
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

end UALBF.QPN.AnalyticalLowerBound
