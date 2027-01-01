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
    (h_tau : 25515 ≤ N.divisors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k))
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (h_omega : 7 ≤ N.primeFactors.card) (hom8 : ¬(8 ≤ N.primeFactors.card))
    (hS_prime53 : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase 23, p.Prime ∧ 53 ≤ p ∧ p ∉ ([] : List ℕ)) :
    2875229984422060080513468613367977 ≤ N := by
  have hS_prime : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase 23, p.Prime ∧ 42 ≤ p ∧ p ∉ ([] : List ℕ) :=
    fun p hp => let ⟨hpr, h53, hne⟩ := hS_prime53 p hp; ⟨hpr, by omega, hne⟩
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
  have h_gt89_of_71 : 71 ∣ N → ∀ p ∈ N.primeFactors, p ∉ ([3, 5, 23, 71] : List ℕ).toFinset → 89 < p := by
    intro h71
    have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
    have hT71_sub : ([3, 5, 23, 71] : List ℕ).toFinset ⊆ N.primeFactors := by
      intro r hr
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> assumption
    exact prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 23, 71]) (q_max := 89)
      (by decide) (by decide) (by decide) (by decide) hT71_sub ceil_1aii_71_89_nat
  have h_base_prod :
      1120715823281223115632126515625 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
    have h_lo_S1 := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
    have h_euler_S1 :
        ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) =
          ((5 : ℚ) / 4) * ((23 : ℚ) / 22) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
      have ha := Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h23_S2
      have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
      rw [← ha] at hb; dsimp only at hb; simp only [Nat.cast_ofNat] at hb; rw [← hb]; ring
    rw [h_euler_S1] at h_lo_S1
    have h_hi_S := euler_S_1aii_v3_4_omega7 h_qpn h3 h3_mem h5_mem h23_mem hv3_4 h_omega7 hS_prime
    by_cases h71 : 71 ∣ N
    · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
      have h71_S : 71 ∈ S :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
      have h_gt89 := h_gt89_of_71 h71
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
  -- Compute excess Δ = ∑ (v_p - minPrimeExp true p)
  set Δ : ℕ := ∑ p ∈ N.primeFactors, (N.factorization p - minPrimeExp true p)
  have hfac : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
    have := Nat.prod_factorization_pow_eq_self hN_ne
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have h_N_ge_delta :
      (∏ p ∈ N.primeFactors, p ^ (N.factorization p - minPrimeExp true p)) *
        (∏ p ∈ N.primeFactors, minPrimePower true p) = N := by
    rw [← Finset.prod_mul_distrib]
    have h_eq : ∀ p ∈ N.primeFactors,
        p ^ (N.factorization p - minPrimeExp true p) * minPrimePower true p =
          p ^ N.factorization p := by
      intro p hp
      have hle := minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp
      change p ^ (N.factorization p - minPrimeExp true p) * p ^ minPrimeExp true p = _
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [Finset.prod_congr rfl h_eq, hfac]
  by_cases hΔ4 : 4 ≤ Δ
  · have h_pow_ge : 23 ^ 4 ≤ ∏ p ∈ N.primeFactors, p ^ (N.factorization p - minPrimeExp true p) := by
      calc 23 ^ 4 ≤ 23 ^ Δ := Nat.pow_le_pow_right (by decide) hΔ4
        _ = ∏ p ∈ N.primeFactors, 23 ^ (N.factorization p - minPrimeExp true p) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ ≤ ∏ p ∈ N.primeFactors, p ^ (N.factorization p - minPrimeExp true p) := by
            apply Finset.prod_le_prod'
            intro p hp
            by_cases hp3 : p = 3
            · rw [hp3, hv3_4]; decide
            · by_cases hp5 : p = 5
              · rw [hp5, hv5_6]; decide
              · by_cases hp23 : p = 23
                · rw [hp23]
                · have hp_S : p ∈ S := Finset.mem_erase.mpr
                    ⟨hp23, Finset.mem_erase.mpr ⟨hp5, Finset.mem_erase.mpr ⟨hp3, hp⟩⟩⟩
                  exact Nat.pow_le_pow_left (by have := (hS_prime53 p hp_S).2.1; omega) _
    calc 2875229984422060080513468613367977
        ≤ 23 ^ 4 * 1120715823281223115632126515625 := by decide
      _ ≤ (∏ p ∈ N.primeFactors, p ^ (N.factorization p - minPrimeExp true p)) *
            (∏ p ∈ N.primeFactors, minPrimePower true p) := Nat.mul_le_mul h_pow_ge h_base_prod
      _ = N := h_N_ge_delta
  · rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨q, hq_pf, hq_bump⟩ | hall_eq
    · by_cases hq23 : q = 23
      · subst hq23
        have hv23_eq6 : N.factorization 23 = 6 := by
          have hle_Δ : N.factorization 23 - minPrimeExp true 23 ≤ Δ :=
            Finset.single_le_sum (f := fun p => N.factorization p - minPrimeExp true p)
              (fun _ _ => Nat.zero_le _) h23_mem
          have hm23 : minPrimeExp true 23 = 4 := by decide
          obtain ⟨k23, hk23⟩ := qpn_factorization_even h_qpn 23
          omega
        have hS_eq_min : ∀ p ∈ S, N.factorization p = minPrimeExp true p := by
          intro p hp
          have hp_pf : p ∈ N.primeFactors :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
          have hp_ne23 : p ≠ 23 := (Finset.mem_erase.mp hp).1
          have hle_p := minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf
          have hpair : (N.factorization 23 - minPrimeExp true 23) +
              (N.factorization p - minPrimeExp true p) ≤ Δ := by
            have hsub : ({23, p} : Finset ℕ) ⊆ N.primeFactors := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl; exact h23_mem; exact hp_pf
            calc (N.factorization 23 - minPrimeExp true 23) + (N.factorization p - minPrimeExp true p)
                = ∑ x ∈ ({23, p} : Finset ℕ), (N.factorization x - minPrimeExp true x) :=
                  (Finset.sum_pair (f := fun x => N.factorization x - minPrimeExp true x) hp_ne23.symm).symm
              _ ≤ Δ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          have hm23 : minPrimeExp true 23 = 4 := by decide
          obtain ⟨kp, hkp⟩ := qpn_factorization_even h_qpn p
          have hmod_even : modPrimeExp true p % 2 = 0 := by
            unfold modPrimeExp; split_ifs <;> decide
          have hcf_even : certifiedFloor p % 2 = 0 := by
            have haux : ∀ L : List PrimeFloorEntry, (∀ e ∈ L, e.floor % 2 = 0) →
                certifiedFloorAux p L % 2 = 0 := by
              intro L hL; induction L with
              | nil => unfold certifiedFloorAux; decide
              | cons e es ih =>
                unfold certifiedFloorAux; split_ifs
                · exact hL e (List.mem_cons_self ..)
                · exact ih (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))
            exact haux improvedPrimeFloorTable (by decide)
          have hmeven : minPrimeExp true p % 2 = 0 := by
            unfold minPrimeExp; simp only [Nat.max_def]; split_ifs <;> assumption
          omega
        have h_tau_S : 3 ^ 4 < ∏ p ∈ S, (N.factorization p + 1) := by
          have h_tau_eq := card_divisors_eq_prod_primeFactors hN_ne
          have h_split_tau :
              (N.factorization 3 + 1) * ((N.factorization 5 + 1) * ((N.factorization 23 + 1) *
                ∏ p ∈ S, (N.factorization p + 1))) =
              ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
            rw [Finset.mul_prod_erase S2 (fun p => N.factorization p + 1) h23_S2,
              Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
              Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem]
          rw [h_tau_eq, ← h_split_tau, hv3_4, hv5_6, hv23_eq6] at h_tau
          omega
        obtain ⟨r, hr_S, hr_ge4⟩ := exists_exp_ge_four_of_prod_gt_pow_three h_qpn hS_card4 h_tau_S
        have hr_pf : r ∈ N.primeFactors :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr_S))
        have hr_min4 : 4 ≤ minPrimeExp true r := by rwa [← hS_eq_min r hr_S]
        by_cases h71 : 71 ∣ N
        · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
          have h71_S : 71 ∈ S :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
          have h_gt89 := h_gt89_of_71 h71
          have hr_ne71 : r ≠ 71 := fun heq => absurd (heq ▸ hr_min4) (by decide)
          set S71 := S.erase 71
          have hr_S71 : r ∈ S71 := Finset.mem_erase.mpr ⟨hr_ne71, hr_S⟩
          have hr_ge90 : 90 ≤ r := by
            have h1 := Finset.mem_erase.mp hr_S; have h2 := Finset.mem_erase.mp h1.2
            have h3' := Finset.mem_erase.mp h2.2
            have hnotT : r ∉ ([3, 5, 23, 71] : List ℕ).toFinset := by simp [hr_ne71, h1.1, h2.1, h3'.1]
            have := h_gt89 r hr_pf hnotT; omega
          set S71r := S71.erase r
          have hcard : ([167, 239] : List ℕ).toFinset.card ≤ S71r.card := by
            rw [show ([167, 239] : List ℕ).toFinset.card = 2 by decide,
              Finset.card_erase_of_mem hr_S71, Finset.card_erase_of_mem h71_S, hS_card4]
          have hpr : ∀ p ∈ S71r, p.Prime ∧ 90 ≤ p ∧ p ∉ ([] : List ℕ) := by
            intro p hp
            have h1 := Finset.mem_erase.mp (Finset.mem_of_mem_erase hp)
            have h2 := Finset.mem_erase.mp h1.2; have h3' := Finset.mem_erase.mp h2.2
            have h4' := Finset.mem_erase.mp h3'.2
            have := h_gt89 p h4'.2 (by simp [h1.1, h2.1, h3'.1, h4'.1])
            exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp⟩
          have h_sub := prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
            hcard hpr (by decide : ∀ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p ≤ 57121)
            small_1aii_ge167_2
          have hr_pow : 90 ^ 4 ≤ minPrimePower true r :=
            le_trans (Nat.pow_le_pow_left hr_ge90 4)
              (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hr_pf).1.one_le hr_min4)
          calc 2875229984422060080513468613367977
              ≤ 23 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  minPrimePower true 71 * (90 ^ 4 * ∏ p ∈ ([167, 239] : List ℕ).toFinset, minPrimePower true p)) := by decide
            _ ≤ 23 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  minPrimePower true 71 * (minPrimePower true r * ∏ p ∈ S71r, minPrimePower true p)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hr_pow h_sub))
            _ = 23 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [Finset.mul_prod_erase S71 (minPrimePower true) hr_S71,
                  mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
                  Finset.mul_prod_erase S (minPrimePower true) h71_S, h_split3523]
            _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 h23_mem hq_bump
        · set Sr := S.erase r
          have hcard : ([89, 167, 239] : List ℕ).toFinset.card ≤ Sr.card := by
            have h3c : ([89, 167, 239] : List ℕ).toFinset.card = 3 := by decide
            rw [h3c, Finset.card_erase_of_mem hr_S, hS_card4]
          have hpr : ∀ p ∈ Sr, p.Prime ∧ 53 ≤ p ∧ p ∉ ([71] : List ℕ) := by
            intro p hp
            have hp_S := Finset.mem_of_mem_erase hp
            have ⟨hpr, h53, _⟩ := hS_prime53 p hp_S
            have hp_dvd := (Nat.mem_primeFactors.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp_S).2).2).2).2.1
            exact ⟨hpr, h53, by simp [show p ≠ 71 from fun heq => h71 (heq ▸ hp_dvd)]⟩
          have h_sub := prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
            hcard hpr (by decide : ∀ p ∈ ([89, 167, 239] : List ℕ).toFinset, minPrimePower true p ≤ 57121)
            (by decide)
          have hr_pow : 53 ^ 4 ≤ minPrimePower true r :=
            le_trans (Nat.pow_le_pow_left (hS_prime53 r hr_S).2.1 4)
              (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hr_pf).1.one_le hr_min4)
          calc 2875229984422060080513468613367977
              ≤ 23 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  (53 ^ 4 * ∏ p ∈ ([89, 167, 239] : List ℕ).toFinset, minPrimePower true p)) := by decide
            _ ≤ 23 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  (minPrimePower true r * ∏ p ∈ Sr, minPrimePower true p)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hr_pow h_sub))
            _ = 23 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [Finset.mul_prod_erase S (minPrimePower true) hr_S, h_split3523]
            _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 h23_mem hq_bump
      · have hq_ge53 : 53 ≤ q := by
          by_cases hq3 : q = 3
          · rw [hq3] at hq_bump; exact absurd hq_bump (by rw [hv3_4]; decide)
          · by_cases hq5 : q = 5
            · rw [hq5] at hq_bump; exact absurd hq_bump (by rw [hv5_6]; decide)
            · exact (hS_prime53 q (Finset.mem_erase.mpr
                ⟨hq23, Finset.mem_erase.mpr ⟨hq5, Finset.mem_erase.mpr ⟨hq3, hq_pf⟩⟩⟩)).2.1
        calc 2875229984422060080513468613367977
            ≤ 53 ^ 2 * 1120715823281223115632126515625 := by decide
          _ ≤ q ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hq_ge53 2) h_base_prod
          _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hq_pf hq_bump
    · have hv23_4 : N.factorization 23 = 4 := by rw [hall_eq 23 h23_mem]; decide
      have h_sum_gt : 2 * 4 < ∑ p ∈ S, N.factorization p := by
        have h_sum_eq :
            N.factorization.sum (fun _ k => k) =
              N.factorization 3 + (N.factorization 5 + (N.factorization 23 +
                ∑ p ∈ S, N.factorization p)) := by
          rw [Finsupp.sum, Nat.support_factorization,
            ← Finset.add_sum_erase N.primeFactors N.factorization h3_mem,
            ← Finset.add_sum_erase S1 N.factorization h5_S1,
            ← Finset.add_sum_erase S2 N.factorization h23_S2]
        omega
      obtain ⟨q1, hq1_S, hq1_ge4⟩ := exists_exp_ge_four_of_sum_gt_two_mul h_qpn hS_card4 h_sum_gt
      have hq1_pf : q1 ∈ N.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq1_S))
      by_cases hq1_6 : 6 ≤ N.factorization q1
      · have hcard : ([71, 89, 167] : List ℕ).toFinset.card ≤ (S.erase q1).card := by
          have h3c : ([71, 89, 167] : List ℕ).toFinset.card = 3 := by decide
          rw [h3c, Finset.card_erase_of_mem hq1_S, hS_card4]
        have h_sub := prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide)
          hcard (fun p hp => hS_prime53 p (Finset.mem_of_mem_erase hp))
          (by decide : ∀ p ∈ ([71, 89, 167] : List ℕ).toFinset, minPrimePower true p ≤ 27889)
          (by decide)
        have h_split_q1 :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 * q1 ^ 6 *
              ∏ p ∈ S.erase q1, minPrimePower true p =
            q1 ^ 6 * ∏ p ∈ N.primeFactors.erase q1, minPrimePower true p := by
          have hq1_ne3 : 3 ≠ q1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq1_S).2).2).1 h.symm
          have hq1_ne5 : 5 ≠ q1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hq1_S).2).1 h.symm
          have hq1_ne23 : 23 ≠ q1 := fun h => (Finset.mem_erase.mp hq1_S).1 h.symm
          have h3_eq : 3 ∈ N.primeFactors.erase q1 := Finset.mem_erase.mpr ⟨hq1_ne3, h3_mem⟩
          have h5_eq : 5 ∈ (N.primeFactors.erase q1).erase 3 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨hq1_ne5, h5_mem⟩⟩
          have h23_eq : 23 ∈ ((N.primeFactors.erase q1).erase 3).erase 5 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨hq1_ne23, h23_mem⟩⟩⟩
          have hSeq : (((N.primeFactors.erase q1).erase 3).erase 5).erase 23 = S.erase q1 := by
            ext p; simp only [S, S2, S1, Finset.mem_erase]; tauto
          rw [← hSeq, mul_comm (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23) (q1 ^ 6)]
          simp only [mul_assoc]
          rw [Finset.mul_prod_erase (((N.primeFactors.erase q1).erase 3).erase 5) (minPrimePower true) h23_eq,
            Finset.mul_prod_erase ((N.primeFactors.erase q1).erase 3) (minPrimePower true) h5_eq,
            Finset.mul_prod_erase (N.primeFactors.erase q1) (minPrimePower true) h3_eq]
        calc 2875229984422060080513468613367977
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 * 53 ^ 6 *
                ∏ p ∈ ([71, 89, 167] : List ℕ).toFinset, minPrimePower true p := by decide
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 * q1 ^ 6 *
                ∏ p ∈ S.erase q1, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hS_prime53 q1 hq1_S).2.1 6)) h_sub
          _ = q1 ^ 6 * ∏ p ∈ N.primeFactors.erase q1, minPrimePower true p := h_split_q1
          _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 hq1_pf hq1_6
      · obtain ⟨k1, hk1⟩ := qpn_factorization_even h_qpn q1
        have hq1_eq4 : N.factorization q1 = 4 := by omega
        have h_tau_Sq1 : 3 ^ 3 < ∏ p ∈ S.erase q1, (N.factorization p + 1) := by
          have h_tau_eq := card_divisors_eq_prod_primeFactors hN_ne
          have h_split_tau :
              (N.factorization 3 + 1) * ((N.factorization 5 + 1) * ((N.factorization 23 + 1) *
                ((N.factorization q1 + 1) * ∏ p ∈ S.erase q1, (N.factorization p + 1)))) =
              ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
            rw [Finset.mul_prod_erase S (fun p => N.factorization p + 1) hq1_S,
              Finset.mul_prod_erase S2 (fun p => N.factorization p + 1) h23_S2,
              Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
              Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem]
          rw [h_tau_eq, ← h_split_tau, hv3_4, hv5_6, hv23_4, hq1_eq4] at h_tau
          omega
        have hSq1_card3 : (S.erase q1).card = 3 := by rw [Finset.card_erase_of_mem hq1_S, hS_card4]
        obtain ⟨q2, hq2_Sq1, hq2_ge4⟩ :=
          exists_exp_ge_four_of_prod_gt_pow_three h_qpn hSq1_card3 h_tau_Sq1
        have hq2_S : q2 ∈ S := Finset.mem_of_mem_erase hq2_Sq1
        have hq2_pf : q2 ∈ N.primeFactors :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq2_S))
        have hq1_min4 : 4 ≤ minPrimeExp true q1 := by rwa [← hall_eq q1 hq1_pf]
        have hq2_min4 : 4 ≤ minPrimeExp true q2 := by rwa [← hall_eq q2 hq2_pf]
        by_cases h71 : 71 ∣ N
        · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
          have h71_S : 71 ∈ S :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
          have h_gt89 := h_gt89_of_71 h71
          have hq1_ne71 : q1 ≠ 71 := fun heq => absurd (heq ▸ hq1_min4) (by decide)
          have hq2_ne71 : q2 ≠ 71 := fun heq => absurd (heq ▸ hq2_min4) (by decide)
          have hq1_ge90 : 90 ≤ q1 := by
            have h1 := Finset.mem_erase.mp hq1_S; have h2 := Finset.mem_erase.mp h1.2
            have h3' := Finset.mem_erase.mp h2.2
            have := h_gt89 q1 hq1_pf (by simp [hq1_ne71, h1.1, h2.1, h3'.1]); omega
          have hq2_ge90 : 90 ≤ q2 := by
            have h1 := Finset.mem_erase.mp hq2_S; have h2 := Finset.mem_erase.mp h1.2
            have h3' := Finset.mem_erase.mp h2.2
            have := h_gt89 q2 hq2_pf (by simp [hq2_ne71, h1.1, h2.1, h3'.1]); omega
          set S71 := S.erase 71
          have hq1_S71 : q1 ∈ S71 := Finset.mem_erase.mpr ⟨hq1_ne71, hq1_S⟩
          have hq2_S71q1 : q2 ∈ S71.erase q1 :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq2_Sq1).1, Finset.mem_erase.mpr ⟨hq2_ne71, hq2_S⟩⟩
          set Srem := (S71.erase q1).erase q2
          have hcard : ([167] : List ℕ).toFinset.card ≤ Srem.card := by
            rw [show ([167] : List ℕ).toFinset.card = 1 by decide, Finset.card_erase_of_mem hq2_S71q1,
              Finset.card_erase_of_mem hq1_S71, Finset.card_erase_of_mem h71_S, hS_card4]
          have hpr : ∀ p ∈ Srem, p.Prime ∧ 90 ≤ p ∧ p ∉ ([] : List ℕ) := by
            intro p hp
            have h1 := Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
            have h2 := Finset.mem_erase.mp h1.2; have h3' := Finset.mem_erase.mp h2.2
            have h4' := Finset.mem_erase.mp h3'.2
            have := h_gt89 p h4'.2 (by simp [h1.1, h2.1, h3'.1, h4'.1])
            exact ⟨(Nat.mem_primeFactors.mp h4'.2).1, by omega, by simp⟩
          have h_sub := prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide)
            hcard hpr (by decide : ∀ p ∈ ([167] : List ℕ).toFinset, minPrimePower true p ≤ 27889)
            (by decide)
          have hq1_pow : 90 ^ 4 ≤ minPrimePower true q1 :=
            le_trans (Nat.pow_le_pow_left hq1_ge90 4)
              (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq1_pf).1.one_le hq1_min4)
          have hq2_pow : 90 ^ 4 ≤ minPrimePower true q2 :=
            le_trans (Nat.pow_le_pow_left hq2_ge90 4)
              (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq2_pf).1.one_le hq2_min4)
          calc 2875229984422060080513468613367977
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  minPrimePower true 71 * (90 ^ 4 * (90 ^ 4 * ∏ p ∈ ([167] : List ℕ).toFinset, minPrimePower true p)) := by decide
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  minPrimePower true 71 * (minPrimePower true q1 * (minPrimePower true q2 * ∏ p ∈ Srem, minPrimePower true p)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq1_pow (Nat.mul_le_mul hq2_pow h_sub))
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [Finset.mul_prod_erase (S71.erase q1) (minPrimePower true) hq2_S71q1,
                  Finset.mul_prod_erase S71 (minPrimePower true) hq1_S71,
                  mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23),
                  Finset.mul_prod_erase S (minPrimePower true) h71_S, h_split3523]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · set Sq12 := (S.erase q1).erase q2
          have hcard : ([89, 167] : List ℕ).toFinset.card ≤ Sq12.card := by
            have h2c : ([89, 167] : List ℕ).toFinset.card = 2 := by decide
            rw [h2c, Finset.card_erase_of_mem hq2_Sq1, hSq1_card3]
          have hpr : ∀ p ∈ Sq12, p.Prime ∧ 53 ≤ p ∧ p ∉ ([71] : List ℕ) := by
            intro p hp
            have hp_S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
            have ⟨hpr, h53, _⟩ := hS_prime53 p hp_S
            have hp_dvd := (Nat.mem_primeFactors.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp_S).2).2).2).2.1
            exact ⟨hpr, h53, by simp [show p ≠ 71 from fun heq => h71 (heq ▸ hp_dvd)]⟩
          have h_sub := prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide)
            hcard hpr (by decide : ∀ p ∈ ([89, 167] : List ℕ).toFinset, minPrimePower true p ≤ 27889)
            (by decide)
          have hq1_pow : 53 ^ 4 ≤ minPrimePower true q1 :=
            le_trans (Nat.pow_le_pow_left (hS_prime53 q1 hq1_S).2.1 4)
              (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq1_pf).1.one_le hq1_min4)
          have hq2_pow : 53 ^ 4 ≤ minPrimePower true q2 :=
            le_trans (Nat.pow_le_pow_left (hS_prime53 q2 hq2_S).2.1 4)
              (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq2_pf).1.one_le hq2_min4)
          calc 2875229984422060080513468613367977
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  (53 ^ 4 * (53 ^ 4 * ∏ p ∈ ([89, 167] : List ℕ).toFinset, minPrimePower true p)) := by decide
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
                  (minPrimePower true q1 * (minPrimePower true q2 * ∏ p ∈ Sq12, minPrimePower true p)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq1_pow (Nat.mul_le_mul hq2_pow h_sub))
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [Finset.mul_prod_erase (S.erase q1) (minPrimePower true) hq2_Sq1,
                  Finset.mul_prod_erase S (minPrimePower true) hq1_S, h_split3523]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

end UALBF.QPN.AnalyticalLowerBound
