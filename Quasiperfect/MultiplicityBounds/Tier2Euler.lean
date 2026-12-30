import Quasiperfect.MultiplicityBounds.SigmaOmega

/-!
# Tier-2 Euler-Product Valuation-Count Lemma
-/

namespace UALBF.QPN.MultiplicityBounds

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.EulerProduct
open NumberTheory.Zsigmondy
open UALBF.QPN.BasicProperties
open UALBF.QPN.LagrangianMultiplicity
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Tier-2 Euler-Product Valuation-Count Lemma (`3 ∣ N ∧ ¬(5 ∣ N)`) -/

/-- The 7 smallest primes `p ≥ 7` with `p % 24 ∈ {17, 23}` and `p ∉ {23, 47}`,
    which are the smallest primes admissible for `v_p(N) = 2` when `3 ∣ N ∧ ¬(5 ∣ N)`. -/
private def tier2AdmissibleSet : Finset ℕ :=
  {17, 41, 71, 89, 113, 137, 167}

private lemma tier2AdmissibleSet_card : tier2AdmissibleSet.card = 7 := by decide

private lemma tier2AdmissibleSet_bounds :
    ∀ q ∈ tier2AdmissibleSet, 2 ≤ q ∧ q ≤ 167 := by decide

private lemma tier2_admissible_small {p : ℕ} (hp_lt : p < 168) (hp_prime : p.Prime)
    (hmod : p % 24 = 17 ∨ p % 24 = 23) (hne23 : p ≠ 23) (hne47 : p ≠ 47) :
    p ∈ tier2AdmissibleSet := by
  have hcases :
      p = 17 ∨ p = 41 ∨ p = 65 ∨ p = 71 ∨ p = 89 ∨ p = 95 ∨
      p = 113 ∨ p = 119 ∨ p = 137 ∨ p = 143 ∨ p = 161 ∨ p = 167 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · exact absurd hp_prime (by norm_num)
  · decide
  · decide
  · exact absurd hp_prime (by norm_num)
  · decide
  · exact absurd hp_prime (by norm_num)
  · decide
  · exact absurd hp_prime (by norm_num)
  · exact absurd hp_prime (by norm_num)
  · decide

private lemma tier2_euler_prod_le {S : Finset ℕ} (hcard : S.card ≤ 7)
    (hS : ∀ p ∈ S, p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧ p ≠ 23 ∧ p ≠ 47) :
    ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
  set T := tier2AdmissibleSet
  set I := S ∩ T
  set S_out := S \ I
  set T_rem := T \ I
  have hI_sub_S : I ⊆ S := Finset.inter_subset_left
  have hI_sub_T : I ⊆ T := Finset.inter_subset_right
  have h_prod_S :
      (∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1))) =
        ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) :=
    Finset.prod_sdiff hI_sub_S
  have h_prod_T :
      (∏ p ∈ T_rem, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1))) =
        ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) :=
    Finset.prod_sdiff hI_sub_T
  have h_card_le : S_out.card ≤ T_rem.card := by
    have h1 : S_out.card + I.card = S.card := Finset.card_sdiff_add_card_eq_card hI_sub_S
    have h2 : T_rem.card + I.card = T.card := Finset.card_sdiff_add_card_eq_card hI_sub_T
    have hT7 : T.card = 7 := tier2AdmissibleSet_card
    omega
  have h_pivot_ge_1 : (1 : ℚ) ≤ (167 : ℚ) / ((167 : ℚ) - 1) := by norm_num
  have h_S_out_le :
      ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((167 : ℚ) / ((167 : ℚ) - 1)) ^ S_out.card := by
    calc ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))
        ≤ ∏ _p ∈ S_out, ((167 : ℚ) / ((167 : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p hpS).1.two_le
            exact div_nonneg (by linarith) (by linarith)
          · intro p hp
            have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
            have hp_notI : p ∉ I := (Finset.mem_sdiff.mp hp).2
            have hp_notT : p ∉ T := fun hT => hp_notI (Finset.mem_inter.mpr ⟨hpS, hT⟩)
            obtain ⟨hp_prime, hmod, hne23, hne47⟩ := hS p hpS
            have hp_ge_168 : 168 ≤ p := by
              by_contra hlt
              have hp_lt : p < 168 := by omega
              exact hp_notT (tier2_admissible_small hp_lt hp_prime hmod hne23 hne47)
            exact euler_factor_le_of_le (b := 167) (by decide) (by omega)
      _ = ((167 : ℚ) / ((167 : ℚ) - 1)) ^ S_out.card := by rw [Finset.prod_const]
  have h_pow_le :
      ((167 : ℚ) / ((167 : ℚ) - 1)) ^ S_out.card ≤
        ((167 : ℚ) / ((167 : ℚ) - 1)) ^ T_rem.card :=
    pow_le_pow_right₀ h_pivot_ge_1 h_card_le
  have h_T_rem_ge :
      ((167 : ℚ) / ((167 : ℚ) - 1)) ^ T_rem.card ≤
        ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
    calc ((167 : ℚ) / ((167 : ℚ) - 1)) ^ T_rem.card
        = ∏ _q ∈ T_rem, ((167 : ℚ) / ((167 : ℚ) - 1)) := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro _ _; linarith
          · intro q hq
            have hqT : q ∈ T := (Finset.mem_sdiff.mp hq).1
            obtain ⟨hq2, hq167⟩ := tier2AdmissibleSet_bounds q hqT
            exact euler_factor_le_of_le hq2 hq167
  have h_I_nonneg : (0 : ℚ) ≤ ∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hpS : p ∈ S := hI_sub_S hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p hpS).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  rw [← h_prod_S, ← h_prod_T]
  exact mul_le_mul_of_nonneg_right (le_trans (le_trans h_S_out_le h_pow_le) h_T_rem_ge) h_I_nonneg

private lemma tier2_euler_bound_lt_two :
    ((3 : ℚ) / ((3 : ℚ) - 1)) * ((7 : ℚ) / ((7 : ℚ) - 1)) *
      ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  unfold tier2AdmissibleSet
  norm_num

/-- Tier-2 Euler-product valuation-count lemma for `3 ∣ N ∧ ¬(5 ∣ N)`:
    if `ω(N) ≤ 9`, then at least two prime factors `p ≥ 7` of `N` satisfy `v_p(N) ≥ 4`.
    Otherwise the Euler product of `N` is bounded above by
    `(3/2) * (7/6) * ∏_{p ∈ {17,41,71,89,113,137,167}} p/(p-1) = 669803933833/335072460800 < 2`,
    contradicting `∏_{p ∣ N} p/(p-1) > 2`. -/
lemma qpn_div_3_not_div_5_two_high_exp_of_omega_le_9
    (h_floor : checkFloorTable improvedPrimeFloorTable = true) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N))
    (h_le9 : N.primeFactors.card ≤ 9) :
    2 ≤ ((N.primeFactors.erase 3).filter (fun p => 4 ≤ N.factorization p)).card := by
  by_contra hlt
  set P := N.primeFactors
  set E := P.erase 3
  set H := E.filter (fun p => 4 ≤ N.factorization p)
  set L := E.filter (fun p => ¬(4 ≤ N.factorization p))
  have h3_mem : 3 ∈ P := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hH_le1 : H.card ≤ 1 := by omega
  have hE_card : E.card ≤ 8 := by
    have : E.card = P.card - 1 := Finset.card_erase_of_mem h3_mem
    omega
  have hHL_card : H.card + L.card = E.card :=
    Finset.card_filter_add_card_filter_not (s := E) (p := fun p => 4 ≤ N.factorization p)
  have h_ge7 : ∀ p ∈ E, 7 ≤ p := by
    intro p hp
    have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
    have hp_mem : p ∈ P := (Finset.mem_erase.mp hp).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ge3 : 3 ≤ p := qpn_prime_ge_3 h_qpn hp_mem
    have hp_ne5 : p ≠ 5 := by
      rintro rfl
      exact h5 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hp_odd : p % 2 = 1 := qpn_prime_odd h_qpn hp_mem
    omega
  have hL_adm : ∀ p ∈ L, p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧ p ≠ 23 ∧ p ≠ 47 := by
    intro p hp
    have hpE : p ∈ E := (Finset.mem_filter.mp hp).1
    have hp_lt4 : ¬(4 ≤ N.factorization p) := (Finset.mem_filter.mp hp).2
    have hp_mem : p ∈ P := (Finset.mem_erase.mp hpE).2
    have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hpE).1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_odd : p % 2 = 1 := qpn_prime_odd h_qpn hp_mem
    have h_not_mod8_3 : p % 8 ≠ 3 := fun hm =>
      hp_lt4 (qpn_exp_ge_four_of_mod h_qpn h3 hp_mem (Or.inl hm))
    have h_not_mod8_5 : p % 8 ≠ 5 := fun hm =>
      hp_lt4 (qpn_exp_ge_four_of_mod h_qpn h3 hp_mem (Or.inr (Or.inl hm)))
    have h_not_mod3_1 : p % 3 ≠ 1 := fun hm =>
      hp_lt4 (qpn_exp_ge_four_of_mod h_qpn h3 hp_mem (Or.inr (Or.inr hm)))
    have h_not_mod3_0 : p % 3 ≠ 0 := by
      intro h0
      have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_prime).mp h3dvd
      exact hp_ne3 this.symm
    have hmod24 : p % 24 = 17 ∨ p % 24 = 23 := by omega
    have hne23 : p ≠ 23 := by
      rintro rfl
      exact hp_lt4 (hasFloor_improvedPrimeFloorTable_sound_of_valid h_floor (p := 23) (floor := 4) (by decide) h_qpn hp_mem)
    have hne47 : p ≠ 47 := by
      rintro rfl
      have h6 := hasFloor_improvedPrimeFloorTable_sound_of_valid h_floor (p := 47) (floor := 6) (by decide) h_qpn hp_mem
      omega
    exact ⟨hp_prime, hmod24, hne23, hne47⟩
  have h_prod_split :
      ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / ((3 : ℚ) - 1)) *
          ((∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) *
            (∏ p ∈ L, ((p : ℚ) / ((p : ℚ) - 1)))) := by
    rw [← Finset.mul_prod_erase P (fun p => ((p : ℚ) / ((p : ℚ) - 1))) h3_mem]
    congr 1
    exact (Finset.prod_filter_mul_prod_filter_not E (fun p => 4 ≤ N.factorization p)
      (fun p => ((p : ℚ) / ((p : ℚ) - 1)))).symm
  have h_HL_le :
      (∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ L, ((p : ℚ) / ((p : ℚ) - 1))) ≤
        ((7 : ℚ) / ((7 : ℚ) - 1)) * ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_tier2_nonneg :
        (0 : ℚ) ≤ ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro q hq
      have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (tier2AdmissibleSet_bounds q hq).1
      exact div_nonneg (by linarith) (by linarith)
    have hL_nonneg : (0 : ℚ) ≤ ∏ p ∈ L, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hL_adm p hp).1.two_le
      exact div_nonneg (by linarith) (by linarith)
    rcases Nat.eq_zero_or_pos H.card with hH0 | hHpos
    · have hH_empty : H = ∅ := Finset.card_eq_zero.mp hH0
      rw [hH_empty, Finset.prod_empty, one_mul]
      by_cases hL7 : L.card ≤ 7
      · have h_L_le := tier2_euler_prod_le hL7 hL_adm
        have h76 : (1 : ℚ) ≤ (7 : ℚ) / ((7 : ℚ) - 1) := by norm_num
        calc ∏ p ∈ L, ((p : ℚ) / ((p : ℚ) - 1))
            = 1 * ∏ p ∈ L, ((p : ℚ) / ((p : ℚ) - 1)) := (one_mul _).symm
          _ ≤ ((7 : ℚ) / ((7 : ℚ) - 1)) *
                ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) :=
              mul_le_mul h76 h_L_le hL_nonneg (by norm_num)
      · have hL_ne : L.Nonempty := Finset.card_pos.mp (by omega)
        set q := L.min' hL_ne
        have hqL : q ∈ L := Finset.min'_mem L hL_ne
        have hqE : q ∈ E := (Finset.mem_filter.mp hqL).1
        have hq_ge7 : 7 ≤ q := h_ge7 q hqE
        have hq_le : ((q : ℚ) / ((q : ℚ) - 1)) ≤ ((7 : ℚ) / ((7 : ℚ) - 1)) :=
          euler_factor_le_of_le (b := 7) (by decide) hq_ge7
        have hLq_card : (L.erase q).card ≤ 7 := by
          rw [Finset.card_erase_of_mem hqL]
          omega
        have hLq_adm : ∀ p ∈ L.erase q,
            p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧ p ≠ 23 ∧ p ≠ 47 :=
          fun p hp => hL_adm p (Finset.mem_of_mem_erase hp)
        have hLq_le := tier2_euler_prod_le hLq_card hLq_adm
        have hLq_nonneg : (0 : ℚ) ≤ ∏ p ∈ L.erase q, ((p : ℚ) / ((p : ℚ) - 1)) := by
          apply Finset.prod_nonneg
          intro p hp
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hLq_adm p hp).1.two_le
          exact div_nonneg (by linarith) (by linarith)
        rw [← Finset.mul_prod_erase L (fun p => ((p : ℚ) / ((p : ℚ) - 1))) hqL]
        exact mul_le_mul hq_le hLq_le hLq_nonneg (by norm_num)
    · have hH1 : H.card = 1 := by omega
      obtain ⟨q, hHq⟩ := Finset.card_eq_one.mp hH1
      have hqH : q ∈ H := hHq ▸ Finset.mem_singleton_self q
      have hqE : q ∈ E := (Finset.mem_filter.mp hqH).1
      have hq_ge7 : 7 ≤ q := h_ge7 q hqE
      have hq_le : ((q : ℚ) / ((q : ℚ) - 1)) ≤ ((7 : ℚ) / ((7 : ℚ) - 1)) :=
        euler_factor_le_of_le (b := 7) (by decide) hq_ge7
      have hL7 : L.card ≤ 7 := by omega
      have hL_le := tier2_euler_prod_le hL7 hL_adm
      rw [hHq, Finset.prod_singleton]
      exact mul_le_mul hq_le hL_le hL_nonneg (by norm_num)
  have h_prod_le :
      ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((3 : ℚ) / ((3 : ℚ) - 1)) * ((7 : ℚ) / ((7 : ℚ) - 1)) *
          ∏ p ∈ tier2AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [h_prod_split, mul_assoc]
    exact mul_le_mul_of_nonneg_left h_HL_le (by norm_num)
  have h_gt2 := qpn_prod_ratio_gt_two h_qpn
  linarith [tier2_euler_bound_lt_two]


end UALBF.QPN.MultiplicityBounds
