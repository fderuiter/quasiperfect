import Quasiperfect.MultiplicityBoundsLifted.Div3AndConfigB

/-!
# Lifted `div 15` Multiplicity and Divisor-Count Bounds (`τ(N) ≥ 25515`, `Ω(N) ≥ 24`)
-/

namespace UALBF.QPN.MultiplicityBounds

open Finset Nat
open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrderCert
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div3Omega22

abbrev Div15ConfigCRefuted : Prop :=
  ∀ {N q : ℕ}, IsQuasiperfect N → 3 ∣ N → 5 ∣ N → N.primeFactors.card = 7 →
    N.factorization 3 = 4 → N.factorization 5 = 6 →
    q ∈ (N.primeFactors.erase 3).erase 5 → N.factorization q = 6 →
    (∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase q, N.factorization p = 2) → False

/-- Parameterized refutation of `15 ∣ N` Config D (`3^4 * 5^16 * p_1^2 * ... * p_5^2`). -/
abbrev Div15ConfigDRefuted : Prop :=
  ∀ {N : ℕ}, IsQuasiperfect N → 3 ∣ N → 5 ∣ N → N.primeFactors.card = 7 →
    N.factorization 3 = 4 → N.factorization 5 = 16 →
    (∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) → False

/-- Parameterized refutation of `15 ∣ N` Config E (`3^12 * 5^6 * p_1^2 * ... * p_5^2`). -/
abbrev Div15ConfigERefuted : Prop :=
  ∀ {N : ℕ}, IsQuasiperfect N → 3 ∣ N → 5 ∣ N → N.primeFactors.card = 7 →
    N.factorization 3 = 12 → N.factorization 5 = 6 →
    (∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) → False

/-- Parameterized refutation of `15 ∣ N` Config F (`3^4 * 5^6 * q_1^4 * q_2^4 * p_1^2 * p_2^2 * p_3^2`). -/
abbrev Div15ConfigFRefuted : Prop :=
  ∀ {N q1 q2 : ℕ}, IsQuasiperfect N → 3 ∣ N → 5 ∣ N → N.primeFactors.card = 7 →
    N.factorization 3 = 4 → N.factorization 5 = 6 →
    q1 ∈ (N.primeFactors.erase 3).erase 5 → q2 ∈ (N.primeFactors.erase 3).erase 5 →
    q1 ≠ q2 → N.factorization q1 = 4 → N.factorization q2 = 4 →
    (∀ p ∈ (((N.primeFactors.erase 3).erase 5).erase q1).erase q2, N.factorization p = 2) → False

/-- Parameterized refutation of `15 ∣ N` 8-prime profile `(4, 6, 2^6)` (`Ω(N) = 22`). -/
abbrev Div15Omega22Refuted : Prop :=
  ∀ {N : ℕ}, IsQuasiperfect N → 3 ∣ N → 5 ∣ N → N.primeFactors.card = 8 →
    N.factorization 3 = 4 → N.factorization 5 = 6 →
    (∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) → False

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `τ(N) ≥ 25515 = 5 * 7 * 3^6`,
    parameterized by the refutations of Configs A, C, D, E, and F
    (with Config B supplied by `qpn_div15_config_b_refuted`). -/
theorem qpn_tau_ge_25515_div_15_of_refuted (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N)
    (h_div15 : Div15Omega20Refuted) (h_cfgB : Div15ConfigBRefuted)
    (h_cfgC : Div15ConfigCRefuted) (h_cfgD : Div15ConfigDRefuted)
    (h_cfgE : Div15ConfigERefuted) (h_cfgF : Div15ConfigFRefuted) :
    25515 ≤ N.divisors.card := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_e3 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hv3_4 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have hv5_6 : 6 ≤ N.factorization 5 := val_5_ge_6 h_qpn h5_mem
  have hv3 : 5 ≤ N.factorization 3 + 1 := by omega
  have hv5 : 7 ≤ N.factorization 5 + 1 := by omega
  have h7 := qpn_hagis1982_omega_bound_of_cert h_omega h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  set R := (N.primeFactors.erase 3).erase 5
  have hR_sub : R ⊆ N.primeFactors :=
    Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem]; omega
  rw [Nat.card_divisors h_qpn.1.ne',
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
      ← Finset.mul_prod_erase (N.primeFactors.erase 3) (fun p => N.factorization p + 1) h5_e3]
  have h_rest := prod_three_pow_le h_qpn hR_sub
  by_cases h8 : 8 ≤ N.primeFactors.card
  · have hR6 : 6 ≤ R.card := by
      rw [Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem]; omega
    exact le_trans (by norm_num : 25515 ≤ 5 * (7 * 3 ^ 6))
      (Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5 (le_trans (Nat.pow_le_pow_right (by omega) hR6) h_rest)))
  push Not at h8
  have hcard7 : N.primeFactors.card = 7 := by omega
  by_cases hv3_ne4 : N.factorization 3 ≠ 4
  · by_cases hv3_ne12 : N.factorization 3 ≠ 12
    · have hv3_28 := val_3_ne_4_ne_12_imp_ge_28 h_qpn h3_mem hv3_ne4 hv3_ne12
      exact le_trans (by norm_num : 25515 ≤ 29 * (7 * 3 ^ 5))
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hv5
          (le_trans (Nat.pow_le_pow_right (by omega) hR_card) h_rest)))
    push Not at hv3_ne12
    by_cases hv5_ne6 : N.factorization 5 ≠ 6
    · have hv5_16 := val_5_ne_6_imp_ge_16 h_qpn h5_mem hv5_ne6
      exact le_trans (by norm_num : 25515 ≤ 13 * (17 * 3 ^ 5))
        (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
          (le_trans (Nat.pow_le_pow_right (by omega) hR_card) h_rest)))
    push Not at hv5_ne6
    by_cases hall2 : ∀ p ∈ R, N.factorization p = 2
    · exact absurd (h_cfgE h_qpn h3 h5 hcard7 hv3_ne12 hv5_ne6 hall2) id
    push Not at hall2
    obtain ⟨q, hqR, hvq_ne2⟩ := hall2
    have hvq_ge2 := qpn_factorization_ge_two h_qpn (hR_sub hqR)
    have hvq_ge4 : 4 ≤ N.factorization q := by obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q; omega
    rw [← Finset.mul_prod_erase R (fun p => N.factorization p + 1) hqR]
    have hRq_card : 4 ≤ (R.erase q).card := by rw [Finset.card_erase_of_mem hqR]; omega
    exact le_trans (by norm_num : 25515 ≤ 13 * (7 * (5 * 3 ^ 4)))
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hv5 (Nat.mul_le_mul (by omega)
        (le_trans (Nat.pow_le_pow_right (by omega) hRq_card)
          (prod_three_pow_le h_qpn (Finset.Subset.trans (Finset.erase_subset _ _) hR_sub))))))
  push Not at hv3_ne4
  by_cases hv5_ne6 : N.factorization 5 ≠ 6
  · by_cases hv5_ne16 : N.factorization 5 ≠ 16
    · have hv5_22 := val_5_ne_6_ne_16_imp_ge_22 h_qpn h5_mem hv5_ne6 hv5_ne16
      exact le_trans (by norm_num : 25515 ≤ 5 * (23 * 3 ^ 5))
        (Nat.mul_le_mul hv3 (Nat.mul_le_mul (by omega)
          (le_trans (Nat.pow_le_pow_right (by omega) hR_card) h_rest)))
    push Not at hv5_ne16
    by_cases hall2 : ∀ p ∈ R, N.factorization p = 2
    · exact absurd (h_cfgD h_qpn h3 h5 hcard7 hv3_ne4 hv5_ne16 hall2) id
    push Not at hall2
    obtain ⟨q, hqR, hvq_ne2⟩ := hall2
    have hvq_ge2 := qpn_factorization_ge_two h_qpn (hR_sub hqR)
    have hvq_ge4 : 4 ≤ N.factorization q := by obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q; omega
    rw [← Finset.mul_prod_erase R (fun p => N.factorization p + 1) hqR]
    have hRq_card : 4 ≤ (R.erase q).card := by rw [Finset.card_erase_of_mem hqR]; omega
    exact le_trans (by norm_num : 25515 ≤ 5 * (17 * (5 * 3 ^ 4)))
      (Nat.mul_le_mul hv3 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
        (le_trans (Nat.pow_le_pow_right (by omega) hRq_card)
          (prod_three_pow_le h_qpn (Finset.Subset.trans (Finset.erase_subset _ _) hR_sub))))))
  push Not at hv5_ne6
  by_cases hall2 : ∀ p ∈ R, N.factorization p = 2
  · exact absurd (h_div15 h_qpn h3_mem h5_mem hcard7 hv3_ne4 hv5_ne6 hall2) id
  push Not at hall2
  obtain ⟨q, hqR, hvq_ne2⟩ := hall2
  have hvq_ge2 := qpn_factorization_ge_two h_qpn (hR_sub hqR)
  have hvq_even := qpn_factorization_even h_qpn q
  have hvq_ge4 : 4 ≤ N.factorization q := by obtain ⟨k, hk⟩ := hvq_even; omega
  rw [← Finset.mul_prod_erase R (fun p => N.factorization p + 1) hqR]
  have hRq_sub : R.erase q ⊆ N.primeFactors := Finset.Subset.trans (Finset.erase_subset _ _) hR_sub
  have hRq_card : 4 ≤ (R.erase q).card := by rw [Finset.card_erase_of_mem hqR]; omega
  by_cases hvq_ne4 : N.factorization q ≠ 4
  · by_cases hvq_ne6 : N.factorization q ≠ 6
    · have hvq_ge8 : 8 ≤ N.factorization q := by obtain ⟨k, hk⟩ := hvq_even; omega
      exact le_trans (by norm_num : 25515 ≤ 5 * (7 * (9 * 3 ^ 4)))
        (Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5 (Nat.mul_le_mul (by omega)
          (le_trans (Nat.pow_le_pow_right (by omega) hRq_card) (prod_three_pow_le h_qpn hRq_sub)))))
    push Not at hvq_ne6
    by_cases hrest2 : ∀ p ∈ R.erase q, N.factorization p = 2
    · exact absurd (h_cfgC h_qpn h3 h5 hcard7 hv3_ne4 hv5_ne6 hqR hvq_ne6 hrest2) id
    push Not at hrest2
    obtain ⟨r, hrRq, hvr_ne2⟩ := hrest2
    have hvr_ge2 := qpn_factorization_ge_two h_qpn (hRq_sub hrRq)
    have hvr_ge4 : 4 ≤ N.factorization r := by obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn r; omega
    rw [← Finset.mul_prod_erase (R.erase q) (fun p => N.factorization p + 1) hrRq]
    have hRqr_card : 3 ≤ ((R.erase q).erase r).card := by rw [Finset.card_erase_of_mem hrRq]; omega
    exact le_trans (by norm_num : 25515 ≤ 5 * (7 * (7 * (5 * 3 ^ 3))))
      (Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
        (le_trans (Nat.pow_le_pow_right (by omega) hRqr_card)
          (prod_three_pow_le h_qpn (Finset.Subset.trans (Finset.erase_subset _ _) hRq_sub)))))))
  push Not at hvq_ne4
  by_cases hrest2 : ∀ p ∈ R.erase q, N.factorization p = 2
  · exact absurd (h_cfgB h_qpn h3 h5 hcard7 hv3_ne4 hv5_ne6 hqR hvq_ne4 hrest2) id
  push Not at hrest2
  obtain ⟨r, hrRq, hvr_ne2⟩ := hrest2
  have hvr_ge2 := qpn_factorization_ge_two h_qpn (hRq_sub hrRq)
  have hvr_even := qpn_factorization_even h_qpn r
  have hvr_ge4 : 4 ≤ N.factorization r := by obtain ⟨k, hk⟩ := hvr_even; omega
  rw [← Finset.mul_prod_erase (R.erase q) (fun p => N.factorization p + 1) hrRq]
  have hRqr_sub : (R.erase q).erase r ⊆ N.primeFactors :=
    Finset.Subset.trans (Finset.erase_subset _ _) hRq_sub
  have hRqr_card : 3 ≤ ((R.erase q).erase r).card := by rw [Finset.card_erase_of_mem hrRq]; omega
  by_cases hvr_ne4 : N.factorization r ≠ 4
  · have hvr_ge6 : 6 ≤ N.factorization r := by obtain ⟨k, hk⟩ := hvr_even; omega
    exact le_trans (by norm_num : 25515 ≤ 5 * (7 * (5 * (7 * 3 ^ 3))))
      (Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
        (le_trans (Nat.pow_le_pow_right (by omega) hRqr_card) (prod_three_pow_le h_qpn hRqr_sub))))))
  push Not at hvr_ne4
  by_cases hrest3 : ∀ p ∈ (R.erase q).erase r, N.factorization p = 2
  · have hrR : r ∈ R := Finset.mem_of_mem_erase hrRq
    have hqr : q ≠ r := (Finset.mem_erase.mp hrRq).1.symm
    exact absurd (h_cfgF h_qpn h3 h5 hcard7 hv3_ne4 hv5_ne6 hqR hrR hqr hvq_ne4 hvr_ne4 hrest3) id
  push Not at hrest3
  obtain ⟨s, hsRqr, hvs_ne2⟩ := hrest3
  have hvs_ge2 := qpn_factorization_ge_two h_qpn (hRqr_sub hsRqr)
  have hvs_ge4 : 4 ≤ N.factorization s := by obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn s; omega
  rw [← Finset.mul_prod_erase ((R.erase q).erase r) (fun p => N.factorization p + 1) hsRqr]
  have hRqrs_card : 2 ≤ (((R.erase q).erase r).erase s).card := by
    rw [Finset.card_erase_of_mem hsRqr]; omega
  exact le_trans (by norm_num : 25515 ≤ 5 * (7 * (5 * (5 * (5 * 3 ^ 2)))))
    (Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5 (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
        (le_trans (Nat.pow_le_pow_right (by omega) hRqrs_card)
          (prod_three_pow_le h_qpn (Finset.Subset.trans (Finset.erase_subset _ _) hRqr_sub))))))))

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `Ω(N) ≥ 24`,
    parameterized by the refutations of `(4, 6, 2^5)` and `(4, 6, 2^6)`
    (with Config B `(4, 6, 4, 2^4)` supplied by `qpn_div15_config_b_refuted`). -/
theorem qpn_bigOmega_ge_24_div_15_of_refuted (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N)
    (h_div15 : Div15Omega20Refuted) (h_cfgB : Div15ConfigBRefuted) (h_om22 : Div15Omega22Refuted) :
    24 ≤ N.factorization.sum (fun _ k => k) := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_e3 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hv3_4 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have hv5_6 : 6 ≤ N.factorization 5 := val_5_ge_6 h_qpn h5_mem
  have h7 := qpn_hagis1982_omega_bound_of_cert h_omega h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  set R := (N.primeFactors.erase 3).erase 5
  have hR_sub : R ⊆ N.primeFactors :=
    Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem]; omega
  have hsum_eq : N.factorization.sum (fun _ k => k) = ∑ p ∈ N.primeFactors, N.factorization p := rfl
  rw [hsum_eq, ← Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem,
      ← Finset.add_sum_erase (N.primeFactors.erase 3) (fun p => N.factorization p) h5_e3]
  change 24 ≤ N.factorization 3 + (N.factorization 5 + ∑ p ∈ R, N.factorization p)
  have hR_sum := sum_two_mul_le h_qpn hR_sub
  by_cases h9 : 9 ≤ N.primeFactors.card
  · have hR7 : 7 ≤ R.card := by
      rw [Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem]; omega
    omega
  by_cases hv3_ne4 : N.factorization 3 ≠ 4
  · have := val_3_ne_4_imp_ge_12 h_qpn h3_mem hv3_ne4; omega
  by_cases hv5_ne6 : N.factorization 5 ≠ 6
  · have := val_5_ne_6_imp_ge_16 h_qpn h5_mem hv5_ne6; omega
  push Not at h9 hv3_ne4 hv5_ne6
  by_cases hcard8 : N.primeFactors.card = 8
  · have hR6 : R.card = 6 := by
      rw [Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem]; omega
    by_cases hall2 : ∀ p ∈ R, N.factorization p = 2
    · exact absurd (h_om22 h_qpn h3 h5 hcard8 hv3_ne4 hv5_ne6 hall2) id
    push Not at hall2
    obtain ⟨q, hqR, hvq_ne2⟩ := hall2
    have hvq_ge2 := qpn_factorization_ge_two h_qpn (hR_sub hqR)
    have hvq_ge4 : 4 ≤ N.factorization q := by obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q; omega
    rw [← Finset.add_sum_erase R (fun p => N.factorization p) hqR]
    have hRq_sum := sum_two_mul_le h_qpn (Finset.Subset.trans (Finset.erase_subset q R) hR_sub)
    have hRq_card : (R.erase q).card = 5 := by rw [Finset.card_erase_of_mem hqR, hR6]
    omega
  have hcard7 : N.primeFactors.card = 7 := by omega
  have hR5 : R.card = 5 := by
    rw [Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem]; omega
  by_cases hall2 : ∀ p ∈ R, N.factorization p = 2
  · exact absurd (h_div15 h_qpn h3_mem h5_mem hcard7 hv3_ne4 hv5_ne6 hall2) id
  push Not at hall2
  obtain ⟨q, hqR, hvq_ne2⟩ := hall2
  have hvq_ge2 := qpn_factorization_ge_two h_qpn (hR_sub hqR)
  have hvq_even := qpn_factorization_even h_qpn q
  have hvq_ge4 : 4 ≤ N.factorization q := by obtain ⟨k, hk⟩ := hvq_even; omega
  rw [← Finset.add_sum_erase R (fun p => N.factorization p) hqR]
  have hRq_sub : R.erase q ⊆ N.primeFactors := Finset.Subset.trans (Finset.erase_subset _ _) hR_sub
  have hRq_sum := sum_two_mul_le h_qpn hRq_sub
  have hRq_card : (R.erase q).card = 4 := by rw [Finset.card_erase_of_mem hqR, hR5]
  by_cases hvq_ne4 : N.factorization q ≠ 4
  · have hvq_ge6 : 6 ≤ N.factorization q := by obtain ⟨k, hk⟩ := hvq_even; omega
    omega
  push Not at hvq_ne4
  by_cases hrest2 : ∀ p ∈ R.erase q, N.factorization p = 2
  · exact absurd (h_cfgB h_qpn h3 h5 hcard7 hv3_ne4 hv5_ne6 hqR hvq_ne4 hrest2) id
  push Not at hrest2
  obtain ⟨r, hrRq, hvr_ne2⟩ := hrest2
  have hvr_ge2 := qpn_factorization_ge_two h_qpn (hRq_sub hrRq)
  have hvr_ge4 : 4 ≤ N.factorization r := by obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn r; omega
  rw [← Finset.add_sum_erase (R.erase q) (fun p => N.factorization p) hrRq]
  have hRqr_sum := sum_two_mul_le h_qpn (Finset.Subset.trans (Finset.erase_subset r (R.erase q)) hRq_sub)
  have hRqr_card : ((R.erase q).erase r).card = 3 := by rw [Finset.card_erase_of_mem hrRq, hRq_card]
  omega

end UALBF.QPN.MultiplicityBounds
