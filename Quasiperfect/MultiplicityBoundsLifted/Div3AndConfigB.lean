import Quasiperfect.MultiplicityBounds
import Quasiperfect.Kernel.Div15ConfigBVerifier
import Quasiperfect.Kernel.Div3Omega22Verifier
/-!
# Lifted Multiplicity and Divisor-Count Lower Bounds (`τ(N) ≥ 19,845`, `Ω(N) ≥ 24`)

Combines the pure-kernel refutations of:
- `15 ∣ N` Config B (`qpn_div15_config_b_refuted`, `N = 3^4 * 5^6 * q^4 * p_1^2 * ... * p_4^2`),
- `3 ∣ N` all-square `ω(N) = 10` (`qpn_div3_omega10_all_sq_refuted`), and
- `3 ∣ N, 5 ∤ N, ω(N) = 8, Ω(N) = 22` (`qpn_div3_not_div5_omega8_bigOmega22_refuted`)

to prove:
1. `theorem qpn_tau_ge_19845_div_15_of_refuted`: `19845 ≤ τ(N)` whenever `15 ∣ N`,
   parameterized by `Div15Omega20Refuted` (instantiated unconditionally in
   `QuasiperfectCerts/MultiplicityBoundsCert.lean`).
2. `theorem qpn_bigOmega_ge_24_div_3_not_div_5_of_omega`: `24 ≤ Ω(N)` whenever
   `3 ∣ N`, `¬(5 ∣ N)`, and `8 ≤ ω(N)`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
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

lemma prod_three_pow_le {N : ℕ} (h_qpn : IsQuasiperfect N) {S : Finset ℕ}
    (hS : S ⊆ N.primeFactors) :
    3 ^ S.card ≤ ∏ p ∈ S, (N.factorization p + 1) := by
  calc 3 ^ S.card = ∏ _p ∈ S, 3 := by simp
    _ ≤ ∏ p ∈ S, (N.factorization p + 1) := Finset.prod_le_prod' fun p hp => by
        have := qpn_factorization_ge_two h_qpn (hS hp)
        omega

lemma sum_two_mul_le {N : ℕ} (h_qpn : IsQuasiperfect N) {S : Finset ℕ}
    (hS : S ⊆ N.primeFactors) :
    2 * S.card ≤ ∑ p ∈ S, N.factorization p := by
  calc 2 * S.card = ∑ _p ∈ S, 2 := by simp [mul_comm]
    _ ≤ ∑ p ∈ S, N.factorization p := Finset.sum_le_sum fun p hp =>
        qpn_factorization_ge_two h_qpn (hS hp)

/-- Parameterized refutation of `15 ∣ N` Config B (`3^4 * 5^6 * q^4 * p_1^2 * ... * p_4^2`). -/
abbrev Div15ConfigBRefuted : Prop :=
  ∀ {N q : ℕ}, IsQuasiperfect N → 3 ∣ N → 5 ∣ N → N.primeFactors.card = 7 →
    N.factorization 3 = 4 → N.factorization 5 = 6 →
    q ∈ (N.primeFactors.erase 3).erase 5 → N.factorization q = 4 →
    (∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase q, N.factorization p = 2) → False

/-- Parameterized refutation of `3 ∣ N, 5 ∤ N, ω(N) = 8, Ω(N) = 22`. -/
abbrev Div3Omega22Refuted : Prop :=
  ∀ {N q1 q2 : ℕ}, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → N.primeFactors.card = 8 →
    N.factorization 3 = 4 → q1 ∈ N.primeFactors.erase 3 → q2 ∈ N.primeFactors.erase 3 →
    q1 ≠ q2 → N.factorization q1 = 4 → N.factorization q2 = 4 →
    (∀ p ∈ ((N.primeFactors.erase 3).erase q1).erase q2, N.factorization p = 2) → False

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `τ(N) ≥ 19845 = 5 * 7 * 7 * 3^4`,
    parameterized by `Div15Omega20Refuted` and `Div15ConfigBRefuted`.
    Every subcase escaping both the minimal configuration `(3^4 * 5^6 * p_1^2 * ... * p_5^2)`
    and Config B `(3^4 * 5^6 * q^4 * p_1^2 * ... * p_4^2)` satisfies
    `τ(N) ≥ min(5*7*3^6, 13*7*3^5, 5*17*3^5, 5*7*7*3^4, 5*7*5*5*3^3) = 19845`. -/
theorem qpn_tau_ge_19845_div_15_of_refuted (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N)
    (h_div15 : Div15Omega20Refuted) (h_cfgB : Div15ConfigBRefuted) :
    19845 ≤ N.divisors.card := by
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
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem]; omega
  have hcard_div : N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1) :=
    Nat.card_divisors h_qpn.1.ne'
  rw [hcard_div,
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
      ← Finset.mul_prod_erase (N.primeFactors.erase 3) (fun p => N.factorization p + 1) h5_e3]
  have hR_sub : R ⊆ N.primeFactors :=
    Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have h_rest := prod_three_pow_le h_qpn hR_sub
  by_cases h8 : 8 ≤ N.primeFactors.card
  · have hR6 : 6 ≤ R.card := by
      rw [Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem]; omega
    have h_mul := Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5
      (le_trans (Nat.pow_le_pow_right (by omega) hR6) h_rest))
    exact le_trans (by norm_num : 19845 ≤ 5 * (7 * 3 ^ 6)) h_mul
  by_cases hv3_ne : N.factorization 3 ≠ 4
  · have hv3_12 := val_3_ne_4_imp_ge_12 h_qpn h3_mem hv3_ne
    have h_mul := Nat.mul_le_mul (by omega : 13 ≤ N.factorization 3 + 1)
      (Nat.mul_le_mul hv5 (le_trans (Nat.pow_le_pow_right (by omega) hR_card) h_rest))
    exact le_trans (by norm_num : 19845 ≤ 13 * (7 * 3 ^ 5)) h_mul
  by_cases hv5_ne : N.factorization 5 ≠ 6
  · have hv5_16 := val_5_ne_6_imp_ge_16 h_qpn h5_mem hv5_ne
    have h_mul := Nat.mul_le_mul hv3
      (Nat.mul_le_mul (by omega : 17 ≤ N.factorization 5 + 1)
        (le_trans (Nat.pow_le_pow_right (by omega) hR_card) h_rest))
    exact le_trans (by norm_num : 19845 ≤ 5 * (17 * 3 ^ 5)) h_mul
  push Not at h8 hv3_ne hv5_ne
  have hcard7 : N.primeFactors.card = 7 := by omega
  by_cases hall2 : ∀ p ∈ R, N.factorization p = 2
  · exact absurd (h_div15 h_qpn h3_mem h5_mem hcard7 hv3_ne hv5_ne hall2) id
  push Not at hall2
  obtain ⟨q, hqR, hvq_ne2⟩ := hall2
  have hq_pf : q ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hqR)
  have hvq_ge2 : 2 ≤ N.factorization q := qpn_factorization_ge_two h_qpn hq_pf
  have hvq_even : 2 ∣ N.factorization q := qpn_factorization_even h_qpn q
  have hvq_ge4 : 4 ≤ N.factorization q := by obtain ⟨k, hk⟩ := hvq_even; omega
  rw [← Finset.mul_prod_erase R (fun p => N.factorization p + 1) hqR]
  have hRq_card : 4 ≤ (R.erase q).card := by rw [Finset.card_erase_of_mem hqR]; omega
  by_cases hvq_ne4 : N.factorization q ≠ 4
  · have hvq_ge6 : 6 ≤ N.factorization q := by obtain ⟨k, hk⟩ := hvq_even; omega
    have h_rest_q := prod_three_pow_le h_qpn (Finset.Subset.trans (Finset.erase_subset q R) hR_sub)
    have h_mul := Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5
      (Nat.mul_le_mul (by omega : 7 ≤ N.factorization q + 1)
        (le_trans (Nat.pow_le_pow_right (by omega) hRq_card) h_rest_q)))
    exact le_trans (by norm_num : 19845 ≤ 5 * (7 * (7 * 3 ^ 4))) h_mul
  push Not at hvq_ne4
  by_cases hrest2 : ∀ p ∈ R.erase q, N.factorization p = 2
  · exact absurd (h_cfgB h_qpn h3 h5 hcard7 hv3_ne hv5_ne hqR hvq_ne4 hrest2) id
  push Not at hrest2
  obtain ⟨r, hrRq, hvr_ne2⟩ := hrest2
  have hr_pf : r ∈ N.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrRq))
  have hvr_ge2 : 2 ≤ N.factorization r := qpn_factorization_ge_two h_qpn hr_pf
  have hvr_even : 2 ∣ N.factorization r := qpn_factorization_even h_qpn r
  have hvr_ge4 : 4 ≤ N.factorization r := by obtain ⟨k, hk⟩ := hvr_even; omega
  rw [← Finset.mul_prod_erase (R.erase q) (fun p => N.factorization p + 1) hrRq]
  have hRqr_card : 3 ≤ ((R.erase q).erase r).card := by rw [Finset.card_erase_of_mem hrRq]; omega
  have h_rest_qr := prod_three_pow_le h_qpn
    (Finset.Subset.trans (Finset.erase_subset r (R.erase q))
      (Finset.Subset.trans (Finset.erase_subset q R) hR_sub))
  have h_mul := Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5
    (Nat.mul_le_mul (by omega : 5 ≤ N.factorization q + 1)
      (Nat.mul_le_mul (by omega : 5 ≤ N.factorization r + 1)
        (le_trans (Nat.pow_le_pow_right (by omega) hRqr_card) h_rest_qr))))
  exact le_trans (by norm_num : 19845 ≤ 5 * (7 * (5 * (5 * 3 ^ 3)))) h_mul

/-- Branch `3 ∣ N` and `¬(5 ∣ N)`: `Ω(N) ≥ 24`, parameterized by `ω(N) ≥ 8`.
    - `ω(N) ≥ 11`: `4 + 10 * 2 = 24`.
    - `ω(N) = 10`: all-square refuted by `qpn_div3_omega10_all_sq_refuted`; any bump gives `≥ 24`.
    - `ω(N) = 9`: `qpn_div_3_not_div_5_two_high_exp_of_omega_le_9` gives `4 + 4 + 4 + 6 * 2 = 24`.
    - `ω(N) = 8`: minimal `(4, 4, 4, 2^5)` refuted by `qpn_div3_not_div5_omega8_bigOmega22_refuted`;
      any bump gives `≥ 24`. -/
theorem qpn_bigOmega_ge_24_div_3_not_div_5_of_omega
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) (h8 : 8 ≤ N.primeFactors.card)
    (h_div3_om22 : Div3Omega22Refuted) :
    24 ≤ N.factorization.sum (fun _ k => k) := by
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hv3 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have hv3_even : 2 ∣ N.factorization 3 := qpn_factorization_even h_qpn 3
  have hsum_eq : N.factorization.sum (fun _ k => k) = ∑ p ∈ N.primeFactors, N.factorization p := rfl
  rw [hsum_eq, ← Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem]
  set E := N.primeFactors.erase 3
  have hE_sum : 2 * E.card ≤ ∑ p ∈ E, N.factorization p :=
    sum_two_mul_le h_qpn (Finset.erase_subset 3 N.primeFactors)
  change 24 ≤ N.factorization 3 + ∑ p ∈ E, N.factorization p
  by_cases h11 : 11 ≤ N.primeFactors.card
  · have hE10 : 10 ≤ E.card := by rw [Finset.card_erase_of_mem h3_mem]; omega
    omega
  by_cases h10 : N.primeFactors.card = 10
  · have hE9 : E.card = 9 := by rw [Finset.card_erase_of_mem h3_mem]; omega
    by_cases hv3_ne4 : N.factorization 3 ≠ 4
    · have : 6 ≤ N.factorization 3 := by obtain ⟨k, hk⟩ := hv3_even; omega
      omega
    by_cases hall2 : ∀ p ∈ E, N.factorization p = 2
    · exact absurd (qpn_div3_omega10_all_sq_refuted h_floor h_qpn h3 h10 hall2) id
    push Not at hall2
    obtain ⟨q, hqE, hvq_ne2⟩ := hall2
    have hvq_ge2 := qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hqE)
    have hvq_ge4 : 4 ≤ N.factorization q := by
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q; omega
    rw [← Finset.add_sum_erase E (fun p => N.factorization p) hqE]
    have hEq_sum := sum_two_mul_le h_qpn
      (Finset.Subset.trans (Finset.erase_subset q E) (Finset.erase_subset 3 N.primeFactors))
    have hEq_card : (E.erase q).card = 8 := by rw [Finset.card_erase_of_mem hqE, hE9]
    omega
  -- Now ω(N) ∈ {8, 9}
  have h_le9 : N.primeFactors.card ≤ 9 := by omega
  have h_high2 := qpn_div_3_not_div_5_two_high_exp_of_omega_le_9 h_floor h_qpn h3 h5 h_le9
  set H := E.filter (fun p => 4 ≤ N.factorization p)
  obtain ⟨q1, hq1H, q2, hq2H, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
  have hq1E : q1 ∈ E := (Finset.mem_filter.mp hq1H).1
  have hvq1 : 4 ≤ N.factorization q1 := (Finset.mem_filter.mp hq1H).2
  have hq2E : q2 ∈ E := (Finset.mem_filter.mp hq2H).1
  have hvq2 : 4 ≤ N.factorization q2 := (Finset.mem_filter.mp hq2H).2
  have hq2_e1 : q2 ∈ E.erase q1 := Finset.mem_erase.mpr ⟨hq12.symm, hq2E⟩
  set R := (E.erase q1).erase q2
  rw [← Finset.add_sum_erase E (fun p => N.factorization p) hq1E,
      ← Finset.add_sum_erase (E.erase q1) (fun p => N.factorization p) hq2_e1]
  change 24 ≤ N.factorization 3 + (N.factorization q1 + (N.factorization q2 + ∑ p ∈ R, N.factorization p))
  have hR_sub : R ⊆ N.primeFactors :=
    Finset.Subset.trans (Finset.erase_subset _ _)
      (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))
  have hR_sum := sum_two_mul_le h_qpn hR_sub
  by_cases h9 : N.primeFactors.card = 9
  · have hR6 : R.card = 6 := by
      rw [Finset.card_erase_of_mem hq2_e1, Finset.card_erase_of_mem hq1E,
          Finset.card_erase_of_mem h3_mem]; omega
    omega
  -- Now ω(N) = 8
  have hcard8 : N.primeFactors.card = 8 := by omega
  have hR5 : R.card = 5 := by
    rw [Finset.card_erase_of_mem hq2_e1, Finset.card_erase_of_mem hq1E,
        Finset.card_erase_of_mem h3_mem]; omega
  by_cases hv3_ne4 : N.factorization 3 ≠ 4
  · have : 6 ≤ N.factorization 3 := by obtain ⟨k, hk⟩ := hv3_even; omega
    omega
  by_cases hvq1_ne4 : N.factorization q1 ≠ 4
  · have : 6 ≤ N.factorization q1 := by
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q1; omega
    omega
  by_cases hvq2_ne4 : N.factorization q2 ≠ 4
  · have : 6 ≤ N.factorization q2 := by
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q2; omega
    omega
  push Not at hv3_ne4 hvq1_ne4 hvq2_ne4
  by_cases hrest2 : ∀ p ∈ R, N.factorization p = 2
  · exact absurd
      (h_div3_om22 h_qpn h3 h5 hcard8 hv3_ne4
        hq1E hq2E hq12 hvq1_ne4 hvq2_ne4 hrest2) id
  push Not at hrest2
  obtain ⟨r, hrR, hvr_ne2⟩ := hrest2
  have hr_pf : r ∈ N.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrR))
  have hvr_ge2 := qpn_factorization_ge_two h_qpn hr_pf
  have hvr_ge4 : 4 ≤ N.factorization r := by
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn r; omega
  rw [← Finset.add_sum_erase R (fun p => N.factorization p) hrR]
  have hRr_sum := sum_two_mul_le h_qpn (Finset.Subset.trans (Finset.erase_subset r R) hR_sub)
  have hRr_card : (R.erase r).card = 4 := by rw [Finset.card_erase_of_mem hrR, hR5]
  omega

end UALBF.QPN.MultiplicityBounds
