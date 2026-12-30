import Quasiperfect.MultiplicityBounds.Tier2Euler

/-!
# `Ω(N)` Multiplicity Lower Bounds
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

/-! ### Part 3: `Ω(N)` Bounds -/

lemma exactVal_of_fac_eq {N p k : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (hfac : N.factorization p = k) :
    ExactValuation p k N := by
  refine ⟨?_, ?_⟩
  · rw [← hfac]; exact Nat.ordProj_dvd N p
  · intro hnext
    have hle : k + 1 ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN).mp hnext
    omega

/-- **QuadFormNeg2 Valuation-Bump Lemma for `15 ∣ N`**:
    for any obstructed small prime `q ∈ {7, 11, 13, 19, 23, 29, 31, 37, 43}` dividing a
    quasiperfect number `N` with `15 ∣ N`, the pure-kernel `QuadFormNeg2BottleneckCerts`
    obstruction certificates force an explicit valuation bump:
    `12 ≤ v_3(N) ∨ 16 ≤ v_5(N) ∨ 4 ≤ v_q(N)`. -/
theorem qpn_div15_small_prime_valuation_bump_of_cert
    (h_obs : UALBF.Certificate.QuadFormNeg2BottleneckCerts.QuadFormNeg2ObstructedPrimesRefuted)
    {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h15 : 15 ∣ N) (hq_dvd : q ∣ N)
    (hq_mem : q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨
      q = 42 + 1) :
    12 ≤ N.factorization 3 ∨ 16 ≤ N.factorization 5 ∨ 4 ≤ N.factorization q := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hv3_lt, hv5_lt, hvq_lt⟩ := hnone
  have hN : N ≠ 0 := h_qpn.1.ne'
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans (by decide : 3 ∣ 15) h15, hN⟩
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, dvd_trans (by decide : 5 ∣ 15) h15, hN⟩
  have hv3 : N.factorization 3 = 4 := by
    by_contra hne
    have := val_3_ne_4_imp_ge_12 h_qpn h3_mem hne
    omega
  have hv5 : N.factorization 5 = 6 := by
    by_contra hne
    have := val_5_ne_6_imp_ge_16 h_qpn h5_mem hne
    omega
  have h3e : ExactValuation 3 4 N := exactVal_of_fac_eq hN (by decide) hv3
  have h5e : ExactValuation 5 6 N := exactVal_of_fac_eq hN (by decide) hv5
  have hq_prime : q.Prime := by
    rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hq_pf : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, hN⟩
  have hvq : N.factorization q = 2 := by
    have hge2 := qpn_factorization_ge_two h_qpn hq_pf
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q
    omega
  obtain ⟨h7875, h12375, h14625, h21375, h25875, h32625, h34875, h41625, h48375⟩ := h_obs
  open UALBF.Certificate.QuadFormNeg2BottleneckCerts in
  rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 7) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h7875 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 11) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h12375 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 13) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h14625 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 19) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h21375 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 23) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h25875 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 29) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h32625 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 31) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h34875 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 37) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h41625 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime (42 + 1)) (by decide)
      h3e h5e (exactVal_of_fac_eq hN (by decide) hvq)
    exact h48375 h_qpn hq.1 hq.2

/-- Direct `Ω(N) ≥ 22` lower bound for `15 ∣ N` whenever any obstructed small prime
    `q ∈ {7, 11, 13, 19, 23, 29, 31, 37, 43}` divides `N`, parameterized on
    `QuadFormNeg2ObstructedPrimesRefuted` (instantiated unconditionally in
    `QuasiperfectCerts/MultiplicityBoundsCert.lean`). -/
theorem qpn_bigOmega_ge_22_div_15_of_small_prime_of_cert
    (h_omega : OmegaBoundsHyp)
    (h_obs : UALBF.Certificate.QuadFormNeg2BottleneckCerts.QuadFormNeg2ObstructedPrimesRefuted)
    {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h15 : 15 ∣ N) (hq_dvd : q ∣ N)
    (hq_mem : q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨
      q = 42 + 1) :
    22 ≤ N.factorization.sum (fun _ k => k) := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_mem_erase : 5 ∈ N.primeFactors.erase 3 :=
    Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hv3 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have hv5 : 6 ≤ N.factorization 5 := val_5_ge_6 h_qpn h5_mem
  have h7 := qpn_hagis1982_omega_bound_of_cert h_omega h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  set R := (N.primeFactors.erase 3).erase 5
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3_mem]
    omega
  have h_sum_split :
      N.factorization.sum (fun _ k => k) =
        N.factorization 3 + N.factorization 5 + ∑ p ∈ R, N.factorization p := by
    change ∑ p ∈ N.primeFactors, N.factorization p =
      N.factorization 3 + N.factorization 5 + ∑ p ∈ R, N.factorization p
    rw [← Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem,
        ← Finset.add_sum_erase (N.primeFactors.erase 3) (fun p => N.factorization p) h5_mem_erase]
    dsimp only [R]
    omega
  have h_rest : 2 * R.card ≤ ∑ p ∈ R, N.factorization p := by
    calc 2 * R.card
        = ∑ _p ∈ R, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ R, N.factorization p :=
          Finset.sum_le_sum fun p hp =>
            qpn_factorization_ge_two h_qpn
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  rcases qpn_div15_small_prime_valuation_bump_of_cert h_obs h_qpn h15 hq_dvd hq_mem with
      hv3_12 | hv5_16 | hvq_4
  · omega
  · omega
  · have hq_prime : q.Prime := by
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hq_ne3 : q ≠ 3 := by
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hq_ne5 : q ≠ 5 := by
      rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hqR : q ∈ R := Finset.mem_erase.mpr ⟨hq_ne5, Finset.mem_erase.mpr ⟨hq_ne3,
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, h_qpn.1.ne'⟩⟩⟩
    have hq_split :
        ∑ p ∈ R, N.factorization p = N.factorization q + ∑ p ∈ R.erase q, N.factorization p :=
      (Finset.add_sum_erase R (fun p => N.factorization p) hqR).symm
    have hRq_card : 4 ≤ (R.erase q).card := by
      rw [Finset.card_erase_of_mem hqR]; omega
    have h_rest_q : 2 * (R.erase q).card ≤ ∑ p ∈ R.erase q, N.factorization p := by
      calc 2 * (R.erase q).card
          = ∑ _p ∈ R.erase q, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ R.erase q, N.factorization p :=
            Finset.sum_le_sum fun p hp =>
              qpn_factorization_ge_two h_qpn
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
    omega

/-- Structural dichotomy for `15 ∣ N`: every quasiperfect number divisible by `15`
    escapes the minimal 7-prime configuration (`ω = 7, v_3 = 4, v_5 = 6, v_p = 2`
    for all five remaining primes), parameterized by the `Div15Omega20Refuted` hypothesis. -/
lemma qpn_div_15_not_minimal_config (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N)
    (h_div15 : Div15Omega20Refuted) :
    8 ≤ N.primeFactors.card ∨
    12 ≤ N.factorization 3 ∨
    16 ≤ N.factorization 5 ∨
    ∃ p ∈ (N.primeFactors.erase 3).erase 5, 4 ≤ N.factorization p := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hcard_lt, hv3_lt, hv5_lt, hrest_lt⟩ := hnone
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h7 := qpn_hagis1982_omega_bound_of_cert h_omega h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  have hcard : N.primeFactors.card = 7 := by omega
  have hv3 : N.factorization 3 = 4 := by
    by_contra hne
    have := val_3_ne_4_imp_ge_12 h_qpn h3_mem hne
    omega
  have hv5 : N.factorization 5 = 6 := by
    by_contra hne
    have := val_5_ne_6_imp_ge_16 h_qpn h5_mem hne
    omega
  have hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2 := by
    intro p hp
    have hp_pf : p ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hge2 := qpn_factorization_ge_two h_qpn hp_pf
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
    have hlt4 := hrest_lt p hp
    omega
  exact h_div15 h_qpn h3_mem h5_mem hcard hv3 hv5 hv_rest

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `Ω(N) ≥ 22`, parameterized by `Div15Omega20Refuted`.
    Every subcase escaping the refuted minimal configuration `(ω = 7, v_3 = 4, v_5 = 6, v_p = 2)`
    satisfies `Ω(N) ≥ min(4 + 6 + 6 * 2, 12 + 6 + 5 * 2, 4 + 16 + 5 * 2, 4 + 6 + 4 + 4 * 2) = 22`. -/
theorem qpn_bigOmega_ge_22_div_15_of_refuted (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N)
    (h_div15 : Div15Omega20Refuted) :
    22 ≤ N.factorization.sum (fun _ k => k) := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_mem_erase : 5 ∈ N.primeFactors.erase 3 :=
    Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hv3 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have hv5 : 6 ≤ N.factorization 5 := val_5_ge_6 h_qpn h5_mem
  have h7 := qpn_hagis1982_omega_bound_of_cert h_omega h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  set R := (N.primeFactors.erase 3).erase 5
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3_mem]
    omega
  have h_sum_split :
      N.factorization.sum (fun _ k => k) =
        N.factorization 3 + N.factorization 5 + ∑ p ∈ R, N.factorization p := by
    change ∑ p ∈ N.primeFactors, N.factorization p =
      N.factorization 3 + N.factorization 5 + ∑ p ∈ R, N.factorization p
    rw [← Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem,
        ← Finset.add_sum_erase (N.primeFactors.erase 3) (fun p => N.factorization p) h5_mem_erase]
    dsimp only [R]
    omega
  have h_rest : 2 * R.card ≤ ∑ p ∈ R, N.factorization p := by
    calc 2 * R.card
        = ∑ _p ∈ R, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ R, N.factorization p :=
          Finset.sum_le_sum fun p hp =>
            qpn_factorization_ge_two h_qpn
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  rcases qpn_div_15_not_minimal_config h_omega h_qpn h15 h_div15 with h8 | hv3_12 | hv5_16 | ⟨q, hqR, hvq4⟩
  · have hR6 : 6 ≤ R.card := by
      rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3_mem]
      omega
    omega
  · omega
  · omega
  · have hqR' : q ∈ R := hqR
    have hq_split :
        ∑ p ∈ R, N.factorization p = N.factorization q + ∑ p ∈ R.erase q, N.factorization p :=
      (Finset.add_sum_erase R (fun p => N.factorization p) hqR').symm
    have hRq_card : 4 ≤ (R.erase q).card := by
      rw [Finset.card_erase_of_mem hqR']
      omega
    have h_rest_q : 2 * (R.erase q).card ≤ ∑ p ∈ R.erase q, N.factorization p := by
      calc 2 * (R.erase q).card
          = ∑ _p ∈ R.erase q, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ R.erase q, N.factorization p :=
            Finset.sum_le_sum fun p hp =>
              qpn_factorization_ge_two h_qpn
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
    omega

/-- Branch `3 ∣ N` and `¬(5 ∣ N)`: `Ω(N) ≥ 22`.
    Uses `qpn_div_3_not_div_5_omega_ge_8` (`ω(N) ≥ 8`): if `ω(N) ≥ 10`, then
    `Ω(N) ≥ 4 + 9 * 2 = 22`; if `ω(N) ∈ {8, 9}`, the Tier-2 Euler-product lemma forces
    at least two primes `p₁, p₂ ≥ 7` with `v_{p_i}(N) ≥ 4`, giving
    `Ω(N) ≥ 4 + 4 + 4 + 5 * 2 = 22`. -/
theorem qpn_bigOmega_ge_22_div_3_not_div_5_of_omega
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) (h8 : 8 ≤ N.primeFactors.card) :
    22 ≤ N.factorization.sum (fun _ k => k) := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hv3 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  by_cases h_le9 : N.primeFactors.card ≤ 9
  · have h_high2 := qpn_div_3_not_div_5_two_high_exp_of_omega_le_9 h_floor h_qpn h3 h5 h_le9
    set H := (N.primeFactors.erase 3).filter (fun p => 4 ≤ N.factorization p)
    obtain ⟨p1, hp1H, p2, hp2H, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
    have hp1E : p1 ∈ N.primeFactors.erase 3 := (Finset.mem_filter.mp hp1H).1
    have hp1_val : 4 ≤ N.factorization p1 := (Finset.mem_filter.mp hp1H).2
    have hp2E : p2 ∈ N.primeFactors.erase 3 := (Finset.mem_filter.mp hp2H).1
    have hp2_val : 4 ≤ N.factorization p2 := (Finset.mem_filter.mp hp2H).2
    have hp2_mem_erase : p2 ∈ (N.primeFactors.erase 3).erase p1 :=
      Finset.mem_erase.mpr ⟨hp12.symm, hp2E⟩
    set R := ((N.primeFactors.erase 3).erase p1).erase p2
    have hR_card : 5 ≤ R.card := by
      rw [Finset.card_erase_of_mem hp2_mem_erase,
          Finset.card_erase_of_mem hp1E,
          Finset.card_erase_of_mem h3_mem]
      omega
    have h_sum_split :
        N.factorization.sum (fun _ k => k) =
          N.factorization 3 + N.factorization p1 + N.factorization p2 +
            ∑ p ∈ R, N.factorization p := by
      change ∑ p ∈ N.primeFactors, N.factorization p =
        N.factorization 3 + N.factorization p1 + N.factorization p2 +
          ∑ p ∈ R, N.factorization p
      rw [← Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem,
          ← Finset.add_sum_erase (N.primeFactors.erase 3) (fun p => N.factorization p) hp1E,
          ← Finset.add_sum_erase ((N.primeFactors.erase 3).erase p1)
              (fun p => N.factorization p) hp2_mem_erase]
      dsimp only [R]
      omega
    have h_rest : 2 * R.card ≤ ∑ p ∈ R, N.factorization p := by
      calc 2 * R.card
          = ∑ _p ∈ R, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ R, N.factorization p :=
            Finset.sum_le_sum fun p hp =>
              qpn_factorization_ge_two h_qpn
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
    omega
  · have h_erase_card : 9 ≤ (N.primeFactors.erase 3).card := by
      rw [Finset.card_erase_of_mem h3_mem]
      omega
    have h_sum_split :
        N.factorization.sum (fun _ k => k) =
          N.factorization 3 + ∑ p ∈ N.primeFactors.erase 3, N.factorization p := by
      unfold Finsupp.sum
      exact (Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem).symm
    have h_rest : 2 * (N.primeFactors.erase 3).card ≤
        ∑ p ∈ N.primeFactors.erase 3, N.factorization p := by
      calc 2 * (N.primeFactors.erase 3).card
          = ∑ _p ∈ N.primeFactors.erase 3, 2 := by simp [mul_comm]
        _ ≤ ∑ p ∈ N.primeFactors.erase 3, N.factorization p :=
            Finset.sum_le_sum fun p hp =>
              qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
    omega

/-- Parameterized branch `3 ∣ N`: `Ω(N) ≥ 16` (since `v_3(N) ≥ 4`, `v_p(N) ≥ 2` for all `p ∣ N`,
    and `ω(N) ≥ 7`, giving `4 + 6 * 2 = 16`). -/
theorem qpn_bigOmega_ge_16_div_3_of_cert (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    16 ≤ N.factorization.sum (fun _ k => k) := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hv3 : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have h7 := qpn_hagis1982_omega_bound_of_cert h_omega h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  have h_erase_card : 6 ≤ (N.primeFactors.erase 3).card := by
    rw [Finset.card_erase_of_mem h3_mem]
    omega
  have h_sum_split :
      N.factorization.sum (fun _ k => k) =
        N.factorization 3 + ∑ p ∈ N.primeFactors.erase 3, N.factorization p := by
    unfold Finsupp.sum
    exact (Finset.add_sum_erase N.primeFactors (fun p => N.factorization p) h3_mem).symm
  have h_rest : 2 * (N.primeFactors.erase 3).card ≤
      ∑ p ∈ N.primeFactors.erase 3, N.factorization p := by
    calc 2 * (N.primeFactors.erase 3).card
        = ∑ _p ∈ N.primeFactors.erase 3, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ N.primeFactors.erase 3, N.factorization p :=
          Finset.sum_le_sum fun p hp =>
            qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
  omega

/-- Parameterized branch `gcd(N, 3) = 1` and `5 ∣ N`: `Ω(N) ≥ 36` via the exact rational
    Lagrangian multiplicity bound (`M = 20`, `r = 28/25`, `P_cut = 89`, forced
    prime `5`, and 10 additional deficit primes = 11 total). -/
theorem qpn_bigOmega_ge_36_div_5_coprime_3_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    36 ≤ N.factorization.sum (fun _ k => k) := by
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h_excl : ∀ p ∈ ([2, 3] : List ℕ), p ∉ N.primeFactors := by
    intro p hp hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · have := qpn_prime_ge_3 h_qpn hmem; omega
    · have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors hmem
      have h3_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd h3_dvd (dvd_refl 3)
      rw [h_coprime] at h3_gcd
      exact absurd (Nat.le_of_dvd (by decide) h3_gcd) (by decide)
  exact qpn_bigOmega_ge_of_cert
    (M := 20) (P_cut := 89) (r_num := 28) (r_den := 25) (target := 36)
    (v_min := uncondPrimeFloor)
    (forced := [5])
    (deficits := [7, 11, 13, 17, 23, 31, 41, 43, 71, 73])
    (excluded_branch := [2, 3])
    h_qpn (by decide) (by decide) (by decide) (by decide)
    (fun _ hp => uncondPrimeFloor_sound h_floor h_qpn hp)
    (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact h5_mem)
    h_excl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Parameterized branch `gcd(N, 3) = 1`: `Ω(N) ≥ 20`
    (since `ω(N) ≥ 10` and `v_p(N) ≥ 2` for every prime factor `p ∣ N`). -/
theorem qpn_bigOmega_ge_20_coprime_3_of_cert (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) :
    20 ≤ N.factorization.sum (fun _ k => k) := by
  have h10 := h_omega.cop3_ge10 h_qpn h_coprime
  have h_sum : 2 * N.primeFactors.card ≤ N.factorization.sum (fun _ k => k) := by
    change 2 * N.primeFactors.card ≤ ∑ p ∈ N.primeFactors, N.factorization p
    calc 2 * N.primeFactors.card
        = ∑ _p ∈ N.primeFactors, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ N.primeFactors, N.factorization p :=
          Finset.sum_le_sum fun p hp => qpn_factorization_ge_two h_qpn hp
  omega

/-- Parameterized branch `gcd(N, 15) = 1`: `Ω(N) ≥ 84` via the exact rational Lagrangian
    multiplicity bound (`M = 20`, `r = 53/50`, `P_cut = 173`, 20 deficit primes)
    combined with `2 ∣ Ω(N)`. -/
theorem qpn_bigOmega_ge_84_coprime_15_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    84 ≤ N.factorization.sum (fun _ k => k) := by
  have h_excl : ∀ p ∈ ([2, 3, 5] : List ℕ), p ∉ N.primeFactors := by
    intro p hp hmem
    have h7 := qpn_coprime_15_primes_ge_7 h_qpn h_coprime p hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  exact qpn_bigOmega_ge_even_of_cert
    (M := 20) (P_cut := 173) (r_num := 53) (r_den := 50) (target := 84)
    (v_min := uncondPrimeFloor)
    (forced := [])
    (deficits := [7, 11, 13, 17, 19, 23, 31, 41, 43, 47, 67, 71, 73, 79, 83, 89, 97, 103, 127, 167])
    (excluded_branch := [2, 3, 5])
    h_qpn (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ hp => uncondPrimeFloor_sound h_floor h_qpn hp)
    (fun _ hp => by simp at hp)
    h_excl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Parameterized branch `gcd(N, 21) = 1`: `Ω(N) ≥ 36` (splits on `5 ∣ N`:
    `qpn_bigOmega_ge_36_div_5_coprime_3_of_cert` when `5 ∣ N`, and
    `qpn_bigOmega_ge_84_coprime_15_of_cert` when `¬(5 ∣ N)`). -/
theorem qpn_bigOmega_ge_36_coprime_21_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) :
    36 ≤ N.factorization.sum (fun _ k => k) := by
  have h_cop3 : N.gcd 3 = 1 :=
    Nat.eq_one_of_dvd_one (h_coprime ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 3 ∣ 21))
  by_cases h5 : 5 ∣ N
  · exact qpn_bigOmega_ge_36_div_5_coprime_3_of_cert h_floor h_qpn h_cop3 h5
  · have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
    have h_cop3' : N.Coprime 3 := h_cop3
    have h_cop15 : N.gcd 15 = 1 := h_cop3'.mul_right h_cop5
    exact le_trans (by omega) (qpn_bigOmega_ge_84_coprime_15_of_cert h_floor h_qpn h_cop15)

/-- Parameterized branch `gcd(N, 105) = 1`: `Ω(N) ≥ 84` (from `gcd(N, 15) = 1` and
    `qpn_bigOmega_ge_84_coprime_15_of_cert`). -/
theorem qpn_bigOmega_ge_84_coprime_105_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) :
    84 ≤ N.factorization.sum (fun _ k => k) := by
  have h_cop15 : N.gcd 15 = 1 :=
    Nat.eq_one_of_dvd_one (h_coprime ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 15 ∣ 105))
  exact qpn_bigOmega_ge_84_coprime_15_of_cert h_floor h_qpn h_cop15

/-- Parameterized branch `gcd(N, 1155) = 1`: `Ω(N) ≥ 84` (from `ω(N) ≥ 42` and `v_p(N) ≥ 2`). -/
theorem qpn_bigOmega_ge_84_coprime_1155_of_cert
    (h_cop1155 : ∀ {N : ℕ}, IsQuasiperfect N → N.gcd 1155 = 1 → 42 ≤ N.primeFactors.card)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 1155 = 1) :
    84 ≤ N.factorization.sum (fun _ k => k) := by
  have h42 := h_cop1155 h_qpn h_coprime
  have h_sum : 2 * N.primeFactors.card ≤ N.factorization.sum (fun _ k => k) := by
    change 2 * N.primeFactors.card ≤ ∑ p ∈ N.primeFactors, N.factorization p
    calc 2 * N.primeFactors.card
        = ∑ _p ∈ N.primeFactors, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ N.primeFactors, N.factorization p :=
          Finset.sum_le_sum fun p hp => qpn_factorization_ge_two h_qpn hp
  omega

/-- Branch `gcd(N, 15015) = 1`: `Ω(N) ≥ 124` (from `ω(N) ≥ 62` and `v_p(N) ≥ 2`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_bigOmega_ge_124_coprime_15015 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15015 = 1) :
    124 ≤ N.factorization.sum (fun _ k => k) := by
  have h62 := qpn_coprime_15015_omega_bound h_qpn h_coprime
  have h_sum : 2 * N.primeFactors.card ≤ N.factorization.sum (fun _ k => k) := by
    change 2 * N.primeFactors.card ≤ ∑ p ∈ N.primeFactors, N.factorization p
    calc 2 * N.primeFactors.card
        = ∑ _p ∈ N.primeFactors, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ N.primeFactors, N.factorization p :=
          Finset.sum_le_sum fun p hp => qpn_factorization_ge_two h_qpn hp
  omega


end UALBF.QPN.MultiplicityBounds
