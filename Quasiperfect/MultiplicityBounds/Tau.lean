import Quasiperfect.MultiplicityBounds.BigOmega

/-!
# `τ(N)` Divisor-Count Lower Bounds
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

/-! ### Part 4: `τ(N)` (`N.divisors.card`) Bounds -/

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `τ(N) ≥ 14175 = 5 * 7 * 5 * 3^4`,
    parameterized by `Div15Omega20Refuted`.
    Every subcase escaping the refuted minimal configuration `(ω = 7, v_3 = 4, v_5 = 6, v_p = 2)`
    satisfies `τ(N) ≥ min(5 * 7 * 3^6, 13 * 7 * 3^5, 5 * 17 * 3^5, 5 * 7 * 5 * 3^4) = 14175`. -/
theorem qpn_tau_ge_14175_div_15_of_refuted (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N)
    (h_div15 : Div15Omega20Refuted) :
    14175 ≤ N.divisors.card := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 15) h15
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 15) h15
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_mem_erase : 5 ∈ N.primeFactors.erase 3 :=
    Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hv3 : 5 ≤ N.factorization 3 + 1 := by
    have := val_3_ge_4 h_qpn h3_mem
    omega
  have hv5 : 7 ≤ N.factorization 5 + 1 := by
    have := val_5_ge_6 h_qpn h5_mem
    omega
  have h7 := qpn_hagis1982_omega_bound_of_cert h_omega h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  set R := (N.primeFactors.erase 3).erase 5
  have hR_card : 5 ≤ R.card := by
    rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3_mem]
    omega
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
      ← Finset.mul_prod_erase (N.primeFactors.erase 3)
          (fun p => N.factorization p + 1) h5_mem_erase]
  have h_rest : 3 ^ R.card ≤ ∏ p ∈ R, (N.factorization p + 1) := by
    calc 3 ^ R.card
        = ∏ _p ∈ R, 3 := by simp
      _ ≤ ∏ p ∈ R, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
            omega
  rcases qpn_div_15_not_minimal_config h_omega h_qpn h15 h_div15 with h8 | hv3_12 | hv5_16 | ⟨q, hqR, hvq4⟩
  · have hR6 : 6 ≤ R.card := by
      rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3_mem]
      omega
    have h_pow : 3 ^ 6 ≤ 3 ^ R.card := Nat.pow_le_pow_right (by omega) hR6
    have h_mul := Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5 (le_trans h_pow h_rest))
    have h_le : 14175 ≤ 5 * (7 * 3 ^ 6) := by norm_num
    exact le_trans h_le h_mul
  · have hv3_13 : 13 ≤ N.factorization 3 + 1 := by omega
    have h_pow : 3 ^ 5 ≤ 3 ^ R.card := Nat.pow_le_pow_right (by omega) hR_card
    have h_mul := Nat.mul_le_mul hv3_13 (Nat.mul_le_mul hv5 (le_trans h_pow h_rest))
    have h_le : 14175 ≤ 13 * (7 * 3 ^ 5) := by norm_num
    exact le_trans h_le h_mul
  · have hv5_17 : 17 ≤ N.factorization 5 + 1 := by omega
    have h_pow : 3 ^ 5 ≤ 3 ^ R.card := Nat.pow_le_pow_right (by omega) hR_card
    have h_mul := Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5_17 (le_trans h_pow h_rest))
    have h_le : 14175 ≤ 5 * (17 * 3 ^ 5) := by norm_num
    exact le_trans h_le h_mul
  · have hqR' : q ∈ R := hqR
    rw [← Finset.mul_prod_erase R (fun p => N.factorization p + 1) hqR']
    have hvq5 : 5 ≤ N.factorization q + 1 := by omega
    have hRq_card : 4 ≤ (R.erase q).card := by
      rw [Finset.card_erase_of_mem hqR']
      omega
    have h_rest_q : 3 ^ (R.erase q).card ≤ ∏ p ∈ R.erase q, (N.factorization p + 1) := by
      calc 3 ^ (R.erase q).card
          = ∏ _p ∈ R.erase q, 3 := by simp
        _ ≤ ∏ p ∈ R.erase q, (N.factorization p + 1) :=
            Finset.prod_le_prod' fun p hp => by
              have := qpn_factorization_ge_two h_qpn
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
              omega
    have h_pow : 3 ^ 4 ≤ 3 ^ (R.erase q).card := Nat.pow_le_pow_right (by omega) hRq_card
    have h_mul :=
      Nat.mul_le_mul hv3 (Nat.mul_le_mul hv5 (Nat.mul_le_mul hvq5 (le_trans h_pow h_rest_q)))
    norm_num at h_mul
    exact h_mul

/-- Branch `3 ∣ N` and `¬(5 ∣ N)`: `τ(N) ≥ 30375 = 5 * 5 * 5 * 3^5`.
    If `ω(N) ≥ 10`, `τ(N) ≥ 5 * 3^9 = 98415 ≥ 30375`; if `ω(N) ∈ {8, 9}`,
    the Tier-2 Euler-product lemma forces two primes `p₁, p₂ ≥ 7` with `v_{p_i}(N) ≥ 4`,
    giving `τ(N) ≥ 5 * 5 * 5 * 3^5 = 30375`. -/
theorem qpn_tau_ge_30375_div_3_not_div_5_of_omega
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) (h8 : 8 ≤ N.primeFactors.card) :
    30375 ≤ N.divisors.card := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hv3 : 5 ≤ N.factorization 3 + 1 := by
    have := val_3_ge_4 h_qpn h3_mem
    omega
  by_cases h_le9 : N.primeFactors.card ≤ 9
  · have h_high2 := qpn_div_3_not_div_5_two_high_exp_of_omega_le_9 h_floor h_qpn h3 h5 h_le9
    set H := (N.primeFactors.erase 3).filter (fun p => 4 ≤ N.factorization p)
    obtain ⟨p1, hp1H, p2, hp2H, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
    have hp1E : p1 ∈ N.primeFactors.erase 3 := (Finset.mem_filter.mp hp1H).1
    have hp1_val : 5 ≤ N.factorization p1 + 1 := by
      have := (Finset.mem_filter.mp hp1H).2
      omega
    have hp2E : p2 ∈ N.primeFactors.erase 3 := (Finset.mem_filter.mp hp2H).1
    have hp2_val : 5 ≤ N.factorization p2 + 1 := by
      have := (Finset.mem_filter.mp hp2H).2
      omega
    have hp2_mem_erase : p2 ∈ (N.primeFactors.erase 3).erase p1 :=
      Finset.mem_erase.mpr ⟨hp12.symm, hp2E⟩
    set R := ((N.primeFactors.erase 3).erase p1).erase p2
    have hR_card : 5 ≤ R.card := by
      rw [Finset.card_erase_of_mem hp2_mem_erase,
          Finset.card_erase_of_mem hp1E,
          Finset.card_erase_of_mem h3_mem]
      omega
    rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
        ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
        ← Finset.mul_prod_erase (N.primeFactors.erase 3)
            (fun p => N.factorization p + 1) hp1E,
        ← Finset.mul_prod_erase ((N.primeFactors.erase 3).erase p1)
            (fun p => N.factorization p + 1) hp2_mem_erase]
    have h_rest : 3 ^ R.card ≤ ∏ p ∈ R, (N.factorization p + 1) := by
      calc 3 ^ R.card
          = ∏ _p ∈ R, 3 := by simp
        _ ≤ ∏ p ∈ R, (N.factorization p + 1) :=
            Finset.prod_le_prod' fun p hp => by
              have := qpn_factorization_ge_two h_qpn
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
              omega
    have h_pow : 3 ^ 5 ≤ 3 ^ R.card := Nat.pow_le_pow_right (by omega) hR_card
    have h_mul :=
      Nat.mul_le_mul hv3 (Nat.mul_le_mul hp1_val (Nat.mul_le_mul hp2_val (le_trans h_pow h_rest)))
    norm_num at h_mul
    exact h_mul
  · have h_erase_card : 9 ≤ (N.primeFactors.erase 3).card := by
      rw [Finset.card_erase_of_mem h3_mem]
      omega
    rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
        ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem]
    have h_rest : 3 ^ (N.primeFactors.erase 3).card ≤
        ∏ p ∈ N.primeFactors.erase 3, (N.factorization p + 1) := by
      calc 3 ^ (N.primeFactors.erase 3).card
          = ∏ _p ∈ N.primeFactors.erase 3, 3 := by simp
        _ ≤ ∏ p ∈ N.primeFactors.erase 3, (N.factorization p + 1) :=
            Finset.prod_le_prod' fun p hp => by
              have := qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
              omega
    have h_pow : 3 ^ 9 ≤ 3 ^ (N.primeFactors.erase 3).card :=
      Nat.pow_le_pow_right (by omega) h_erase_card
    have h_mul := Nat.mul_le_mul hv3 (le_trans h_pow h_rest)
    have h_le : 30375 ≤ 5 * 3 ^ 9 := by norm_num
    exact le_trans h_le h_mul

/-- Parameterized branch `3 ∣ N`: `τ(N) ≥ 3645 = 5 * 3^6`. -/
theorem qpn_tau_ge_3645_div_3_of_cert (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    3645 ≤ N.divisors.card := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hv3 : 5 ≤ N.factorization 3 + 1 := by
    have := val_3_ge_4 h_qpn h3_mem
    omega
  have h7 := qpn_hagis1982_omega_bound_of_cert h_omega h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
  have h_erase_card : 6 ≤ (N.primeFactors.erase 3).card := by
    rw [Finset.card_erase_of_mem h3_mem]
    omega
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem]
  have h_rest : 3 ^ (N.primeFactors.erase 3).card ≤
      ∏ p ∈ N.primeFactors.erase 3, (N.factorization p + 1) := by
    calc 3 ^ (N.primeFactors.erase 3).card
        = ∏ _p ∈ N.primeFactors.erase 3, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors.erase 3, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
            omega
  have h_pow : 3 ^ 6 ≤ 3 ^ (N.primeFactors.erase 3).card :=
    Nat.pow_le_pow_right (by omega) h_erase_card
  have h_mul := Nat.mul_le_mul hv3 (le_trans h_pow h_rest)
  norm_num at h_mul
  exact h_mul

/-- Parameterized branch `gcd(N, 3) = 1` and `5 ∣ N`: `τ(N) ≥ 126413` via the exact rational
    Lagrangian divisor-count bound (`M = 89`, `K = 2`, `P_cut = 43`, forced
    prime `5`, and 7 additional deficit primes = 8 total). -/
theorem qpn_tau_ge_126413_div_5_coprime_3_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    126413 ≤ N.divisors.card := by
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
  exact qpn_tau_ge_of_cert
    (M := 89) (K := 2) (P_cut := 43) (target := 126413)
    (v_min := uncondPrimeFloor)
    (forced := [5])
    (deficits := [7, 11, 13, 17, 23, 31, 41])
    (excluded_branch := [2, 3])
    h_qpn (by decide) (by decide)
    (fun _ hp => uncondPrimeFloor_sound h_floor h_qpn hp)
    (fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact h5_mem)
    h_excl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Parameterized branch `gcd(N, 3) = 1`: `τ(N) ≥ 59049 = 3^10`
    (since `ω(N) ≥ 10` and `v_p(N) ≥ 2` for every prime factor `p ∣ N`). -/
theorem qpn_tau_ge_59049_coprime_3_of_cert (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) :
    59049 ≤ N.divisors.card := by
  have h10 := h_omega.cop3_ge10 h_qpn h_coprime
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne']
  have h_rest : 3 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
    calc 3 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn hp
            omega
  have h_pow : 3 ^ 10 ≤ 3 ^ N.primeFactors.card := Nat.pow_le_pow_right (by omega) h10
  exact le_trans (by norm_num : 59049 ≤ 3 ^ 10) (le_trans h_pow h_rest)

/-- Parameterized branch `gcd(N, 3) = 1` and `5 ∣ N`: `τ(N) ≥ 137781 = 7 * 3^9`
    (since `v_5(N) ≥ 6`, `ω(N) ≥ 10`, and `v_p(N) ≥ 2` for all `p ∣ N`). -/
theorem qpn_tau_ge_137781_div_5_coprime_3_of_cert (h_omega : OmegaBoundsHyp)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    137781 ≤ N.divisors.card := by
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have hv5 : 7 ≤ N.factorization 5 + 1 := by
    have := val_5_ge_6 h_qpn h5_mem
    omega
  have h10 := h_omega.cop3_ge10 h_qpn h_coprime
  have h_erase_card : 9 ≤ (N.primeFactors.erase 5).card := by
    rw [Finset.card_erase_of_mem h5_mem]
    omega
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h5_mem]
  have h_rest : 3 ^ (N.primeFactors.erase 5).card ≤
      ∏ p ∈ N.primeFactors.erase 5, (N.factorization p + 1) := by
    calc 3 ^ (N.primeFactors.erase 5).card
        = ∏ _p ∈ N.primeFactors.erase 5, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors.erase 5, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
            omega
  have h_pow : 3 ^ 9 ≤ 3 ^ (N.primeFactors.erase 5).card :=
    Nat.pow_le_pow_right (by omega) h_erase_card
  have h_mul := Nat.mul_le_mul hv5 (le_trans h_pow h_rest)
  norm_num at h_mul
  exact h_mul

/-- Parameterized branch `gcd(N, 15) = 1`: `τ(N) ≥ 342566866811` via the exact rational
    Lagrangian divisor-count bound (`M = 225`, `K = 2`, `P_cut = 103`,
    and 16 deficit primes). -/
theorem qpn_tau_ge_342566866811_coprime_15_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    342566866811 ≤ N.divisors.card := by
  have h_excl : ∀ p ∈ ([2, 3, 5] : List ℕ), p ∉ N.primeFactors := by
    intro p hp hmem
    have h7 := qpn_coprime_15_primes_ge_7 h_qpn h_coprime p hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  exact qpn_tau_ge_of_cert
    (M := 225) (K := 2) (P_cut := 103) (target := 342566866811)
    (v_min := uncondPrimeFloor)
    (forced := [])
    (deficits := [7, 11, 13, 17, 19, 23, 29, 31, 41, 43, 47, 67, 71, 73, 89, 97])
    (excluded_branch := [2, 3, 5])
    h_qpn (by decide) (by decide)
    (fun _ hp => uncondPrimeFloor_sound h_floor h_qpn hp)
    (fun _ hp => by simp at hp)
    h_excl (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Parameterized branch `gcd(N, 21) = 1`: `τ(N) ≥ 1240029 = 7 * 3^11`
    (splits on `5 ∣ N`: `v_5(N) ≥ 6` and `ω(N) ≥ 12` when `5 ∣ N`, and
    `qpn_tau_ge_342566866811_coprime_15_of_cert` when `¬(5 ∣ N)`). -/
theorem qpn_tau_ge_1240029_coprime_21_of_cert
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) :
    1240029 ≤ N.divisors.card := by
  by_cases h5 : 5 ∣ N
  · have h5_mem : 5 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
    have hv5 : 7 ≤ N.factorization 5 + 1 := by
      have := val_5_ge_6 h_qpn h5_mem
      omega
    have h12 := h_omega.cop21_ge12 h_qpn h_coprime
    have h_erase_card : 11 ≤ (N.primeFactors.erase 5).card := by
      rw [Finset.card_erase_of_mem h5_mem]
      omega
    rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne',
        ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h5_mem]
    have h_rest : 3 ^ (N.primeFactors.erase 5).card ≤
        ∏ p ∈ N.primeFactors.erase 5, (N.factorization p + 1) := by
      calc 3 ^ (N.primeFactors.erase 5).card
          = ∏ _p ∈ N.primeFactors.erase 5, 3 := by simp
        _ ≤ ∏ p ∈ N.primeFactors.erase 5, (N.factorization p + 1) :=
            Finset.prod_le_prod' fun p hp => by
              have := qpn_factorization_ge_two h_qpn (Finset.mem_of_mem_erase hp)
              omega
    have h_pow : 3 ^ 11 ≤ 3 ^ (N.primeFactors.erase 5).card :=
      Nat.pow_le_pow_right (by omega) h_erase_card
    have h_mul := Nat.mul_le_mul hv5 (le_trans h_pow h_rest)
    exact le_trans (by decide : 1240029 ≤ 7 * 3 ^ 11) h_mul
  · have h_cop3 : N.gcd 3 = 1 :=
      Nat.eq_one_of_dvd_one (h_coprime ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 3 ∣ 21))
    have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
    have h_cop3' : N.Coprime 3 := h_cop3
    have h_cop15 : N.gcd 15 = 1 := h_cop3'.mul_right h_cop5
    exact le_trans (by decide : 1240029 ≤ 342566866811)
      (qpn_tau_ge_342566866811_coprime_15_of_cert h_floor h_qpn h_cop15)

/-- Parameterized branch `gcd(N, 105) = 1`: `τ(N) ≥ 22876792454961 = 3^28`
    (since `ω(N) ≥ 28` and `v_p(N) ≥ 2` for every prime factor `p ∣ N`). -/
theorem qpn_tau_ge_22876792454961_coprime_105_of_cert
    (h_cop105 : ∀ {N : ℕ}, IsQuasiperfect N → N.gcd 105 = 1 → 28 ≤ N.primeFactors.card)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) :
    22876792454961 ≤ N.divisors.card := by
  have h28 := h_cop105 h_qpn h_coprime
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne']
  have h_rest : 3 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
    calc 3 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn hp
            omega
  have h_pow : 3 ^ 28 ≤ 3 ^ N.primeFactors.card := Nat.pow_le_pow_right (by omega) h28
  exact le_trans (by decide : 22876792454961 ≤ 3 ^ 28) (le_trans h_pow h_rest)

/-- Parameterized branch `gcd(N, 1155) = 1`: `τ(N) ≥ 109418989131512359209 = 3^42`
    (since `ω(N) ≥ 42` and `v_p(N) ≥ 2` for every prime factor `p ∣ N`). -/
theorem qpn_tau_ge_109418989131512359209_coprime_1155_of_cert
    (h_cop1155 : ∀ {N : ℕ}, IsQuasiperfect N → N.gcd 1155 = 1 → 42 ≤ N.primeFactors.card)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 1155 = 1) :
    109418989131512359209 ≤ N.divisors.card := by
  have h42 := h_cop1155 h_qpn h_coprime
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne']
  have h_rest : 3 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
    calc 3 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn hp
            omega
  have h_pow : 3 ^ 42 ≤ 3 ^ N.primeFactors.card := Nat.pow_le_pow_right (by omega) h42
  exact le_trans (by decide : 109418989131512359209 ≤ 3 ^ 42) (le_trans h_pow h_rest)

/-- Branch `gcd(N, 15015) = 1`: `τ(N) ≥ 381520424476945831628649898809 = 3^62`
    (since `ω(N) ≥ 62` and `v_p(N) ≥ 2` for every prime factor `p ∣ N`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_tau_ge_381520424476945831628649898809_coprime_15015 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15015 = 1) :
    381520424476945831628649898809 ≤ N.divisors.card := by
  have h62 := qpn_coprime_15015_omega_bound h_qpn h_coprime
  rw [card_divisors_eq_prod_primeFactors h_qpn.1.ne']
  have h_rest : 3 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
    calc 3 ^ N.primeFactors.card
        = ∏ _p ∈ N.primeFactors, 3 := by simp
      _ ≤ ∏ p ∈ N.primeFactors, (N.factorization p + 1) :=
          Finset.prod_le_prod' fun p hp => by
            have := qpn_factorization_ge_two h_qpn hp
            omega
  have h_pow : 3 ^ 62 ≤ 3 ^ N.primeFactors.card := Nat.pow_le_pow_right (by omega) h62
  exact le_trans (by decide : 381520424476945831628649898809 ≤ 3 ^ 62) (le_trans h_pow h_rest)

end UALBF.QPN.MultiplicityBounds
