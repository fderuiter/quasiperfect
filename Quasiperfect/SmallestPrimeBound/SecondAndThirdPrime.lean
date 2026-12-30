import Quasiperfect.SmallestPrimeBound.MinPrime

/-!
# Second and Third Smallest Prime Factor Bounds for Quasiperfect Numbers
-/

namespace UALBF.QPN.SmallestPrimeBound

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.PrasadSunitha


/-- Extremal 7-prime set for `ω(N) = 7` with `p₁(N) = 3` and `p₂(N) ≥ 17`. -/
private noncomputable def P7_p2_ge_17 : Finset ℕ := {3, 17, 19, 23, 29, 31, 37}

private lemma P7_p2_ge_17_card : P7_p2_ge_17.card = 7 := by decide

private lemma P7_p2_ge_17_bounds : ∀ p ∈ P7_p2_ge_17, 2 ≤ p ∧ p ≤ 41 - 2 := by decide

private lemma primes_Icc_14_40_sub_P7 :
    ∀ p ∈ Finset.Icc 14 40, p.Prime → p ∈ P7_p2_ge_17 := by decide

/-- `∏_{p ∈ {3, 17, 19, 23, 29, 31, 37}} p/(p-1) ≈ 1.934577 < 2`. -/
private lemma P7_p2_ge_17_prod_lt_2 :
    ∏ p ∈ P7_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  have h_eq : ∏ p ∈ P7_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) =
      (3 : ℚ) / 2 * (17 / 16) * (19 / 18) * (23 / 22) * (29 / 28) * (31 / 30) * (37 / 36) := by
    unfold P7_p2_ge_17
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    push_cast
    norm_num
  rw [h_eq]
  norm_num

/-- If `N` is quasiperfect with `ω(N) = 7`, then its second smallest prime factor
    satisfies `p₂(N) ≤ 13`. Parameterized on `OmegaBoundsHyp`. -/
theorem qpn_omega_eq_7_secondPrime_le_13_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 7) :
    secondPrime h_qpn ≤ 13 := by
  by_contra h_gt
  have h_ge_14 : 14 ≤ secondPrime h_qpn := by omega
  have h_p1 : minPrime h_qpn = 3 := qpn_omega_eq_7_minPrime_eq_3_of_cert h_bounds h_qpn h_omega
  have h_le : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ P7_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply prod_ratio_le_of_head_subset N.primeFactors P7_p2_ge_17 41 (by decide)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    · intro p hp hp_le
      by_cases hp3 : p = 3
      · subst hp3; decide
      · have hp_erase : p ∈ N.primeFactors.erase (minPrime h_qpn) :=
          Finset.mem_erase.mpr ⟨by omega, hp⟩
        have hp_ge_p2 : secondPrime h_qpn ≤ p :=
          Finset.min'_le (N.primeFactors.erase (minPrime h_qpn)) p hp_erase
        have hp_icc : p ∈ Finset.Icc 14 40 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact primes_Icc_14_40_sub_P7 p hp_icc (Nat.prime_of_mem_primeFactors hp)
    · exact P7_p2_ge_17_bounds
    · rw [P7_p2_ge_17_card, h_omega]
  have h_lt_2 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    lt_of_le_of_lt h_le P7_p2_ge_17_prod_lt_2
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  linarith

/-- Combined smallest-prime bounds for `ω(N) = 7`: `p₁(N) = 3 ∧ p₂(N) ≤ 13`. -/
theorem qpn_omega_eq_7_bounds_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 7) :
    minPrime h_qpn = 3 ∧ secondPrime h_qpn ≤ 13 :=
  ⟨qpn_omega_eq_7_minPrime_eq_3_of_cert h_bounds h_qpn h_omega,
    qpn_omega_eq_7_secondPrime_le_13_of_cert h_bounds h_qpn h_omega⟩

/-- Extremal 5-prime tail `{71, 73, 79, 83, 89}` for `ω(N) = 7` with `p₃(N) ≥ 71`. -/
private noncomputable def P5_ge_71 : Finset ℕ := {71, 73, 79, 83, 89}

private lemma P5_ge_71_card : P5_ge_71.card = 5 := by decide

private lemma P5_ge_71_bounds : ∀ p ∈ P5_ge_71, 2 ≤ p ∧ p ≤ 91 - 2 := by decide

private lemma primes_Icc_68_90_sub_P5_ge_71 :
    ∀ p ∈ Finset.Icc 68 90, p.Prime → p ∈ P5_ge_71 := by decide

/-- `(3/2) * (5/4) * ∏_{p ∈ {71, 73, 79, 83, 89}} p/(p-1) = 3024658859/1512935424 < 2`. -/
private lemma P7_p3_ge_71_prod_lt_2 :
    (3 : ℚ) / 2 * ((5 : ℚ) / 4 * ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1))) < 2 := by
  have h_eq : ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1)) =
      (71 : ℚ) / 70 * (73 / 72) * (79 / 78) * (83 / 82) * (89 / 88) := by
    unfold P5_ge_71
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    push_cast
    norm_num
  rw [h_eq]
  norm_num

/-- If `N` is quasiperfect with `ω(N) = 7`, then its third smallest prime factor
    satisfies `p₃(N) ≤ 67`. Parameterized on `OmegaBoundsHyp`. -/
theorem qpn_omega_eq_7_thirdPrime_le_67_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 7) :
    thirdPrime h_qpn ≤ 67 := by
  by_contra h_gt
  have h_ge_68 : 68 ≤ thirdPrime h_qpn := by omega
  have h_p1 : minPrime h_qpn = 3 := qpn_omega_eq_7_minPrime_eq_3_of_cert h_bounds h_qpn h_omega
  set S1 := N.primeFactors.erase (minPrime h_qpn)
  set S2 := S1.erase (secondPrime h_qpn)
  have h_p1_mem : minPrime h_qpn ∈ N.primeFactors := Finset.min'_mem _ _
  have h_p2_mem : secondPrime h_qpn ∈ S1 := Finset.min'_mem _ _
  have h_p2_ne3 : secondPrime h_qpn ≠ 3 := by
    have := (Finset.mem_erase.mp h_p2_mem).1
    omega
  have h_p2_memN : secondPrime h_qpn ∈ N.primeFactors := (Finset.mem_erase.mp h_p2_mem).2
  have h_p2_prime : (secondPrime h_qpn).Prime := Nat.prime_of_mem_primeFactors h_p2_memN
  have h_p2_ge3 : 3 ≤ secondPrime h_qpn := qpn_prime_ge_3 h_qpn h_p2_memN
  have h_p2_ne4 : secondPrime h_qpn ≠ 4 := by
    intro h4; rw [h4] at h_p2_prime; revert h_p2_prime; decide
  have h_p2_ge5 : 5 ≤ secondPrime h_qpn := by omega
  have h_S2_card : S2.card = 5 := by
    have h1 : S1.card = N.primeFactors.card - 1 := Finset.card_erase_of_mem h_p1_mem
    have h2 : S2.card = S1.card - 1 := Finset.card_erase_of_mem h_p2_mem
    omega
  have h_S2_le : ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply prod_ratio_le_of_head_subset S2 P5_ge_71 91 (by decide)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hp))).two_le
    · intro p hp hp_le
      have hp_ge_p3 : thirdPrime h_qpn ≤ p := Finset.min'_le S2 p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
      have hp_icc : p ∈ Finset.Icc 68 90 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact primes_Icc_68_90_sub_P5_ge_71 p hp_icc hp_prime
    · exact P5_ge_71_bounds
    · rw [P5_ge_71_card, h_S2_card]
  have h_p2_ratio_le : (secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1) ≤ (5 : ℚ) / 4 := by
    have h := NumberTheory.EulerProduct.euler_factor_le_of_le (by decide : 2 ≤ 5) h_p2_ge5
    norm_num at h
    exact h
  have h_p2_ratio_nonneg : (0 : ℚ) ≤ (secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1) := by
    have : (5 : ℚ) ≤ (secondPrime h_qpn : ℚ) := by exact_mod_cast h_p2_ge5
    apply div_nonneg <;> linarith
  have h_S2_nonneg : (0 : ℚ) ≤ ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))).two_le
    apply div_nonneg <;> linarith
  have h_prod_decomp : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
      ((minPrime h_qpn : ℚ) / ((minPrime h_qpn : ℚ) - 1)) *
      (((secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1)) *
        ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1))) := by
    rw [Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h_p2_mem]
    exact (Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h_p1_mem).symm
  have h_p1_val : (minPrime h_qpn : ℚ) / ((minPrime h_qpn : ℚ) - 1) = (3 : ℚ) / 2 := by
    rw [h_p1]; norm_num
  have h_le : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      (3 : ℚ) / 2 * ((5 : ℚ) / 4 * ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1))) := by
    rw [h_prod_decomp, h_p1_val]
    have h_inner : ((secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1)) *
        ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        (5 : ℚ) / 4 * ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1)) := by
      calc ((secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1)) *
            ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1))
          ≤ ((secondPrime h_qpn : ℚ) / ((secondPrime h_qpn : ℚ) - 1)) *
            ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left h_S2_le h_p2_ratio_nonneg
        _ ≤ (5 : ℚ) / 4 * ∏ p ∈ P5_ge_71, ((p : ℚ) / ((p : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_right h_p2_ratio_le (le_trans h_S2_nonneg h_S2_le)
    linarith
  have h_lt_2 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    lt_of_le_of_lt h_le P7_p3_ge_71_prod_lt_2
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  linarith

/-- If `N` is quasiperfect with `ω(N) = 8`, then its smallest prime factor is `p₁(N) = 3`.
    Parameterized on `OmegaBoundsHyp`. -/
theorem qpn_omega_eq_8_minPrime_eq_3_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 8) :
    minPrime h_qpn = 3 := by
  have h3_dvd : 3 ∣ N := by
    by_contra h_not_dvd
    have h_coprime : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_not_dvd).symm
    have h10 := h_bounds.cop3_ge10 h_qpn h_coprime
    omega
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd, h_qpn.1.ne'⟩
  have h_le : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 h3_mem
  have h_ge : 3 ≤ minPrime h_qpn := qpn_minPrime_ge_3 h_qpn
  omega

/-- Extremal 8-prime set for `ω(N) = 8` with `p₁(N) = 3` and `p₂(N) ≥ 17`. -/
private noncomputable def P8_p2_ge_17 : Finset ℕ := {3, 17, 19, 23, 29, 31, 37, 41}

private lemma P8_p2_ge_17_card : P8_p2_ge_17.card = 8 := by decide

private lemma P8_p2_ge_17_bounds : ∀ p ∈ P8_p2_ge_17, 2 ≤ p ∧ p ≤ (42 + 1) - 2 := by decide

private lemma primes_Icc_14_42_sub_P8_p2_ge_17 :
    ∀ p ∈ Finset.Icc 14 42, p.Prime → p ∈ P8_p2_ge_17 := by decide

/-- `∏_{p ∈ {3, 17, 19, 23, 29, 31, 37, 41}} p/(p-1) = 10131543907/5109350400 < 2`. -/
private lemma P8_p2_ge_17_prod_lt_2 :
    ∏ p ∈ P8_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  have h_eq : ∏ p ∈ P8_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) =
      (3 : ℚ) / 2 * (17 / 16) * (19 / 18) * (23 / 22) * (29 / 28) * (31 / 30) *
      (37 / 36) * (41 / 40) := by
    unfold P8_p2_ge_17
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    push_cast
    norm_num
  rw [h_eq]
  norm_num

/-- If `N` is quasiperfect with `ω(N) = 8`, then its second smallest prime factor
    satisfies `p₂(N) ≤ 13`. Parameterized on `OmegaBoundsHyp`. -/
theorem qpn_omega_eq_8_secondPrime_le_13_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 8) :
    secondPrime h_qpn ≤ 13 := by
  by_contra h_gt
  have h_ge_14 : 14 ≤ secondPrime h_qpn := by omega
  have h_p1 : minPrime h_qpn = 3 := qpn_omega_eq_8_minPrime_eq_3_of_cert h_bounds h_qpn h_omega
  have h_le : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ P8_p2_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply prod_ratio_le_of_head_subset N.primeFactors P8_p2_ge_17 (42 + 1) (by decide)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    · intro p hp hp_le
      by_cases hp3 : p = 3
      · subst hp3; decide
      · have hp_erase : p ∈ N.primeFactors.erase (minPrime h_qpn) :=
          Finset.mem_erase.mpr ⟨by omega, hp⟩
        have hp_ge_p2 : secondPrime h_qpn ≤ p :=
          Finset.min'_le (N.primeFactors.erase (minPrime h_qpn)) p hp_erase
        have hp_icc : p ∈ Finset.Icc 14 42 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact primes_Icc_14_42_sub_P8_p2_ge_17 p hp_icc (Nat.prime_of_mem_primeFactors hp)
    · exact P8_p2_ge_17_bounds
    · rw [P8_p2_ge_17_card, h_omega]
  have h_lt_2 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    lt_of_le_of_lt h_le P8_p2_ge_17_prod_lt_2
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  linarith

/-- Combined smallest-prime bounds for `ω(N) = 8`: `p₁(N) = 3 ∧ p₂(N) ≤ 13`. -/
theorem qpn_omega_eq_8_bounds_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card = 8) :
    minPrime h_qpn = 3 ∧ secondPrime h_qpn ≤ 13 :=
  ⟨qpn_omega_eq_8_minPrime_eq_3_of_cert h_bounds h_qpn h_omega,
    qpn_omega_eq_8_secondPrime_le_13_of_cert h_bounds h_qpn h_omega⟩

/-- If `N` is quasiperfect with `gcd(N, 3) = 1` and `ω(N) ≤ 11`, then `35 ∣ N`.
    Parameterized on `OmegaBoundsHyp`. -/
theorem qpn_coprime_3_omega_le_11_dvd_35_of_cert (h_bounds : OmegaBoundsHyp) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card ≤ 11) :
    35 ∣ N := by
  have h5_dvd : 5 ∣ N := by
    by_contra h5_not
    have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5_not).symm
    have h_cop3 : N.Coprime 3 := h_coprime
    have h_cop15 : N.gcd 15 = 1 := h_cop3.mul_right h_cop5
    have h16 := h_bounds.cop15_ge16 h_qpn h_cop15
    simp only [UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND] at h16
    omega
  have h7_dvd : 7 ∣ N := by
    by_contra h7_not
    have h_cop7 : N.Coprime 7 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr h7_not).symm
    have h_cop3 : N.Coprime 3 := h_coprime
    have h_cop21 : N.gcd 21 = 1 := h_cop3.mul_right h_cop7
    have h12 := h_bounds.cop21_ge12 h_qpn h_cop21
    omega
  exact (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5_dvd h7_dvd

end UALBF.QPN.SmallestPrimeBound
