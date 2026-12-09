import UALBF.QPN.PrasadSunitha

/-!
# Smallest Prime Factor Bounds and Forced Prime Prefixes for Quasiperfect Numbers

Proves unconditional upper bounds on the smallest prime factors `p₁(N)`, `p₂(N)`, `p₃(N)`
and forced prime prefixes of quasiperfect numbers `N`, with zero `sorry`, zero custom
axioms, and zero `native_decide`:

1. `qpn_minPrime_ge_3`: Every quasiperfect number has `p₁(N) ≥ 3`.
2. `qpn_omega_eq_7_minPrime_eq_3` and `qpn_omega_eq_7_secondPrime_le_13`
   (combined in `qpn_omega_eq_7_bounds`): If `ω(N) = 7`, then `p₁(N) = 3` and `p₂(N) ≤ 13`.
3. `qpn_omega_le_14_minPrime_le_5`: If `ω(N) ≤ 14`, then `p₁(N) ≤ 5`.
4. `qpn_coprime_3_omega_eq_8_dvd_385` and `qpn_coprime_3_omega_eq_8_primes`:
   If `gcd(N, 3) = 1` and `ω(N) = 8`, then `385 ∣ N` and `(p₁(N), p₂(N), p₃(N)) = (5, 7, 11)`.
-/

namespace UALBF.QPN.SmallestPrimeBound

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.PrasadSunitha

/-- Every quasiperfect number has at least one prime factor (in fact at least 7, by
    `qpn_omega_bound`). -/
lemma qpn_primeFactors_nonempty {N : ℕ} (h_qpn : IsQuasiperfect N) :
    N.primeFactors.Nonempty := by
  have h7 := qpn_omega_bound h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND] at h7
  exact Finset.card_pos.mp (by omega)

/-- The smallest prime factor `p₁(N)` of a quasiperfect number `N`, defined via `Finset.min'`. -/
noncomputable def minPrime {N : ℕ} (h_qpn : IsQuasiperfect N) : ℕ :=
  N.primeFactors.min' (qpn_primeFactors_nonempty h_qpn)

/-- Erasing `p₁(N)` from `N.primeFactors` leaves a nonempty set (since `ω(N) ≥ 7`). -/
lemma qpn_erase_minPrime_nonempty {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (N.primeFactors.erase (minPrime h_qpn)).Nonempty := by
  have h7 := qpn_omega_bound h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND] at h7
  have hmem : minPrime h_qpn ∈ N.primeFactors := Finset.min'_mem _ _
  have hcard : (N.primeFactors.erase (minPrime h_qpn)).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hmem
  exact Finset.card_pos.mp (by omega)

/-- The second smallest prime factor `p₂(N)` of a quasiperfect number `N`. -/
noncomputable def secondPrime {N : ℕ} (h_qpn : IsQuasiperfect N) : ℕ :=
  (N.primeFactors.erase (minPrime h_qpn)).min' (qpn_erase_minPrime_nonempty h_qpn)

/-- Erasing `p₁(N)` and `p₂(N)` from `N.primeFactors` leaves a nonempty set (since `ω(N) ≥ 7`). -/
lemma qpn_erase_two_primes_nonempty {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ((N.primeFactors.erase (minPrime h_qpn)).erase (secondPrime h_qpn)).Nonempty := by
  have h7 := qpn_omega_bound h_qpn
  simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND] at h7
  have hmem1 : minPrime h_qpn ∈ N.primeFactors := Finset.min'_mem _ _
  have hmem2 : secondPrime h_qpn ∈ N.primeFactors.erase (minPrime h_qpn) := Finset.min'_mem _ _
  have hcard1 : (N.primeFactors.erase (minPrime h_qpn)).card = N.primeFactors.card - 1 :=
    Finset.card_erase_of_mem hmem1
  have hcard2 : ((N.primeFactors.erase (minPrime h_qpn)).erase (secondPrime h_qpn)).card =
      (N.primeFactors.erase (minPrime h_qpn)).card - 1 :=
    Finset.card_erase_of_mem hmem2
  exact Finset.card_pos.mp (by omega)

/-- The third smallest prime factor `p₃(N)` of a quasiperfect number `N`. -/
noncomputable def thirdPrime {N : ℕ} (h_qpn : IsQuasiperfect N) : ℕ :=
  ((N.primeFactors.erase (minPrime h_qpn)).erase (secondPrime h_qpn)).min'
    (qpn_erase_two_primes_nonempty h_qpn)

/-- Every prime factor of a quasiperfect number is at least 3, since `N` is odd. -/
lemma qpn_prime_ge_3 {N p : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    3 ≤ p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have h_ne_2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := (qpn_is_odd_square h_qpn).1
    omega
  have h_ge_2 := hprime.two_le
  omega

/-- The smallest prime factor of any quasiperfect number is at least 3 (`2 ∉ N.primeFactors`). -/
theorem qpn_minPrime_ge_3 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    3 ≤ minPrime h_qpn :=
  qpn_prime_ge_3 h_qpn (Finset.min'_mem _ _)

/-- If `N` is quasiperfect with `ω(N) = 7`, then its smallest prime factor is `p₁(N) = 3`.
    Follows by contraposition of `qpn_coprime_3_omega_bound` (`ω(N) ≥ 8` when `3 ∤ N`)
    together with `qpn_minPrime_ge_3`. -/
theorem qpn_omega_eq_7_minPrime_eq_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    minPrime h_qpn = 3 := by
  have h3_dvd : 3 ∣ N := by
    by_contra h_not_dvd
    have h_coprime : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_not_dvd).symm
    have h8 := qpn_coprime_3_omega_bound h_qpn h_coprime
    simp only [UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at h8
    omega
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd, h_qpn.1.ne'⟩
  have h_le : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 h3_mem
  have h_ge : 3 ≤ minPrime h_qpn := qpn_minPrime_ge_3 h_qpn
  omega

/-- If `N` is quasiperfect with `ω(N) ≤ 14`, then `p₁(N) ≤ 5`.
    Follows by contraposition of `qpn_coprime_15_omega_bound`, which forces `3 ∣ N ∨ 5 ∣ N`. -/
theorem qpn_omega_le_14_minPrime_le_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card ≤ 14) :
    minPrime h_qpn ≤ 5 := by
  have h35 : 3 ∣ N ∨ 5 ∣ N := by
    by_contra h_neither
    push Not at h_neither
    have h_cop3 : N.Coprime 3 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_neither.1).symm
    have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h_neither.2).symm
    have h_cop15 : N.gcd 15 = 1 := h_cop3.mul_right h_cop5
    have h15 := qpn_coprime_15_omega_bound h_qpn h_cop15
    simp only [UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND] at h15
    omega
  rcases h35 with h3 | h5
  · have h3_mem : 3 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
    have h_le : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 h3_mem
    omega
  · have h5_mem : 5 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
    exact Finset.min'_le N.primeFactors 5 h5_mem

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
    satisfies `p₂(N) ≤ 13`. Otherwise `p₂(N) ≥ 17`, and Euler monotonicity with
    `P = {3, 17, 19, 23, 29, 31, 37}` at `T = 41` gives `∏ p/(p-1) ≤ 1.934577 < 2`,
    contradicting `qpn_prod_ratio_gt_two`. -/
theorem qpn_omega_eq_7_secondPrime_le_13 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    secondPrime h_qpn ≤ 13 := by
  by_contra h_gt
  have h_ge_14 : 14 ≤ secondPrime h_qpn := by omega
  have h_p1 : minPrime h_qpn = 3 := qpn_omega_eq_7_minPrime_eq_3 h_qpn h_omega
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
theorem qpn_omega_eq_7_bounds {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    minPrime h_qpn = 3 ∧ secondPrime h_qpn ≤ 13 :=
  ⟨qpn_omega_eq_7_minPrime_eq_3 h_qpn h_omega, qpn_omega_eq_7_secondPrime_le_13 h_qpn h_omega⟩

/-- Extremal 8-prime set for `3 ∤ N`, `ω(N) = 8`, and `7 ∉ N.primeFactors`. -/
private noncomputable def P8_no7 : Finset ℕ := {5, 11, 13, 17, 19, 23, 29, 31}

private lemma P8_no7_card : P8_no7.card = 8 := by decide

private lemma P8_no7_bounds : ∀ p ∈ P8_no7, 2 ≤ p ∧ p ≤ 37 - 2 := by decide

private lemma primes_Icc_5_36_ne_7_sub_P8_no7 :
    ∀ p ∈ Finset.Icc 5 36, p.Prime → p ≠ 7 → p ∈ P8_no7 := by decide

/-- `∏_{p ∈ {5, 11, 13, 17, 19, 23, 29, 31}} p/(p-1) ≈ 1.869220 < 2`. -/
private lemma P8_no7_prod_lt_2 :
    ∏ p ∈ P8_no7, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  have h_eq : ∏ p ∈ P8_no7, ((p : ℚ) / ((p : ℚ) - 1)) =
      (5 : ℚ) / 4 * (11 / 10) * (13 / 12) * (17 / 16) * (19 / 18) * (23 / 22) *
      (29 / 28) * (31 / 30) := by
    unfold P8_no7
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    push_cast
    norm_num
  rw [h_eq]
  norm_num

/-- Extremal 8-prime set for `3 ∤ N`, `ω(N) = 8`, and `11 ∉ N.primeFactors`. -/
private noncomputable def P8_no11 : Finset ℕ := {5, 7, 13, 17, 19, 23, 29, 31}

private lemma P8_no11_card : P8_no11.card = 8 := by decide

private lemma P8_no11_bounds : ∀ p ∈ P8_no11, 2 ≤ p ∧ p ≤ 37 - 2 := by decide

private lemma primes_Icc_5_36_ne_11_sub_P8_no11 :
    ∀ p ∈ Finset.Icc 5 36, p.Prime → p ≠ 11 → p ∈ P8_no11 := by decide

/-- `∏_{p ∈ {5, 7, 13, 17, 19, 23, 29, 31}} p/(p-1) ≈ 1.982506 < 2`. -/
private lemma P8_no11_prod_lt_2 :
    ∏ p ∈ P8_no11, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  have h_eq : ∏ p ∈ P8_no11, ((p : ℚ) / ((p : ℚ) - 1)) =
      (5 : ℚ) / 4 * (7 / 6) * (13 / 12) * (17 / 16) * (19 / 18) * (23 / 22) *
      (29 / 28) * (31 / 30) := by
    unfold P8_no11
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    push_cast
    norm_num
  rw [h_eq]
  norm_num

private lemma qpn_coprime_3_omega_eq_8_mem_5_7_11 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card = 8) :
    5 ∈ N.primeFactors ∧ 7 ∈ N.primeFactors ∧ 11 ∈ N.primeFactors := by
  have h_ge5 : ∀ p ∈ N.primeFactors, p ≥ 5 := qpn_coprime_3_primes_ge_5 h_qpn h_coprime
  have h5 : 5 ∈ N.primeFactors := by
    by_contra h5_not
    have h5_not_dvd : ¬ 5 ∣ N := fun hdvd =>
      h5_not (Nat.mem_primeFactors.mpr ⟨by decide, hdvd, h_qpn.1.ne'⟩)
    have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5_not_dvd).symm
    have h_cop3 : N.Coprime 3 := h_coprime
    have h_cop15 : N.gcd 15 = 1 := h_cop3.mul_right h_cop5
    have h15 := qpn_coprime_15_omega_bound h_qpn h_cop15
    simp only [UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND] at h15
    omega
  have h7 : 7 ∈ N.primeFactors := by
    by_contra h7_not
    have h_le : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ∏ p ∈ P8_no7, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply prod_ratio_le_of_head_subset N.primeFactors P8_no7 37 (by decide)
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).two_le
      · intro p hp hp_le
        have hp_ne_7 : p ≠ 7 := fun h => h7_not (h ▸ hp)
        have hp_icc : p ∈ Finset.Icc 5 36 := Finset.mem_Icc.mpr ⟨h_ge5 p hp, by omega⟩
        exact primes_Icc_5_36_ne_7_sub_P8_no7 p hp_icc (Nat.prime_of_mem_primeFactors hp) hp_ne_7
      · exact P8_no7_bounds
      · rw [P8_no7_card, h_omega]
    have h_lt_2 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
      lt_of_le_of_lt h_le P8_no7_prod_lt_2
    have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
    linarith
  have h11 : 11 ∈ N.primeFactors := by
    by_contra h11_not
    have h_le : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ∏ p ∈ P8_no11, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply prod_ratio_le_of_head_subset N.primeFactors P8_no11 37 (by decide)
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).two_le
      · intro p hp hp_le
        have hp_ne_11 : p ≠ 11 := fun h => h11_not (h ▸ hp)
        have hp_icc : p ∈ Finset.Icc 5 36 := Finset.mem_Icc.mpr ⟨h_ge5 p hp, by omega⟩
        exact primes_Icc_5_36_ne_11_sub_P8_no11 p hp_icc (Nat.prime_of_mem_primeFactors hp) hp_ne_11
      · exact P8_no11_bounds
      · rw [P8_no11_card, h_omega]
    have h_lt_2 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
      lt_of_le_of_lt h_le P8_no11_prod_lt_2
    have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
    linarith
  exact ⟨h5, h7, h11⟩

/-- If `N` is quasiperfect with `gcd(N, 3) = 1` and `ω(N) = 8`, then `385 ∣ N`
    (`5 ∣ N`, `7 ∣ N`, and `11 ∣ N`). -/
theorem qpn_coprime_3_omega_eq_8_dvd_385 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card = 8) :
    385 ∣ N := by
  obtain ⟨h5, h7, h11⟩ := qpn_coprime_3_omega_eq_8_mem_5_7_11 h_qpn h_coprime h_omega
  have h5_dvd : 5 ∣ N := Nat.dvd_of_mem_primeFactors h5
  have h7_dvd : 7 ∣ N := Nat.dvd_of_mem_primeFactors h7
  have h11_dvd : 11 ∣ N := Nat.dvd_of_mem_primeFactors h11
  have h35_dvd : 35 ∣ N := (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5_dvd h7_dvd
  exact (by decide : Nat.Coprime 35 11).mul_dvd_of_dvd_of_dvd h35_dvd h11_dvd

/-- If `N` is quasiperfect with `gcd(N, 3) = 1` and `ω(N) = 8`, then its three smallest
    prime factors are forced to be `p₁(N) = 5`, `p₂(N) = 7`, and `p₃(N) = 11`. -/
theorem qpn_coprime_3_omega_eq_8_primes {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card = 8) :
    minPrime h_qpn = 5 ∧ secondPrime h_qpn = 7 ∧ thirdPrime h_qpn = 11 := by
  have h_ge5 : ∀ p ∈ N.primeFactors, p ≥ 5 := qpn_coprime_3_primes_ge_5 h_qpn h_coprime
  obtain ⟨h5, h7, h11⟩ := qpn_coprime_3_omega_eq_8_mem_5_7_11 h_qpn h_coprime h_omega
  have hp1 : minPrime h_qpn = 5 := by
    have hle : minPrime h_qpn ≤ 5 := Finset.min'_le N.primeFactors 5 h5
    have hge : 5 ≤ minPrime h_qpn := h_ge5 _ (Finset.min'_mem _ _)
    omega
  have hp2 : secondPrime h_qpn = 7 := by
    have h7_erase : 7 ∈ N.primeFactors.erase (minPrime h_qpn) :=
      Finset.mem_erase.mpr ⟨by omega, h7⟩
    have hle : secondPrime h_qpn ≤ 7 := Finset.min'_le _ 7 h7_erase
    have hmem : secondPrime h_qpn ∈ N.primeFactors.erase (minPrime h_qpn) := Finset.min'_mem _ _
    have hne5 : secondPrime h_qpn ≠ 5 := by
      have := (Finset.mem_erase.mp hmem).1
      omega
    have hge5 : 5 ≤ secondPrime h_qpn := h_ge5 _ (Finset.mem_erase.mp hmem).2
    have hprime : (secondPrime h_qpn).Prime :=
      Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hmem).2
    have hne6 : secondPrime h_qpn ≠ 6 := by
      intro h6; rw [h6] at hprime; revert hprime; decide
    omega
  have hp3 : thirdPrime h_qpn = 11 := by
    have h11_erase : 11 ∈ (N.primeFactors.erase (minPrime h_qpn)).erase (secondPrime h_qpn) :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, h11⟩⟩
    have hle : thirdPrime h_qpn ≤ 11 := Finset.min'_le _ 11 h11_erase
    have hmem : thirdPrime h_qpn ∈
        (N.primeFactors.erase (minPrime h_qpn)).erase (secondPrime h_qpn) := Finset.min'_mem _ _
    have hne7 : thirdPrime h_qpn ≠ 7 := by
      have := (Finset.mem_erase.mp hmem).1
      omega
    have hmem1 := (Finset.mem_erase.mp hmem).2
    have hne5 : thirdPrime h_qpn ≠ 5 := by
      have := (Finset.mem_erase.mp hmem1).1
      omega
    have hmemN := (Finset.mem_erase.mp hmem1).2
    have hge5 : 5 ≤ thirdPrime h_qpn := h_ge5 _ hmemN
    have hprime : (thirdPrime h_qpn).Prime := Nat.prime_of_mem_primeFactors hmemN
    have hne6 : thirdPrime h_qpn ≠ 6 := by intro h; rw [h] at hprime; revert hprime; decide
    have hne8 : thirdPrime h_qpn ≠ 8 := by intro h; rw [h] at hprime; revert hprime; decide
    have hne9 : thirdPrime h_qpn ≠ 9 := by intro h; rw [h] at hprime; revert hprime; decide
    have hne10 : thirdPrime h_qpn ≠ 10 := by intro h; rw [h] at hprime; revert hprime; decide
    omega
  exact ⟨hp1, hp2, hp3⟩

end UALBF.QPN.SmallestPrimeBound
