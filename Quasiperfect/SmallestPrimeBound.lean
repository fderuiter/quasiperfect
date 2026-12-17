import NumberTheory.EulerProduct
import Quasiperfect.PrasadSunitha
import Quasiperfect.Coprime3Omega9Cert
/-!
# Smallest Prime Factor Bounds and Forced Prime Prefixes for Quasiperfect Numbers

Proves unconditional general and active-frontier upper bounds on the smallest prime
factors `p₁(N)`, `p₂(N)`, `p₃(N)` and forced prime prefixes of quasiperfect numbers `N`,
with zero `sorry`, zero custom axioms, and zero `native_decide`:

1. `qpn_minPrime_ge_3` and `qpn_minPrime_general_bound`:
   Every quasiperfect number has `3 ≤ p₁(N)` and `3 * p₁(N) < 2 * ω(N) + 6`.
2. `qpn_omega_eq_7_minPrime_eq_3`, `qpn_omega_eq_7_secondPrime_le_13`,
   `qpn_omega_eq_7_bounds`, and `qpn_omega_eq_7_thirdPrime_le_67`:
   If `ω(N) = 7`, then `p₁(N) = 3`, `p₂(N) ≤ 13`, and `p₃(N) ≤ 67`.
3. `qpn_omega_le_14_minPrime_le_5`: If `ω(N) ≤ 14`, then `p₁(N) ≤ 5`.
4. `qpn_omega_eq_8_minPrime_eq_3`, `qpn_omega_eq_8_secondPrime_le_13`, and
   `qpn_omega_eq_8_bounds`: If `ω(N) = 8`, then `p₁(N) = 3` and `p₂(N) ≤ 13`.
5. `qpn_coprime_3_omega_eq_9_dvd_35`, `qpn_coprime_3_omega_eq_9_minPrime_eq_5`,
   `qpn_coprime_3_omega_eq_9_secondPrime_eq_7`, and
   `qpn_coprime_3_omega_eq_9_thirdPrime_le_13`:
   If `gcd(N, 3) = 1` and `ω(N) = 9`, then `35 ∣ N`, `p₁(N) = 5`, `p₂(N) = 7`,
   and `p₃(N) ≤ 13`.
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
@[ualbf_core_theorem]
theorem qpn_minPrime_ge_3 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    3 ≤ minPrime h_qpn :=
  qpn_prime_ge_3 h_qpn (Finset.min'_mem _ _)

/-- General unconditional upper bound on the smallest prime factor of any quasiperfect
    number `N`: `3 * p₁(N) < 2 * ω(N) + 6`. Follows from `qpn_prod_ratio_gt_two` (`2 < ∏ p/(p-1)`)
    and the Layer 1 odd-integer telescoping bound `odd_euler_prod_sq_lt`. -/
@[ualbf_core_theorem]
theorem qpn_minPrime_general_bound {N : ℕ} (h_qpn : IsQuasiperfect N) :
    3 * minPrime h_qpn < 2 * N.primeFactors.card + 6 := by
  have h_ne : N.primeFactors.Nonempty := qpn_primeFactors_nonempty h_qpn
  have h_m_ge3 : 3 ≤ minPrime h_qpn := qpn_minPrime_ge_3 h_qpn
  have h_odd : ∀ p ∈ N.primeFactors, p % 2 = 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hge3 := qpn_prime_ge_3 h_qpn hp
    rcases hprime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have h_ge : ∀ p ∈ N.primeFactors, minPrime h_qpn ≤ p :=
    fun p hp => Finset.min'_le N.primeFactors p hp
  have h_sq_lt := NumberTheory.EulerProduct.odd_euler_prod_sq_lt
    N.primeFactors (minPrime h_qpn) h_m_ge3 h_ne h_odd h_ge
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  have h_four_lt : (4 : ℚ) < (∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))) ^ 2 := by
    nlinarith
  have h_lt : (4 : ℚ) < ((minPrime h_qpn : ℚ) + 2 * (N.primeFactors.card : ℚ) - 2) /
      ((minPrime h_qpn : ℚ) - 2) :=
    lt_trans h_four_lt h_sq_lt
  have hm_q : (3 : ℚ) ≤ (minPrime h_qpn : ℚ) := by exact_mod_cast h_m_ge3
  have hm2_pos : (0 : ℚ) < (minPrime h_qpn : ℚ) - 2 := by linarith
  rw [lt_div_iff₀ hm2_pos] at h_lt
  have h_q : (3 * (minPrime h_qpn : ℚ)) < 2 * (N.primeFactors.card : ℚ) + 6 := by linarith
  exact_mod_cast h_q

/-- If `N` is quasiperfect with `ω(N) = 7`, then its smallest prime factor is `p₁(N) = 3`.
    Follows by contraposition of `qpn_coprime_3_omega_ge_9` together with `qpn_minPrime_ge_3`. -/
@[ualbf_core_theorem]
theorem qpn_omega_eq_7_minPrime_eq_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    minPrime h_qpn = 3 := by
  have h3_dvd : 3 ∣ N := by
    by_contra h_not_dvd
    have h_coprime : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_not_dvd).symm
    have h9 := UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9 h_qpn h_coprime
    omega
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3_dvd, h_qpn.1.ne'⟩
  have h_le : minPrime h_qpn ≤ 3 := Finset.min'_le N.primeFactors 3 h3_mem
  have h_ge : 3 ≤ minPrime h_qpn := qpn_minPrime_ge_3 h_qpn
  omega

/-- If `N` is quasiperfect with `ω(N) ≤ 14`, then `p₁(N) ≤ 5`.
    Follows by contraposition of `qpn_coprime_15_omega_bound`, which forces `3 ∣ N ∨ 5 ∣ N`. -/
@[ualbf_core_theorem]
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
@[ualbf_core_theorem]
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
@[ualbf_core_theorem]
theorem qpn_omega_eq_7_bounds {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    minPrime h_qpn = 3 ∧ secondPrime h_qpn ≤ 13 :=
  ⟨qpn_omega_eq_7_minPrime_eq_3 h_qpn h_omega, qpn_omega_eq_7_secondPrime_le_13 h_qpn h_omega⟩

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
    satisfies `p₃(N) ≤ 67`. Otherwise `p₃(N) ≥ 71`, and since `p₁(N) = 3` and `p₂(N) ≥ 5`,
    Euler monotonicity with `{3, 5, 71, 73, 79, 83, 89}` gives
    `∏ p/(p-1) ≤ 3024658859/1512935424 < 2`, contradicting `qpn_prod_ratio_gt_two`. -/
@[ualbf_core_theorem]
theorem qpn_omega_eq_7_thirdPrime_le_67 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 7) :
    thirdPrime h_qpn ≤ 67 := by
  by_contra h_gt
  have h_ge_68 : 68 ≤ thirdPrime h_qpn := by omega
  have h_p1 : minPrime h_qpn = 3 := qpn_omega_eq_7_minPrime_eq_3 h_qpn h_omega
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
    Follows by contraposition of `qpn_coprime_3_omega_ge_9` together with `qpn_minPrime_ge_3`. -/
@[ualbf_core_theorem]
theorem qpn_omega_eq_8_minPrime_eq_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 8) :
    minPrime h_qpn = 3 := by
  have h3_dvd : 3 ∣ N := by
    by_contra h_not_dvd
    have h_coprime : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h_not_dvd).symm
    have h9 := UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_9 h_qpn h_coprime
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
    satisfies `p₂(N) ≤ 13`. Otherwise `p₂(N) ≥ 17`, and Euler monotonicity with
    `P = {3, 17, 19, 23, 29, 31, 37, 41}` at `T = 43` gives
    `∏ p/(p-1) ≤ 10131543907/5109350400 < 2`, contradicting `qpn_prod_ratio_gt_two`. -/
@[ualbf_core_theorem]
theorem qpn_omega_eq_8_secondPrime_le_13 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 8) :
    secondPrime h_qpn ≤ 13 := by
  by_contra h_gt
  have h_ge_14 : 14 ≤ secondPrime h_qpn := by omega
  have h_p1 : minPrime h_qpn = 3 := qpn_omega_eq_8_minPrime_eq_3 h_qpn h_omega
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
@[ualbf_core_theorem]
theorem qpn_omega_eq_8_bounds {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega : N.primeFactors.card = 8) :
    minPrime h_qpn = 3 ∧ secondPrime h_qpn ≤ 13 :=
  ⟨qpn_omega_eq_8_minPrime_eq_3 h_qpn h_omega, qpn_omega_eq_8_secondPrime_le_13 h_qpn h_omega⟩

/-- Extremal 9-prime set for `3 ∤ N`, `ω(N) = 9`, and `7 ∉ N.primeFactors`. -/
private noncomputable def P9_no7 : Finset ℕ := {5, 11, 13, 17, 19, 23, 29, 31, 37}

private lemma P9_no7_card : P9_no7.card = 9 := by decide

private lemma P9_no7_bounds : ∀ p ∈ P9_no7, 2 ≤ p ∧ p ≤ 39 - 2 := by decide

private lemma primes_Icc_5_38_ne_7_sub_P9_no7 :
    ∀ p ∈ Finset.Icc 5 38, p.Prime → p ≠ 7 → p ∈ P9_no7 := by decide

/-- `∏_{p ∈ {5, 11, 13, 17, 19, 23, 29, 31, 37}} p/(p-1) = 3212440751/1672151040 < 2`. -/
private lemma P9_no7_prod_lt_2 :
    ∏ p ∈ P9_no7, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  have h_eq : ∏ p ∈ P9_no7, ((p : ℚ) / ((p : ℚ) - 1)) =
      (5 : ℚ) / 4 * (11 / 10) * (13 / 12) * (17 / 16) * (19 / 18) * (23 / 22) *
      (29 / 28) * (31 / 30) * (37 / 36) := by
    unfold P9_no7
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    push_cast
    norm_num
  rw [h_eq]
  norm_num

/-- Extremal 9-prime set for `3 ∤ N`, `ω(N) = 9`, `p₁(N) = 5`, `p₂(N) = 7`, and `p₃(N) ≥ 17`. -/
private noncomputable def P9_p3_ge_17 : Finset ℕ := {5, 7, 17, 19, 23, 29, 31, 37, 41}

private lemma P9_p3_ge_17_card : P9_p3_ge_17.card = 9 := by decide

private lemma P9_p3_ge_17_bounds : ∀ p ∈ P9_p3_ge_17, 2 ≤ p ∧ p ≤ (42 + 1) - 2 := by decide

private lemma primes_Icc_14_42_sub_P9_p3_ge_17 :
    ∀ p ∈ Finset.Icc 14 42, p.Prime → p ∈ P9_p3_ge_17 := by decide

/-- `∏_{p ∈ {5, 7, 17, 19, 23, 29, 31, 37, 41}} p/(p-1) = 10131543907/5255331840 < 2`. -/
private lemma P9_p3_ge_17_prod_lt_2 :
    ∏ p ∈ P9_p3_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  have h_eq : ∏ p ∈ P9_p3_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) =
      (5 : ℚ) / 4 * (7 / 6) * (17 / 16) * (19 / 18) * (23 / 22) * (29 / 28) *
      (31 / 30) * (37 / 36) * (41 / 40) := by
    unfold P9_p3_ge_17
    repeat rw [Finset.prod_insert (by decide)]
    rw [Finset.prod_singleton]
    push_cast
    norm_num
  rw [h_eq]
  norm_num

private lemma qpn_coprime_3_omega_eq_9_mem_5_7 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card = 9) :
    5 ∈ N.primeFactors ∧ 7 ∈ N.primeFactors := by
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
        ∏ p ∈ P9_no7, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply prod_ratio_le_of_head_subset N.primeFactors P9_no7 39 (by decide)
      · intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).two_le
      · intro p hp hp_le
        have hp_ne_7 : p ≠ 7 := fun h => h7_not (h ▸ hp)
        have hp_icc : p ∈ Finset.Icc 5 38 := Finset.mem_Icc.mpr ⟨h_ge5 p hp, by omega⟩
        exact primes_Icc_5_38_ne_7_sub_P9_no7 p hp_icc (Nat.prime_of_mem_primeFactors hp) hp_ne_7
      · exact P9_no7_bounds
      · rw [P9_no7_card, h_omega]
    have h_lt_2 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
      lt_of_le_of_lt h_le P9_no7_prod_lt_2
    have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
    linarith
  exact ⟨h5, h7⟩

/-- If `N` is quasiperfect with `gcd(N, 3) = 1` and `ω(N) = 9`, then `35 ∣ N`
    (`5 ∣ N` and `7 ∣ N`). -/
@[ualbf_core_theorem]
theorem qpn_coprime_3_omega_eq_9_dvd_35 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card = 9) :
    35 ∣ N := by
  obtain ⟨h5, h7⟩ := qpn_coprime_3_omega_eq_9_mem_5_7 h_qpn h_coprime h_omega
  have h5_dvd : 5 ∣ N := Nat.dvd_of_mem_primeFactors h5
  have h7_dvd : 7 ∣ N := Nat.dvd_of_mem_primeFactors h7
  exact (by decide : Nat.Coprime 5 7).mul_dvd_of_dvd_of_dvd h5_dvd h7_dvd

/-- If `N` is quasiperfect with `gcd(N, 3) = 1` and `ω(N) = 9`, then `p₁(N) = 5`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_3_omega_eq_9_minPrime_eq_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card = 9) :
    minPrime h_qpn = 5 := by
  have h_ge5 : ∀ p ∈ N.primeFactors, p ≥ 5 := qpn_coprime_3_primes_ge_5 h_qpn h_coprime
  obtain ⟨h5, _⟩ := qpn_coprime_3_omega_eq_9_mem_5_7 h_qpn h_coprime h_omega
  have hle : minPrime h_qpn ≤ 5 := Finset.min'_le N.primeFactors 5 h5
  have hge : 5 ≤ minPrime h_qpn := h_ge5 _ (Finset.min'_mem _ _)
  omega

/-- If `N` is quasiperfect with `gcd(N, 3) = 1` and `ω(N) = 9`, then `p₂(N) = 7`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_3_omega_eq_9_secondPrime_eq_7 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card = 9) :
    secondPrime h_qpn = 7 := by
  have h_ge5 : ∀ p ∈ N.primeFactors, p ≥ 5 := qpn_coprime_3_primes_ge_5 h_qpn h_coprime
  obtain ⟨_, h7⟩ := qpn_coprime_3_omega_eq_9_mem_5_7 h_qpn h_coprime h_omega
  have hp1 : minPrime h_qpn = 5 :=
    qpn_coprime_3_omega_eq_9_minPrime_eq_5 h_qpn h_coprime h_omega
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

/-- If `N` is quasiperfect with `gcd(N, 3) = 1` and `ω(N) = 9`, then `p₃(N) ≤ 13`.
    Otherwise `p₃(N) ≥ 17`, and Euler monotonicity with
    `P = {5, 7, 17, 19, 23, 29, 31, 37, 41}` at `T = 43` gives
    `∏ p/(p-1) ≤ 10131543907/5255331840 < 2`, contradicting `qpn_prod_ratio_gt_two`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_3_omega_eq_9_thirdPrime_le_13 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h_omega : N.primeFactors.card = 9) :
    thirdPrime h_qpn ≤ 13 := by
  by_contra h_gt
  have h_ge_14 : 14 ≤ thirdPrime h_qpn := by omega
  have hp1 : minPrime h_qpn = 5 :=
    qpn_coprime_3_omega_eq_9_minPrime_eq_5 h_qpn h_coprime h_omega
  have hp2 : secondPrime h_qpn = 7 :=
    qpn_coprime_3_omega_eq_9_secondPrime_eq_7 h_qpn h_coprime h_omega
  have h_le : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ P9_p3_ge_17, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply prod_ratio_le_of_head_subset N.primeFactors P9_p3_ge_17 (42 + 1) (by decide)
    · intro p hp
      exact (Nat.prime_of_mem_primeFactors hp).two_le
    · intro p hp hp_le
      by_cases hp5 : p = 5
      · subst hp5; decide
      · by_cases hp7 : p = 7
        · subst hp7; decide
        · have hp_erase1 : p ∈ N.primeFactors.erase (minPrime h_qpn) :=
            Finset.mem_erase.mpr ⟨by omega, hp⟩
          have hp_erase2 : p ∈ (N.primeFactors.erase (minPrime h_qpn)).erase
              (secondPrime h_qpn) :=
            Finset.mem_erase.mpr ⟨by omega, hp_erase1⟩
          have hp_ge_p3 : thirdPrime h_qpn ≤ p := Finset.min'_le _ p hp_erase2
          have hp_icc : p ∈ Finset.Icc 14 42 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact primes_Icc_14_42_sub_P9_p3_ge_17 p hp_icc (Nat.prime_of_mem_primeFactors hp)
    · exact P9_p3_ge_17_bounds
    · rw [P9_p3_ge_17_card, h_omega]
  have h_lt_2 : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < 2 :=
    lt_of_le_of_lt h_le P9_p3_ge_17_prod_lt_2
  have h_gt_2 := qpn_prod_ratio_gt_two h_qpn
  linarith

end UALBF.QPN.SmallestPrimeBound
