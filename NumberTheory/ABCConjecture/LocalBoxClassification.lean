import NumberTheory.ABCConjecture.PrimePowerSigma
import NumberTheory.PrimalityCertSoundness

/-!
# Local Prime-Power Squarefull `σ(p^(2e))` Box Classification (`ε = 1/10, K = 10`)

Instantiates `abc_prime_pow_sigma_squarefull_effective_box` at `ε = 1/10, K = 10` to obtain
the sharp finite box `p ≤ 46, e ≤ 3`, and proves in pure Lean 4 (zero `native_decide`, zero
`sorry`, zero custom axioms) that `(p, e) = (3, 2)` (`σ(3^4) = 121 = 11^2`) is the unique
solution in that box.
-/

namespace NumberTheory.ABCConjecture

open Nat
open NumberTheory.PrimalityCert

/-- Pure-kernel witness criterion: if a prime `q` divides `n > 0` with `¬ (q ^ 2 ∣ n)`,
    then `n` is not squarefull. -/
private lemma not_isSquarefull_of_prime_dvd_not_sq_dvd {n q : ℕ}
    (hq : q.Prime) (hdvd : q ∣ n) (hnsq : ¬ q ^ 2 ∣ n) : ¬ IsSquarefull n := by
  intro hsqf
  have hmem : q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, hdvd, Nat.ne_of_gt hsqf.1⟩
  have hge2 : 2 ≤ n.factorization q := hsqf.2 q hmem
  have hsq_dvd : q ^ 2 ∣ n :=
    dvd_trans (pow_dvd_pow q hge2) (Nat.ordProj_dvd n q)
  exact hnsq hsq_dvd

/-- Direct evaluation of `sigma (p ^ k)` from the geometric-sum identity
    `(p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1)`. -/
private lemma sigma_prime_pow_eq_of_mul {p k s : ℕ} (hp : p.Prime)
    (h : (p - 1) * s + 1 = p ^ (k + 1)) : sigma (p ^ k) = s := by
  have hid := prime_sub_one_mul_sigma_prime_pow_add_one hp k
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hmul : (p - 1) * sigma (p ^ k) = (p - 1) * s := by omega
  exact Nat.eq_of_mul_eq_mul_left hp1 hmul

/-- Helper discharging `¬ IsSquarefull (sigma (p ^ (2 * e)))` from a prime certificate for a
    witness prime `q` with `q ∣ s` and `¬ q ^ 2 ∣ s`. -/
private lemma not_isSquarefull_sigma_of_cert {p e s : ℕ} (hp : p.Prime)
    (hs : (p - 1) * s + 1 = p ^ (2 * e + 1))
    (cert : PrimalityCert) (hcert : checkPrimalityCert cert = true)
    (hdvd : cert.target ∣ s) (hnsq : ¬ cert.target ^ 2 ∣ s) :
    ¬ IsSquarefull (sigma (p ^ (2 * e))) := by
  rw [sigma_prime_pow_eq_of_mul hp hs]
  exact not_isSquarefull_of_prime_dvd_not_sq_dvd (checkPrimalityCert_sound cert hcert) hdvd hnsq

/-- Helper proving `IsSquarefull (sigma (3 ^ 4))` (`sigma (3 ^ 4) = 121 = 11 ^ 2`). -/
private lemma isSquarefull_sigma_3_4 : IsSquarefull (sigma (3 ^ (2 * 2))) := by
  have hsig : sigma (3 ^ (2 * 2)) = 11 ^ 2 :=
    sigma_prime_pow_eq_of_mul (by decide : Nat.Prime 3) (by decide)
  rw [hsig]
  refine ⟨by decide, ?_⟩
  intro q hq
  have h11 : Nat.Prime 11 := by decide
  rw [Nat.primeFactors_pow 11 (by decide : 2 ≠ 0), h11.primeFactors, Finset.mem_singleton] at hq
  subst hq
  rw [Nat.factorization_pow]
  simp [h11.factorization_self]

/-- Complete list of odd primes `p ≤ 46`. -/
private lemma odd_prime_le_46_cases {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hp_le : p ≤ 46) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
      p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 := by
  have h2 : p ≠ 2 := by
    have hmod := Nat.odd_iff.mp hp_odd
    omega
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p <;> first | exact absurd hp (by decide) | omega

/-- Unconditional Layer 1 classification in the finite box `p ≤ 46, 2 ≤ e ≤ 3`:
    `(p, e) = (3, 2)` (`σ(3^4) = 121 = 11^2`) is the unique odd-prime pair with
    squarefull `σ(p^(2e))`, proved in pure Lean 4 without `native_decide`. -/
@[ualbf_core_theorem]
theorem prime_pow_sigma_squarefull_unique_in_box_46_3
    {p e : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hp_le : p ≤ 46)
    (he_ge : 2 ≤ e) (he_le : e ≤ 3) :
    IsSquarefull (sigma (p ^ (2 * e))) ↔ p = 3 ∧ e = 2 := by
  constructor
  · intro hsqf
    rcases odd_prime_le_46_cases hp hp_odd hp_le with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · interval_cases e
      · exact ⟨rfl, rfl⟩
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (3 - 1) * 1093 + 1 = 3 ^ (2 * 3 + 1)) (.smallPrime 1093) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (5 - 1) * 781 + 1 = 5 ^ (2 * 2 + 1)) (.smallPrime 11) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (5 - 1) * 19531 + 1 = 5 ^ (2 * 3 + 1)) (.smallPrime 19531) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (7 - 1) * 2801 + 1 = 7 ^ (2 * 2 + 1)) (.smallPrime 2801) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (7 - 1) * 137257 + 1 = 7 ^ (2 * 3 + 1)) (.smallPrime 29) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (11 - 1) * 16105 + 1 = 11 ^ (2 * 2 + 1)) (.smallPrime 5) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (11 - 1) * 1948717 + 1 = 11 ^ (2 * 3 + 1)) (.smallPrime 43) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (13 - 1) * 30941 + 1 = 13 ^ (2 * 2 + 1)) (.smallPrime 30941) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (13 - 1) * 5229043 + 1 = 13 ^ (2 * 3 + 1)) (.pocklington 5229043 26 5229042 1 [(2, 1), (3, 1), (7, 1), (13, 1), (61, 1), (157, 1)] [.smallPrime 2, .smallPrime 3, .smallPrime 7, .smallPrime 13, .smallPrime 61, .smallPrime 157]) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (17 - 1) * 88741 + 1 = 17 ^ (2 * 2 + 1)) (.smallPrime 88741) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (17 - 1) * 25646167 + 1 = 17 ^ (2 * 3 + 1)) (.pocklington 25646167 3 25646166 1 [(2, 1), (3, 3), (7, 1), (13, 1), (17, 1), (307, 1)] [.smallPrime 2, .smallPrime 3, .smallPrime 7, .smallPrime 13, .smallPrime 17, .smallPrime 307]) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (19 - 1) * 137561 + 1 = 19 ^ (2 * 2 + 1)) (.smallPrime 151) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (19 - 1) * 49659541 + 1 = 19 ^ (2 * 3 + 1)) (.smallPrime 701) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (23 - 1) * 292561 + 1 = 23 ^ (2 * 2 + 1)) (.smallPrime 292561) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (23 - 1) * 154764793 + 1 = 23 ^ (2 * 3 + 1)) (.smallPrime 29) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (29 - 1) * 732541 + 1 = 29 ^ (2 * 2 + 1)) (.smallPrime 732541) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (29 - 1) * 616067011 + 1 = 29 ^ (2 * 3 + 1)) (.smallPrime 7) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (31 - 1) * 954305 + 1 = 31 ^ (2 * 2 + 1)) (.smallPrime 5) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (31 - 1) * 917087137 + 1 = 31 ^ (2 * 3 + 1)) (.pocklington 917087137 5 917087136 1 [(2, 5), (3, 1), (7, 2), (19, 1), (31, 1), (331, 1)] [.smallPrime 2, .smallPrime 3, .smallPrime 7, .smallPrime 19, .smallPrime 31, .smallPrime 331]) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (37 - 1) * 1926221 + 1 = 37 ^ (2 * 2 + 1)) (.smallPrime 11) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (37 - 1) * 2636996587 + 1 = 37 ^ (2 * 3 + 1)) (.smallPrime 71) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (41 - 1) * 2896405 + 1 = 41 ^ (2 * 2 + 1)) (.smallPrime 5) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (41 - 1) * 4868856847 + 1 = 41 ^ (2 * 3 + 1)) (.smallPrime 43) (by decide) (by decide) (by decide) hsqf)
    · interval_cases e
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (43 - 1) * 3500201 + 1 = 43 ^ (2 * 2 + 1)) (.pocklington 3500201 3 3500200 1 [(2, 3), (5, 2), (11, 1), (37, 1), (43, 1)] [.smallPrime 2, .smallPrime 5, .smallPrime 11, .smallPrime 37, .smallPrime 43]) (by decide) (by decide) (by decide) hsqf)
      · exact False.elim (not_isSquarefull_sigma_of_cert hp (by decide : (43 - 1) * 6471871693 + 1 = 43 ^ (2 * 3 + 1)) (.smallPrime 7) (by decide) (by decide) (by decide) hsqf)
  · rintro ⟨rfl, rfl⟩
    exact isSquarefull_sigma_3_4

/-- Concrete local ABC box instantiation at `ε = 1 / 10, K = 10`:
    every odd prime `p` and `e ≥ 2` with squarefull `σ(p^(2e))` satisfies `p ≤ 46 ∧ e ≤ 3`. -/
@[ualbf_conjectural_theorem]
theorem abc_prime_pow_sigma_squarefull_box_eps_1_10_K_10
    (h_abc : ABCConjectureStatement (1 / 10) 10)
    {p e : ℕ} (hp : p.Prime) (hp_odd : Odd p) (he : 2 ≤ e)
    (hsqf : IsSquarefull (sigma (p ^ (2 * e)))) :
    p ≤ 46 ∧ e ≤ 3 := by
  have hnum : (1 + (1 / 10 : ℚ)).num.natAbs = 11 := by norm_num
  have hden : (1 + (1 / 10 : ℚ)).den = 10 := by norm_num
  obtain ⟨hp_le, h3_le⟩ :=
    abc_prime_pow_sigma_squarefull_effective_box h_abc (by norm_num) (by norm_num) (by norm_num)
      hp hp_odd he hsqf
  rw [hnum, hden] at hp_le h3_le
  have hp_46 : p ≤ 46 := by
    have hroot : natRootFloor (10 * 10 - 8 * 11) ((10 : ℚ) ^ (2 * 10)) ≤ 46 := by
      apply natRootFloor_le_of_lt_pow
      · decide
      · positivity
      · norm_num
    omega
  have he_3 : e ≤ 3 := by
    by_contra h_gt
    have he4 : 4 ≤ e := by omega
    have hE48 : 48 ≤ 2 * (2 * e + 1) * 10 - (2 * e + 4) * 11 := by omega
    have h3_48 : (3 : ℚ) ^ 48 ≤ (10 : ℚ) ^ (2 * 10) :=
      le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hE48) h3_le
    norm_num at h3_48
  exact ⟨hp_46, he_3⟩

/-- Complete conditional local classification at `ε = 1 / 10, K = 10`:
    `(p, e) = (3, 2)` (`σ(3^4) = 121 = 11^2`) is the unique odd-prime pair with `e ≥ 2`
    and squarefull `σ(p^(2e))`, proved in pure Lean 4 without `native_decide`. -/
@[ualbf_conjectural_theorem]
theorem abc_prime_pow_sigma_squarefull_unique_eps_1_10_K_10
    (h_abc : ABCConjectureStatement (1 / 10) 10)
    {p e : ℕ} (hp : p.Prime) (hp_odd : Odd p) (he : 2 ≤ e) :
    IsSquarefull (sigma (p ^ (2 * e))) ↔ p = 3 ∧ e = 2 := by
  constructor
  · intro hsqf
    obtain ⟨hp_46, he_3⟩ :=
      abc_prime_pow_sigma_squarefull_box_eps_1_10_K_10 h_abc hp hp_odd he hsqf
    exact (prime_pow_sigma_squarefull_unique_in_box_46_3 hp hp_odd hp_46 he he_3).mp hsqf
  · rintro ⟨rfl, rfl⟩
    exact isSquarefull_sigma_3_4

end NumberTheory.ABCConjecture
