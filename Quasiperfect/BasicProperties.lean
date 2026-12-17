import Quasiperfect.Basic
import NumberTheory.Arithmetic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# QPN Basic Properties

Core theorems about Quasiperfect Numbers (QPNs):
- σ(N) is odd
- QPNs cannot be double squares
- QPNs are odd perfect squares
- All prime exponents of a QPN are even and at least 2
- `gcd(N, σ(N)) = 1` and its exact-valuation exclusion corollary

Every theorem here has `h : IsQuasiperfect N` in its hypothesis.
-/

namespace UALBF.QPN.BasicProperties

open Finset Nat
open UALBF
open NumberTheory.Arithmetic

/--
  Parity of σ(N).
  Because 2n + 1 is inherently odd, σ(N) must be odd.
-/
lemma qpn_sigma_odd {n : ℕ} (h : IsQuasiperfect n) : Odd (sigma n) := by
  exact ⟨n, h.2⟩

lemma square_qpn_parity_obstruction {m : ℕ} (h_qpn : IsQuasiperfect (m^2)) (heven : Even m) : False := by
  have hm_pos : m > 0 := by
    have h_sq_pos : m ^ 2 > 0 := h_qpn.1
    have _hm_zero : m ≠ 0 := by
      intro h
      rw [h] at h_sq_pos
      revert h_sq_pos
      decide
    omega
  rcases extract_odd_factor m hm_pos with ⟨e, u, hm_eq, hu_odd⟩
  have _he_ge_1 : e ≥ 1 := by
    rcases even_iff_two_dvd.mp heven with ⟨k, hk⟩
    by_contra h_contra
    have h_e_zero : e = 0 := by omega
    have h_u_eq : u = 2 * k := by
      calc u = 1 * u := by ring
           _ = 2 ^ e * u := by rw [h_e_zero, pow_zero]
           _ = m := hm_eq.symm
           _ = 2 * k := hk
    have hdvd_u : 2 ∣ u := ⟨k, h_u_eq⟩
    exact hu_odd hdvd_u

  have hm_sq : m ^ 2 = 2 ^ (2 * e) * u ^ 2 := by
    calc m ^ 2 = (2 ^ e * u) ^ 2 := by rw [hm_eq]
         _ = 2 ^ (2 * e) * u ^ 2 := by ring

  have h_sigma : sigma (2 ^ (2 * e) * u ^ 2) = 2 * (2 ^ (2 * e) * u ^ 2) + 1 := by
    have h1 := h_qpn.2
    rw [←hm_sq]
    exact h1

  have h_dvd : (2 ^ (2 * e + 1) - 1) ∣ (u ^ 2 + 1) := by
    have hc := coprime_two_pow_sq_odd_even e u hu_odd
    have h_sigma_mul : sigma (2 ^ (2 * e) * u ^ 2) = sigma (2 ^ (2 * e)) * sigma (u ^ 2) := by
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hc
    rw [sigma_two_pow_eq_sum, geom_sum_two_eq] at h_sigma_mul
    have h_sub_sigma : (2 ^ (2 * e + 1) - 1) * sigma (u ^ 2) = 2 * (2 ^ (2 * e) * u ^ 2) + 1 := by
      calc (2 ^ (2 * e + 1) - 1) * sigma (u ^ 2) = sigma (2 ^ (2 * e) * u ^ 2) := h_sigma_mul.symm
           _ = 2 * (2 ^ (2 * e) * u ^ 2) + 1 := h_sigma
    have h_expand : 2 * (2 ^ (2 * e) * u ^ 2) = 2 ^ (2 * e + 1) * u ^ 2 := by ring
    rw [h_expand] at h_sub_sigma
    set M := 2 ^ (2 * e + 1) - 1
    have hM_add : M + 1 = 2 ^ (2 * e + 1) := by
      have _hM_pos : 2 ^ (2 * e + 1) ≥ 1 := Nat.one_le_pow' (2 * e + 1) 1
      omega
    have _h_alg : M * sigma (u ^ 2) = M * u ^ 2 + (u ^ 2 + 1) := by
      calc M * sigma (u ^ 2) = 2 ^ (2 * e + 1) * u ^ 2 + 1 := h_sub_sigma
           _ = (M + 1) * u ^ 2 + 1 := by rw [← hM_add]
           _ = M * u ^ 2 + u ^ 2 + 1 := by ring
    have h_diff : u ^ 2 + 1 = M * (sigma (u ^ 2) - u ^ 2) := by
      rw [Nat.mul_sub_left_distrib]
      omega
    exact ⟨sigma (u ^ 2) - u ^ 2, h_diff⟩

  have h_mod : (2 ^ (2 * e + 1) - 1) % 4 = 3 := by
    have h_pow_ge : 2 * e + 1 ≥ 2 := by omega
    exact two_pow_sub_one_mod_four h_pow_ge

  have h_prime_factor := mod_four_eq_three_has_prime_factor (2 ^ (2 * e + 1) - 1) (by omega) h_mod
  rcases h_prime_factor with ⟨q, hq_prime, hq_dvdM, hq_mod⟩

  have hqu2 : q ∣ (u ^ 2 + 1) := dvd_trans hq_dvdM h_dvd

  have h_sq_mod : ((u ^ 2 + 1 : ℕ) : ZMod q) = 0 := by
    rcases hqu2 with ⟨c, hc⟩
    rw [hc, Nat.cast_mul, CharP.cast_eq_zero (ZMod q) q, zero_mul]

  have h_sq_eq : (u : ZMod q) ^ 2 = -1 := by
    have h_cast : ((u ^ 2 : ℕ) : ZMod q) = (u : ZMod q) ^ 2 := by exact Nat.cast_pow u 2
    have h_cast_add : ((u ^ 2 + 1 : ℕ) : ZMod q) = ((u ^ 2 : ℕ) : ZMod q) + 1 := by
      push_cast
      rfl
    calc (u : ZMod q) ^ 2 = ((u ^ 2 + 1 : ℕ) : ZMod q) - 1 := by rw [h_cast_add, h_cast]; ring
         _ = 0 - 1 := by rw [h_sq_mod]
         _ = -1 := by ring

  have h_is_sq : IsSquare (-1 : ZMod q) := by
    use (u : ZMod q)
    calc -1 = (u : ZMod q) ^ 2 := h_sq_eq.symm
         _ = (u : ZMod q) * (u : ZMod q) := by ring

  haveI : Fact q.Prime := ⟨hq_prime⟩
  have h_not_3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp h_is_sq

  have h_contra : q % 4 ≠ 3 := h_not_3
  exact h_contra hq_mod

/-- An even QPN would require n = 2m^2 (abundancy limit & parity structural necessity). -/
lemma even_qpn_implies_double_square {n : ℕ} (h : IsQuasiperfect n) (heven : Even n) :
  ∃ m : ℕ, n = 2 * m ^ 2 := by
  have h_odd_sigma : Odd (sigma n) := qpn_sigma_odd h
  have h_or : (∃ m : ℕ, n = m ^ 2) ∨ (∃ m : ℕ, n = 2 * m ^ 2) :=
    (odd_sigma_iff_square_or_double_square n h.1).mp h_odd_sigma
  rcases h_or with ⟨m, rfl⟩ | ⟨m, hm_dbl⟩
  · have hm_even : Even m := by
      cases Nat.even_or_odd m with
      | inl he => exact he
      | inr ho =>
        have ho_sq : Odd (m^2) := Odd.pow ho
        have h_contra : ¬ Even (m^2) := fun h_even => by
          rcases ho_sq with ⟨k, hk⟩
          rcases h_even with ⟨j, hj⟩
          omega
        exact False.elim (h_contra heven)
    have h_false := square_qpn_parity_obstruction h hm_even
    exact False.elim h_false
  · exact ⟨m, hm_dbl⟩

/-- A double square cannot be a QPN due to abundancy limits and parity contradiction. -/
lemma qpn_not_double_square {n : ℕ} (h : IsQuasiperfect n) :
  ¬ ∃ m : ℕ, n = 2 * m ^ 2 := by
  rintro ⟨m, hm⟩
  have _hn_pos : n > 0 := h.1
  have hm_pos : m > 0 := by
    by_contra h_contra
    have h_m_zero : m = 0 := by omega
    have _h_n_zero : n = 0 := by
      calc n = 2 * m ^ 2 := hm
           _ = 2 * 0 ^ 2 := by rw [h_m_zero]
           _ = 0 := by ring
    omega
  rcases extract_odd_factor m hm_pos with ⟨e, u, h_m_decomp, h_u_not_even⟩
  have h_sigma_n : sigma n % 3 = 0 := by
    have h_n_eq : n = 2 * (2 ^ e * u) ^ 2 := by
      calc n = 2 * m ^ 2 := hm
           _ = 2 * (2 ^ e * u) ^ 2 := by rw [h_m_decomp]
    rw [h_n_eq]
    exact double_sq_sigma_mod_three e u h_u_not_even
  have h_qpn_eq : sigma n = 2 * n + 1 := h.2
  have h_sigma_n_alt : sigma n = 4 * m ^ 2 + 1 := by
    calc sigma n = 2 * n + 1 := h_qpn_eq
         _ = 2 * (2 * m ^ 2) + 1 := by rw [hm]
         _ = 4 * m ^ 2 + 1 := by ring
  have h_mod_ne_zero : sigma n % 3 ≠ 0 := by
    rw [h_sigma_n_alt]
    exact four_sq_add_one_mod_three_ne_zero m
  exact h_mod_ne_zero h_sigma_n

/--
  QPNs are Odd Perfect Squares.
  A known number-theoretic fact states that if σ(n) is odd, n is either a
  perfect square or twice a perfect square. Because an even QPN would require
  n = 2m^2 (leading to a contradiction in abundancy limits and parity), n must
  be an odd perfect square.
-/
@[ualbf_core_theorem]
theorem qpn_is_odd_square {n : ℕ} (h : IsQuasiperfect n) :
  Odd n ∧ ∃ m : ℕ, n = m ^ 2 := by
  have h_odd_sigma : Odd (sigma n) := qpn_sigma_odd h
  have h_sq_or_dbl : (∃ m : ℕ, n = m ^ 2) ∨ (∃ m : ℕ, n = 2 * m ^ 2) :=
    (odd_sigma_iff_square_or_double_square n h.1).mp h_odd_sigma
  have h_not_dbl : ¬ ∃ m : ℕ, n = 2 * m ^ 2 := qpn_not_double_square h
  have h_is_sq : ∃ m : ℕ, n = m ^ 2 := by
    rcases h_sq_or_dbl with h_sq | h_dbl
    · exact h_sq
    · exact False.elim (h_not_dbl h_dbl)
  have h_odd_n : Odd n := by
    rcases Nat.even_or_odd n with h_even | h_odd
    · have h_dbl := even_qpn_implies_double_square h h_even
      exact False.elim (h_not_dbl h_dbl)
    · exact h_odd
  exact ⟨h_odd_n, h_is_sq⟩

/-- For a QPN (which is an odd square `m^2`), every prime in its factorization
    has an even exponent. -/
lemma qpn_factorization_even {N : ℕ} (h_qpn : IsQuasiperfect N) (p : ℕ) :
    2 ∣ N.factorization p := by
  obtain ⟨_, m, hm⟩ := qpn_is_odd_square h_qpn
  have hm_sq : N.factorization p = 2 * m.factorization p := by
    rw [hm, Nat.factorization_pow]
    simp [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ⟨m.factorization p, hm_sq⟩

/-- For a QPN (which is an odd square `m^2`), every prime factor has exponent at least 2. -/
lemma qpn_factorization_ge_two {N : ℕ} (h_qpn : IsQuasiperfect N)
    {p : ℕ} (hp : p ∈ N.primeFactors) : 2 ≤ N.factorization p := by
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have h1 : 1 ≤ N.factorization p :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  omega

/-- Every prime factor `p` of a QPN `N` satisfies `ExactValuation p (N.factorization p) N`. -/
lemma qpn_exact_val {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ExactValuation p (N.factorization p) N := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hN : N ≠ 0 := h_qpn.1.ne'
  refine ⟨(hprime.pow_dvd_iff_le_factorization hN).mpr le_rfl, ?_⟩
  intro h_dvd
  have h_le := (hprime.pow_dvd_iff_le_factorization hN).mp h_dvd
  omega

/-- Every quasiperfect number `N` is coprime to `σ(N)`, immediate from `σ(N) = 2N + 1`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_sigma {N : ℕ} (h_qpn : IsQuasiperfect N) :
    Nat.Coprime N (sigma N) := by
  rw [h_qpn.2]
  rw [Nat.coprime_iff_gcd_eq_one]
  have h1 : Nat.gcd N (2 * N + 1) ∣ N := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd N (2 * N + 1) ∣ 2 * N + 1 := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd N (2 * N + 1) ∣ 2 * N := dvd_mul_of_dvd_right h1 2
  have h4 : Nat.gcd N (2 * N + 1) ∣ 1 := by
    have := (Nat.dvd_add_right h3).mp h2
    exact this
  exact Nat.eq_one_of_dvd_one h4

/-- No prime dividing `σ(N)` can divide a quasiperfect number `N`. -/
lemma qpn_dvd_sigma_not_dvd {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q.Prime) (h_sig : q ∣ sigma N) : ¬ (q ∣ N) := by
  intro h_dvd
  have h_g := Nat.dvd_gcd h_dvd h_sig
  rw [(qpn_coprime_sigma h_qpn).gcd_eq_one] at h_g
  exact hq.not_dvd_one h_g

/-- Relational exclusion corollary of `qpn_coprime_sigma`: if `p^(2e) ‖ N` and
    `q ∣ σ(p^(2e))` for primes `p, q`, then `q ∤ N`. -/
@[ualbf_core_theorem]
theorem qpn_exact_val_sigma_not_dvd {N p e q : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p.Prime) (hq : q.Prime)
    (h_exact : ExactValuation p (2 * e) N) (hdvd : q ∣ sigma (p ^ (2 * e))) :
    ¬ (q ∣ N) := by
  obtain ⟨k, hk⟩ := h_exact.1
  have hk_not_dvd : ¬ (p ∣ k) := by
    intro h_p_dvd_k
    obtain ⟨m, hm⟩ := h_p_dvd_k
    have h_contra : p ^ (2 * e + 1) ∣ N := by
      rw [hk, hm, pow_add, pow_one]
      exact ⟨m, by rw [Nat.mul_assoc]⟩
    exact h_exact.2 h_contra
  have h_coprime_p_k : Nat.Coprime p k :=
    (Nat.Prime.coprime_iff_not_dvd hp).mpr hk_not_dvd
  have h_coprime : Nat.Coprime (p ^ (2 * e)) k :=
    Nat.Coprime.pow_left (2 * e) h_coprime_p_k
  have h_sigma_dvd : sigma (p ^ (2 * e)) ∣ sigma N := by
    have h_sigma_mul : sigma N = sigma (p ^ (2 * e)) * sigma k := by
      rw [hk]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul h_coprime
    rw [h_sigma_mul]
    exact dvd_mul_right _ _
  exact qpn_dvd_sigma_not_dvd h_qpn hq (dvd_trans hdvd h_sigma_dvd)

end UALBF.QPN.BasicProperties
