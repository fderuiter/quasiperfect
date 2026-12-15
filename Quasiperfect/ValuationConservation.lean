import NumberTheory.Cyclotomic
import NumberTheory.MultiplicativeOrder
import Quasiperfect.BasicProperties
import Quasiperfect.Valuation
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Global `q`-adic Valuation Conservation and `3 ∤ N` Mod-9 Dichotomy for QPNs

Layer 2 theorems deriving exact global `q`-adic valuation conservation for
quasiperfect numbers (`σ(N) = 2N + 1`) from the Layer 1 odd-prime Lifting the
Exponent (LTE) formulas in `UALBF.Pure.Cyclotomic` and
`UALBF.Pure.MultiplicativeOrder`:

- `qpn_factorization_two_mul_add_one`:
  `v_q(2N + 1) = ∑_{p ∈ N.primeFactors} v_q(σ(p^{v_p(N)}))` for every `q`.
- `qpn_exists_prime_mod_three_eq_one_of_not_dvd`:
  whenever `3 ∤ N`, there exists `p ∈ N.primeFactors` with `p ≡ 1 (mod 3)` and
  `v_p(N) ≡ 2 (mod 6)`.
- Complete unconditional `3 ∤ N` mod-9 dichotomy (`qpn_not_three_dvd_mod_nine_dichotomy`,
  `qpn_mod_nine_one_or_seven_unique_prime`, `qpn_mod_nine_four_dichotomy`):
  - `N % 9 ∈ {1, 7}` forces `v_3(2N + 1) = 1`, a unique `p₀ ≡ 1 (mod 3)` with
    `v_{p₀}(N) % 18 ∈ {2, 14}`, and `v_p(N) ≥ 4` for every other `p ≡ 1 (mod 3)`.
  - `N % 9 = 4` forces `v_3(2N + 1) ≥ 2`, yielding either two distinct primes
    `p ≡ 1 (mod 3)` with `v_p(N) % 6 = 2` or one prime `p ≡ 1 (mod 3)` with
    `v_p(N) % 18 = 8` (`v_p(N) ≥ 8`).
- General odd-prime `v_q(2N + 1) = 1` uniqueness and `v_q(2N + 1) ≥ 2`
  multiplicity templates, instantiated for `q ∈ {11, 17, 19}`.
-/

namespace UALBF.QPN.ValuationConservation

open UALBF
open UALBF.Pure.Cyclotomic
open UALBF.Pure.MultiplicativeOrder
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation

/-! ### Part 1: Global `q`-adic Valuation Conservation -/

private lemma sigma_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) := by
  have h_lhs : sigma N =
      ∏ p ∈ N.primeFactors, ∑ k ∈ Finset.range (N.factorization p + 1), p ^ k := by
    unfold sigma
    rw [Nat.sum_divisors hN]
  rw [h_lhs]
  apply Finset.prod_congr rfl
  intro p hp
  exact (sigma_pp_eq_geom (Nat.prime_of_mem_primeFactors hp)).symm

private lemma sigma_prime_pow_ne_zero {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) ≠ 0 := by
  have hpos : 0 < sigma (p ^ e) :=
    lt_of_lt_of_le (Nat.pow_pos hp.pos) (sigma_ge_self (Nat.pow_pos hp.pos))
  exact hpos.ne'

/-- **Global `q`-adic valuation conservation for QPNs**:
    for any quasiperfect number `N` and any natural number `q`,
    `v_q(2N + 1) = ∑_{p ∈ N.primeFactors} v_q(σ(p^{v_p(N)}))`. -/
@[ualbf_core_theorem]
theorem qpn_factorization_two_mul_add_one {N q : ℕ} (h_qpn : IsQuasiperfect N) :
    (2 * N + 1).factorization q =
      ∑ p ∈ N.primeFactors, (sigma (p ^ N.factorization p)).factorization q := by
  rw [← h_qpn.2, sigma_eq_prod_primeFactors h_qpn.1.ne']
  have hne : ∀ p ∈ N.primeFactors, sigma (p ^ N.factorization p) ≠ 0 := by
    intro p hp
    exact sigma_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hp)
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]

/-! ### Part 2: General Odd-Prime Uniqueness and Multiplicity Templates -/

private lemma finset_sum_eq_one_elim {s : Finset ℕ} {f : ℕ → ℕ}
    (hsum : ∑ x ∈ s, f x = 1) :
    ∃ x₀ ∈ s, f x₀ = 1 ∧ ∀ x ∈ s, x ≠ x₀ → f x = 0 := by
  have hne : ∃ x ∈ s, f x ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ x ∈ s, f x = 0 := Finset.sum_eq_zero hall
    omega
  obtain ⟨x₀, hx₀, hfx₀⟩ := hne
  have hle : f x₀ ≤ ∑ x ∈ s, f x :=
    Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hx₀
  have hfx₀_eq : f x₀ = 1 := by omega
  refine ⟨x₀, hx₀, hfx₀_eq, ?_⟩
  intro x hx hne_x
  have hsplit : ∑ y ∈ s, f y = f x₀ + ∑ y ∈ s.erase x₀, f y :=
    (Finset.add_sum_erase s f hx₀).symm
  have herase_zero : ∑ y ∈ s.erase x₀, f y = 0 := by omega
  have hmem_erase : x ∈ s.erase x₀ := Finset.mem_erase.mpr ⟨hne_x, hx⟩
  have hle_e : f x ≤ ∑ y ∈ s.erase x₀, f y :=
    Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hmem_erase
  omega

private lemma finset_sum_ge_two_elim {s : Finset ℕ} {f : ℕ → ℕ}
    (hsum : 2 ≤ ∑ x ∈ s, f x) :
    (∃ x₁ ∈ s, ∃ x₂ ∈ s, x₁ ≠ x₂ ∧ 1 ≤ f x₁ ∧ 1 ≤ f x₂) ∨
    (∃ x ∈ s, 2 ≤ f x) := by
  by_cases hbig : ∃ x ∈ s, 2 ≤ f x
  · exact Or.inr hbig
  · left
    push Not at hbig
    have hne1 : ∃ x₁ ∈ s, 1 ≤ f x₁ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ x ∈ s, f x = 0 :=
        Finset.sum_eq_zero (fun x hx => by have := hall x hx; omega)
      omega
    obtain ⟨x₁, hx₁, hfx₁⟩ := hne1
    have hfx₁_eq : f x₁ = 1 := by have := hbig x₁ hx₁; omega
    have hsplit : ∑ y ∈ s, f y = f x₁ + ∑ y ∈ s.erase x₁, f y :=
      (Finset.add_sum_erase s f hx₁).symm
    have hrest : 1 ≤ ∑ y ∈ s.erase x₁, f y := by omega
    have hne2 : ∃ x₂ ∈ s.erase x₁, 1 ≤ f x₂ := by
      by_contra hall
      push Not at hall
      have h0 : ∑ y ∈ s.erase x₁, f y = 0 :=
        Finset.sum_eq_zero (fun y hy => by have := hall y hy; omega)
      omega
    obtain ⟨x₂, hx₂_mem, hfx₂⟩ := hne2
    obtain ⟨hne12, hx₂⟩ := Finset.mem_erase.mp hx₂_mem
    exact ⟨x₁, hx₁, x₂, hx₂, hne12.symm, hfx₁, hfx₂⟩

/-- **General `q`-adic uniqueness template**:
    if `v_q(2N + 1) = 1` for a prime `q`, then there is a unique prime factor `p₀ ∣ N`
    contributing `v_q(σ(p₀^{v_{p₀}(N)})) = 1`, while every other `p ∈ N.primeFactors`
    has `v_q(σ(p^{v_p(N)})) = 0`. -/
@[ualbf_core_theorem]
theorem qpn_unique_prime_of_factorization_eq_one {N q : ℕ}
    (h_qpn : IsQuasiperfect N) (hval : (2 * N + 1).factorization q = 1) :
    ∃ p₀ ∈ N.primeFactors,
      (sigma (p₀ ^ N.factorization p₀)).factorization q = 1 ∧
      (∀ p ∈ N.primeFactors, p ≠ p₀ → (sigma (p ^ N.factorization p)).factorization q = 0) ∧
      (∀ p ∈ N.primeFactors, 1 ≤ (sigma (p ^ N.factorization p)).factorization q → p = p₀) := by
  have hsum : ∑ p ∈ N.primeFactors, (sigma (p ^ N.factorization p)).factorization q = 1 := by
    rw [← qpn_factorization_two_mul_add_one h_qpn, hval]
  obtain ⟨p₀, hp₀, h1, hother⟩ := finset_sum_eq_one_elim hsum
  refine ⟨p₀, hp₀, h1, hother, ?_⟩
  intro p hp hge1
  by_contra hne
  have := hother p hp hne
  omega

/-- **General odd-prime `v_q(2N + 1) = 1` exponent-structure template**:
    combines global valuation conservation with Layer 1 odd-prime LTE to determine
    the exact local exponent constraints on the unique active prime `p₀` and all
    inactive primes `p ≠ p₀`. -/
@[ualbf_core_theorem]
theorem qpn_unique_prime_exponent_structure_of_factorization_eq_one {N q : ℕ}
    (h_qpn : IsQuasiperfect N) (hq : q.Prime) (hq_odd : q ≠ 2)
    (hval : (2 * N + 1).factorization q = 1) :
    ∃ p₀ ∈ N.primeFactors,
      ((q ∣ p₀ - 1 ∧ (N.factorization p₀ + 1).factorization q = 1) ∨
        (¬ (q ∣ p₀ - 1) ∧
          orderOf (p₀ : ZMod q) ∣ N.factorization p₀ + 1 ∧
          (p₀ ^ orderOf (p₀ : ZMod q) - 1).factorization q = 1 ∧
          (N.factorization p₀ + 1).factorization q = 0)) ∧
      (∀ p ∈ N.primeFactors, p ≠ p₀ →
        (q ∣ p - 1 → ¬ (q ∣ N.factorization p + 1)) ∧
        (¬ (q ∣ p - 1) → ¬ (orderOf (p : ZMod q) ∣ N.factorization p + 1))) := by
  have hq_dvd_sig : q ∣ sigma N := by
    rw [h_qpn.2]
    have hge1 : 1 ≤ (2 * N + 1).factorization q := by omega
    simpa using (hq.pow_dvd_iff_le_factorization (by omega)).mpr hge1
  have hq_not_dvd_N : ¬ (q ∣ N) := qpn_dvd_sigma_not_dvd h_qpn hq hq_dvd_sig
  obtain ⟨p₀, hp₀, h1, hother, _⟩ := qpn_unique_prime_of_factorization_eq_one h_qpn hval
  have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
  have hq_ne_p₀ : q ≠ p₀ := by
    rintro rfl
    exact hq_not_dvd_N (Nat.dvd_of_mem_primeFactors hp₀)
  refine ⟨p₀, hp₀, ?_, ?_⟩
  · by_cases hdvd : q ∣ p₀ - 1
    · left
      refine ⟨hdvd, ?_⟩
      rw [← factorization_sigma_prime_pow_of_dvd_sub_one hp₀_prime hq hq_odd hdvd]
      exact h1
    · right
      have hq_dvd_s0 : q ∣ sigma (p₀ ^ N.factorization p₀) := by
        have hge1 : 1 ≤ (sigma (p₀ ^ N.factorization p₀)).factorization q := by omega
        simpa using (hq.pow_dvd_iff_le_factorization (sigma_prime_pow_ne_zero hp₀_prime)).mpr hge1
      have hord : orderOf (p₀ : ZMod q) ∣ N.factorization p₀ + 1 :=
        (prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp₀_prime hq hq_ne_p₀ hdvd).mp hq_dvd_s0
      have hform :=
        factorization_sigma_prime_pow_of_orderOf_dvd hp₀_prime hq hq_odd hq_ne_p₀ hdvd hord
      have hpd_ge1 : 1 ≤ (p₀ ^ orderOf (p₀ : ZMod q) - 1).factorization q := by
        haveI : Fact q.Prime := ⟨hq⟩
        have hp₀_ne0 : (p₀ : ZMod q) ≠ 0 := by
          intro h0
          exact hq_ne_p₀ ((Nat.prime_dvd_prime_iff_eq hq hp₀_prime).mp
            ((ZMod.natCast_eq_zero_iff p₀ q).mp h0))
        have hd_pos : 0 < orderOf (p₀ : ZMod q) := by
          have hd_dvd : orderOf (p₀ : ZMod q) ∣ q - 1 := by
            rw [orderOf_dvd_iff_pow_eq_one]
            exact ZMod.pow_card_sub_one_eq_one hp₀_ne0
          rcases Nat.eq_zero_or_pos (orderOf (p₀ : ZMod q)) with h0 | hpos
          · rw [h0, zero_dvd_iff] at hd_dvd
            have := hq.two_le
            omega
          · exact hpos
        have hpd_gt1 : 1 < p₀ ^ orderOf (p₀ : ZMod q) := one_lt_pow₀ hp₀_prime.one_lt hd_pos.ne'
        have hq_dvd_pd : q ∣ p₀ ^ orderOf (p₀ : ZMod q) - 1 := by
          rw [← ZMod.natCast_eq_zero_iff]
          have hpow1 : (p₀ : ZMod q) ^ orderOf (p₀ : ZMod q) = 1 :=
            pow_orderOf_eq_one (p₀ : ZMod q)
          have hcast : ((p₀ ^ orderOf (p₀ : ZMod q) - 1 : ℕ) : ZMod q) =
              ((p₀ ^ orderOf (p₀ : ZMod q) : ℕ) : ZMod q) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ p₀ ^ orderOf (p₀ : ZMod q)), Nat.cast_one]
          rw [hcast, Nat.cast_pow, hpow1, sub_self]
        exact (hq.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hq_dvd_pd)
      refine ⟨hdvd, hord, by omega, by omega⟩
  · intro p hp hne
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hq_ne_p : q ≠ p := by
      rintro rfl
      exact hq_not_dvd_N (Nat.dvd_of_mem_primeFactors hp)
    have hzero : (sigma (p ^ N.factorization p)).factorization q = 0 := hother p hp hne
    have hq_ndvd_sp : ¬ (q ∣ sigma (p ^ N.factorization p)) := by
      intro hdiv
      have hge1 : 1 ≤ (sigma (p ^ N.factorization p)).factorization q :=
        (hq.pow_dvd_iff_le_factorization (sigma_prime_pow_ne_zero hp_prime)).mp (by simpa using hdiv)
      omega
    constructor
    · intro hdvd hq_k
      exact hq_ndvd_sp ((prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one hp_prime hq hdvd).mpr hq_k)
    · intro hndvd hord
      exact hq_ndvd_sp
        ((prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp_prime hq hq_ne_p hndvd).mpr hord)

/-- **General `q`-adic multiplicity template**:
    if `v_q(2N + 1) ≥ 2` for a prime `q`, then either two distinct prime factors
    `p₁, p₂ ∣ N` satisfy `q ∣ σ(p_i^{v_{p_i}(N)})`, or a single prime factor `p ∣ N`
    satisfies `v_q(σ(p^{v_p(N)})) ≥ 2`. -/
@[ualbf_core_theorem]
theorem qpn_factorization_ge_two_dichotomy {N q : ℕ}
    (h_qpn : IsQuasiperfect N) (hq : q.Prime) (hval : 2 ≤ (2 * N + 1).factorization q) :
    (∃ p₁ ∈ N.primeFactors, ∃ p₂ ∈ N.primeFactors,
      p₁ ≠ p₂ ∧
      q ∣ sigma (p₁ ^ N.factorization p₁) ∧
      q ∣ sigma (p₂ ^ N.factorization p₂)) ∨
    (∃ p ∈ N.primeFactors, 2 ≤ (sigma (p ^ N.factorization p)).factorization q) := by
  have hsum : 2 ≤ ∑ p ∈ N.primeFactors, (sigma (p ^ N.factorization p)).factorization q := by
    rw [← qpn_factorization_two_mul_add_one h_qpn]
    exact hval
  rcases finset_sum_ge_two_elim hsum with ⟨p₁, hp₁, p₂, hp₂, hne, h1, h2⟩ | ⟨p, hp, hge2⟩
  · left
    have hd1 : q ∣ sigma (p₁ ^ N.factorization p₁) := by
      simpa using (hq.pow_dvd_iff_le_factorization
        (sigma_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hp₁))).mpr h1
    have hd2 : q ∣ sigma (p₂ ^ N.factorization p₂) := by
      simpa using (hq.pow_dvd_iff_le_factorization
        (sigma_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hp₂))).mpr h2
    exact ⟨p₁, hp₁, p₂, hp₂, hne, hd1, hd2⟩
  · exact Or.inr ⟨p, hp, hge2⟩

/-- Modular criterion for exact valuation `v_q(2N + 1) = 1`:
    for any odd prime `q`, if `N % q = q / 2` and `N % q^2 ≠ q^2 / 2`, then
    `(2 * N + 1).factorization q = 1`. -/
@[ualbf_core_theorem]
theorem qpn_factorization_two_mul_add_one_eq_one_of_mod {N q : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2)
    (hmod1 : N % q = q / 2) (hmod2 : N % (q ^ 2) ≠ q ^ 2 / 2) :
    (2 * N + 1).factorization q = 1 := by
  have hq_odd' : Odd q := hq.odd_of_ne_two hq_odd
  obtain ⟨k, hk⟩ := hq_odd'
  have hdiv1 : q ∣ 2 * N + 1 := by
    have hq2 : q / 2 = k := by omega
    set t := N / q with ht
    have hN : N = q * t + k := by
      have hdm := (Nat.div_add_mod N q).symm
      rw [← ht, hmod1, hq2] at hdm
      exact hdm
    refine ⟨2 * t + 1, ?_⟩
    rw [hN, hk]
    ring
  have hndiv2 : ¬ (q ^ 2 ∣ 2 * N + 1) := by
    intro hsq
    have hqsq_odd : q ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by rw [hk]; ring
    have hqsq_half : q ^ 2 / 2 = 2 * k ^ 2 + 2 * k := by omega
    have hrem : (2 * N + 1) % (q ^ 2) = 0 := Nat.mod_eq_zero_of_dvd hsq
    have hN_lt : N % (q ^ 2) < q ^ 2 := Nat.mod_lt N (pow_pos hq.pos 2)
    have h2N : (2 * (N % (q ^ 2)) + 1) % (q ^ 2) = 0 := by
      have h1 : 2 * N + 1 = 2 * (q ^ 2 * (N / q ^ 2) + N % q ^ 2) + 1 := by
        rw [Nat.div_add_mod]
      have h2 : 2 * N + 1 = q ^ 2 * (2 * (N / q ^ 2)) + (2 * (N % q ^ 2) + 1) := by
        linarith
      rw [h2, Nat.mul_add_mod] at hrem
      exact hrem
    have hbound : 2 * (N % (q ^ 2)) + 1 < 2 * (q ^ 2) := by omega
    have hcases : 2 * (N % (q ^ 2)) + 1 = q ^ 2 := by
      obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h2N
      have ht_pos : t ≠ 0 := by
        intro ht0; rw [ht0] at ht; omega
      have ht_lt2 : t < 2 := by nlinarith
      have ht1 : t = 1 := by omega
      rw [ht1, mul_one] at ht
      exact ht
    omega
  have hge1 : 1 ≤ (2 * N + 1).factorization q :=
    (hq.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using hdiv1)
  have hlt2 : ¬ (2 ≤ (2 * N + 1).factorization q) := by
    intro hge2
    exact hndiv2 ((hq.pow_dvd_iff_le_factorization (by omega)).mpr hge2)
  omega

/-! ### Part 3: Forced `p ≡ 1 (mod 3)` Existence and Complete `3 ∤ N` Mod-9 Dichotomy -/

private lemma qpn_prime_val_three_eq_zero_of_not_mod_one {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : ¬ (3 ∣ N))
    (hp : p ∈ N.primeFactors) (hnot1 : p % 3 ≠ 1) :
    (sigma (p ^ N.factorization p)).factorization 3 = 0 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ne3 : p ≠ 3 := by
    rintro rfl
    exact h3 (Nat.dvd_of_mem_primeFactors hp)
  have hp_not_dvd3 : p % 3 ≠ 0 := by
    intro h0
    have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    exact hp_ne3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_prime).mp h3p).symm
  have hp_mod2 : p % 3 = 2 := by omega
  exact factorization_sigma_prime_pow_three_eq_zero_of_mod_three_eq_two
    hp_prime hp_mod2 (qpn_factorization_even h_qpn p)

/-- When `3 ∤ N` for a quasiperfect number `N`, `N % 9 ∈ {1, 7, 4}`. -/
@[ualbf_core_theorem]
theorem qpn_mod_nine_of_not_three_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : ¬ (3 ∣ N)) :
    N % 9 = 1 ∨ N % 9 = 7 ∨ N % 9 = 4 := by
  obtain ⟨_, m, hm⟩ := qpn_is_odd_square h_qpn
  have hm3 : ¬ (3 ∣ m) := by
    intro h3m
    apply h3
    rw [hm, pow_two]
    exact dvd_mul_of_dvd_left h3m m
  have hmod : m % 9 = 1 ∨ m % 9 = 2 ∨ m % 9 = 4 ∨ m % 9 = 5 ∨ m % 9 = 7 ∨ m % 9 = 8 := by
    omega
  rw [hm, pow_two, Nat.mul_mod]
  rcases hmod with h | h | h | h | h | h <;> rw [h] <;> decide

/-- Whenever `3 ∤ N` for a QPN `N`, at least one prime `p ∣ N` satisfies
    `p ≡ 1 (mod 3)` and `v_p(N) ≡ 2 (mod 6)`. -/
@[ualbf_core_theorem]
theorem qpn_exists_prime_mod_three_eq_one_of_not_dvd {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : ¬ (3 ∣ N)) :
    ∃ p ∈ N.primeFactors, p % 3 = 1 ∧ N.factorization p % 6 = 2 := by
  have hmod9 := qpn_mod_nine_of_not_three_dvd h_qpn h3
  have h3_dvd : 3 ∣ 2 * N + 1 := by
    rcases hmod9 with h | h | h <;> omega
  have hval_ge1 : 1 ≤ (2 * N + 1).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h3_dvd)
  have hsum : 1 ≤ ∑ p ∈ N.primeFactors, (sigma (p ^ N.factorization p)).factorization 3 := by
    rw [← qpn_factorization_two_mul_add_one h_qpn]
    exact hval_ge1
  have hex : ∃ p ∈ N.primeFactors, 1 ≤ (sigma (p ^ N.factorization p)).factorization 3 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ p ∈ N.primeFactors, (sigma (p ^ N.factorization p)).factorization 3 = 0 :=
      Finset.sum_eq_zero (fun p hp => by have := hall p hp; omega)
    omega
  obtain ⟨p, hp, hpos⟩ := hex
  have hp_mod1 : p % 3 = 1 := by
    by_contra hnot1
    have := qpn_prime_val_three_eq_zero_of_not_mod_one h_qpn h3 hp hnot1
    omega
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd3 : 3 ∣ p - 1 := by have := hp_prime.two_le; omega
  have hval_eq : (sigma (p ^ N.factorization p)).factorization 3 =
      (N.factorization p + 1).factorization 3 :=
    factorization_sigma_prime_pow_of_dvd_sub_one hp_prime Nat.prime_three (by decide) hdvd3
  rw [hval_eq] at hpos
  have h3_dvd_e1 : 3 ∣ N.factorization p + 1 := by
    simpa using (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr hpos
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  refine ⟨p, hp, hp_mod1, ?_⟩
  omega

/-- When `N % 9 ∈ {1, 7}`, exact 3-adic valuation `v_3(2N + 1) = 1`. -/
@[ualbf_core_theorem]
theorem qpn_factorization_three_eq_one_of_mod_nine {N : ℕ}
    (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    (2 * N + 1).factorization 3 = 1 := by
  apply qpn_factorization_two_mul_add_one_eq_one_of_mod Nat.prime_three (by decide)
  · rcases hmod with h | h <;> omega
  · rcases hmod with h | h <;> omega

/-- **Mod-9 uniqueness and `v_p(N) ≥ 4` floor (`N % 9 ∈ {1, 7}`)**:
    forces a unique `p₀ ∈ N.primeFactors` with `p₀ ≡ 1 (mod 3)` and
    `v_{p₀}(N) % 18 ∈ {2, 14}`, while every other `p ∈ N.primeFactors` with
    `p ≡ 1 (mod 3)` satisfies `v_p(N) ≥ 4`. -/
@[ualbf_core_theorem]
theorem qpn_mod_nine_one_or_seven_unique_prime {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    ∃ p₀ ∈ N.primeFactors,
      p₀ % 3 = 1 ∧
      (N.factorization p₀ % 18 = 2 ∨ N.factorization p₀ % 18 = 14) ∧
      (∀ p ∈ N.primeFactors, p ≠ p₀ → p % 3 = 1 → 4 ≤ N.factorization p) ∧
      (∀ p ∈ N.primeFactors, p % 3 = 1 → N.factorization p % 6 = 2 → p = p₀) := by
  have h3 : ¬ (3 ∣ N) := by rcases hmod with h | h <;> omega
  have hval1 : (2 * N + 1).factorization 3 = 1 :=
    qpn_factorization_three_eq_one_of_mod_nine hmod
  obtain ⟨p₀, hp₀, h1, hother, huniq⟩ := qpn_unique_prime_of_factorization_eq_one h_qpn hval1
  have hp₀_mod1 : p₀ % 3 = 1 := by
    by_contra hnot1
    have := qpn_prime_val_three_eq_zero_of_not_mod_one h_qpn h3 hp₀ hnot1
    omega
  have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
  have hdvd3 : 3 ∣ p₀ - 1 := by have := hp₀_prime.two_le; omega
  have hval_e0 : (N.factorization p₀ + 1).factorization 3 = 1 := by
    rw [← factorization_sigma_prime_pow_of_dvd_sub_one hp₀_prime Nat.prime_three (by decide) hdvd3]
    exact h1
  have h3_dvd_e0 : 3 ∣ N.factorization p₀ + 1 := by
    simpa using (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr (by omega : 1 ≤ _)
  have h9_ndvd_e0 : ¬ (9 ∣ N.factorization p₀ + 1) := by
    intro h9
    have hge2 : 2 ≤ (N.factorization p₀ + 1).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h9)
    omega
  obtain ⟨k₀, hk₀⟩ := qpn_factorization_even h_qpn p₀
  have hmod18 : N.factorization p₀ % 18 = 2 ∨ N.factorization p₀ % 18 = 14 := by omega
  refine ⟨p₀, hp₀, hp₀_mod1, hmod18, ?_, ?_⟩
  · intro p hp hne hp_mod1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd3 : 3 ∣ p - 1 := by have := hp_prime.two_le; omega
    have hzero : (N.factorization p + 1).factorization 3 = 0 := by
      rw [← factorization_sigma_prime_pow_of_dvd_sub_one hp_prime Nat.prime_three (by decide) hpdvd3]
      exact hother p hp hne
    have h3_ndvd : ¬ (3 ∣ N.factorization p + 1) := by
      intro h3e
      have hge1 : 1 ≤ (N.factorization p + 1).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h3e)
      omega
    have hge2 := qpn_factorization_ge_two h_qpn hp
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
    omega
  · intro p hp hp_mod1 hmod6
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd3 : 3 ∣ p - 1 := by have := hp_prime.two_le; omega
    have h3e : 3 ∣ N.factorization p + 1 := by omega
    have hge1 : 1 ≤ (sigma (p ^ N.factorization p)).factorization 3 := by
      rw [factorization_sigma_prime_pow_of_dvd_sub_one hp_prime Nat.prime_three (by decide) hpdvd3]
      exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h3e)
    exact huniq p hp hge1

/-- When `N % 9 = 4`, exact 3-adic valuation satisfies `v_3(2N + 1) ≥ 2`. -/
@[ualbf_core_theorem]
theorem qpn_factorization_three_ge_two_of_mod_nine_four {N : ℕ} (hmod : N % 9 = 4) :
    2 ≤ (2 * N + 1).factorization 3 := by
  have h9 : 3 ^ 2 ∣ 2 * N + 1 := by omega
  exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h9

/-- **Mod-9 `N % 9 = 4` dichotomy**:
    when `N % 9 = 4`, either there exist two distinct primes `p₁, p₂ ≡ 1 (mod 3)`
    with `v_{p_i}(N) % 6 = 2`, or there exists a prime `p ≡ 1 (mod 3)` with
    `v_p(N) % 18 = 8` (and in particular `v_p(N) ≥ 8`). -/
@[ualbf_core_theorem]
theorem qpn_mod_nine_four_dichotomy {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 4) :
    (∃ p₁ ∈ N.primeFactors, ∃ p₂ ∈ N.primeFactors,
      p₁ ≠ p₂ ∧ p₁ % 3 = 1 ∧ p₂ % 3 = 1 ∧
      N.factorization p₁ % 6 = 2 ∧ N.factorization p₂ % 6 = 2) ∨
    (∃ p ∈ N.primeFactors,
      p % 3 = 1 ∧ N.factorization p % 18 = 8 ∧ 8 ≤ N.factorization p) := by
  have h3 : ¬ (3 ∣ N) := by omega
  have hval2 : 2 ≤ (2 * N + 1).factorization 3 :=
    qpn_factorization_three_ge_two_of_mod_nine_four hmod
  rcases qpn_factorization_ge_two_dichotomy h_qpn Nat.prime_three hval2 with
      ⟨p₁, hp₁, p₂, hp₂, hne, hd1, hd2⟩ | ⟨p, hp, hge2⟩
  · left
    have h1_ge1 : 1 ≤ (sigma (p₁ ^ N.factorization p₁)).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization
        (sigma_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hp₁))).mp (by simpa using hd1)
    have h2_ge1 : 1 ≤ (sigma (p₂ ^ N.factorization p₂)).factorization 3 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization
        (sigma_prime_pow_ne_zero (Nat.prime_of_mem_primeFactors hp₂))).mp (by simpa using hd2)
    have hp₁_mod1 : p₁ % 3 = 1 := by
      by_contra hnot1
      have := qpn_prime_val_three_eq_zero_of_not_mod_one h_qpn h3 hp₁ hnot1
      omega
    have hp₂_mod1 : p₂ % 3 = 1 := by
      by_contra hnot1
      have := qpn_prime_val_three_eq_zero_of_not_mod_one h_qpn h3 hp₂ hnot1
      omega
    have hp₁_prime := Nat.prime_of_mem_primeFactors hp₁
    have hp₂_prime := Nat.prime_of_mem_primeFactors hp₂
    have h1_e : 3 ∣ N.factorization p₁ + 1 := by
      rw [factorization_sigma_prime_pow_of_dvd_sub_one hp₁_prime Nat.prime_three (by decide)
        (by have := hp₁_prime.two_le; omega)] at h1_ge1
      simpa using (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr h1_ge1
    have h2_e : 3 ∣ N.factorization p₂ + 1 := by
      rw [factorization_sigma_prime_pow_of_dvd_sub_one hp₂_prime Nat.prime_three (by decide)
        (by have := hp₂_prime.two_le; omega)] at h2_ge1
      simpa using (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr h2_ge1
    obtain ⟨k₁, hk₁⟩ := qpn_factorization_even h_qpn p₁
    obtain ⟨k₂, hk₂⟩ := qpn_factorization_even h_qpn p₂
    exact ⟨p₁, hp₁, p₂, hp₂, hne, hp₁_mod1, hp₂_mod1, by omega, by omega⟩
  · right
    have hp_mod1 : p % 3 = 1 := by
      by_contra hnot1
      have := qpn_prime_val_three_eq_zero_of_not_mod_one h_qpn h3 hp hnot1
      omega
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    rw [factorization_sigma_prime_pow_of_dvd_sub_one hp_prime Nat.prime_three (by decide)
      (by have := hp_prime.two_le; omega)] at hge2
    have h9 : 3 ^ 2 ∣ N.factorization p + 1 :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mpr hge2
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
    refine ⟨p, hp, hp_mod1, by omega, by omega⟩

/-- **Complete unconditional `3 ∤ N` mod-9 dichotomy**:
    for every quasiperfect number `N` with `3 ∤ N`, either:
    - `N % 9 ∈ {1, 7}`, giving `v_3(2N + 1) = 1`, a unique `p₀ ≡ 1 (mod 3)` with
      `v_{p₀}(N) % 18 ∈ {2, 14}`, and `v_p(N) ≥ 4` for all other `p ≡ 1 (mod 3)`; or
    - `N % 9 = 4`, giving `v_3(2N + 1) ≥ 2` and either two distinct primes
      `p ≡ 1 (mod 3)` with `v_p(N) % 6 = 2` or one prime `p ≡ 1 (mod 3)` with
      `v_p(N) % 18 = 8` (`v_p(N) ≥ 8`). -/
@[ualbf_core_theorem]
theorem qpn_not_three_dvd_mod_nine_dichotomy {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : ¬ (3 ∣ N)) :
    ((N % 9 = 1 ∨ N % 9 = 7) ∧
      (2 * N + 1).factorization 3 = 1 ∧
      ∃ p₀ ∈ N.primeFactors,
        p₀ % 3 = 1 ∧
        (N.factorization p₀ % 18 = 2 ∨ N.factorization p₀ % 18 = 14) ∧
        (∀ p ∈ N.primeFactors, p ≠ p₀ → p % 3 = 1 → 4 ≤ N.factorization p) ∧
        (∀ p ∈ N.primeFactors, p % 3 = 1 → N.factorization p % 6 = 2 → p = p₀)) ∨
    (N % 9 = 4 ∧
      2 ≤ (2 * N + 1).factorization 3 ∧
      ((∃ p₁ ∈ N.primeFactors, ∃ p₂ ∈ N.primeFactors,
        p₁ ≠ p₂ ∧ p₁ % 3 = 1 ∧ p₂ % 3 = 1 ∧
        N.factorization p₁ % 6 = 2 ∧ N.factorization p₂ % 6 = 2) ∨
      (∃ p ∈ N.primeFactors,
        p % 3 = 1 ∧ N.factorization p % 18 = 8 ∧ 8 ≤ N.factorization p))) := by
  rcases qpn_mod_nine_of_not_three_dvd h_qpn h3 with h1 | h7 | h4
  · left
    have h17 : N % 9 = 1 ∨ N % 9 = 7 := Or.inl h1
    exact ⟨h17, qpn_factorization_three_eq_one_of_mod_nine h17,
      qpn_mod_nine_one_or_seven_unique_prime h_qpn h17⟩
  · left
    have h17 : N % 9 = 1 ∨ N % 9 = 7 := Or.inr h7
    exact ⟨h17, qpn_factorization_three_eq_one_of_mod_nine h17,
      qpn_mod_nine_one_or_seven_unique_prime h_qpn h17⟩
  · right
    exact ⟨h4, qpn_factorization_three_ge_two_of_mod_nine_four h4,
      qpn_mod_nine_four_dichotomy h_qpn h4⟩

/-! ### Part 4: Higher-Prime `q ∈ {11, 17, 19}` Uniqueness Instantiations -/

/-- Mod-121 uniqueness template (`q = 11`):
    when `N % 11 = 5` and `N % 121 ≠ 60`, `v_11(2N + 1) = 1`, forcing a unique
    prime factor `p₀ ∣ N` with `v_11(σ(p₀^{v_{p₀}(N)})) = 1` and exact LTE
    exponent constraints on `p₀` and all `p ≠ p₀`. -/
@[ualbf_core_theorem]
theorem qpn_mod_11_unique_prime {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod11 : N % 11 = 5) (hmod121 : N % 121 ≠ 60) :
    (2 * N + 1).factorization 11 = 1 ∧
    ∃ p₀ ∈ N.primeFactors,
      ((11 ∣ p₀ - 1 ∧ (N.factorization p₀ + 1).factorization 11 = 1) ∨
        (¬ (11 ∣ p₀ - 1) ∧
          orderOf (p₀ : ZMod 11) ∣ N.factorization p₀ + 1 ∧
          (p₀ ^ orderOf (p₀ : ZMod 11) - 1).factorization 11 = 1 ∧
          (N.factorization p₀ + 1).factorization 11 = 0)) ∧
      (∀ p ∈ N.primeFactors, p ≠ p₀ →
        (11 ∣ p - 1 → ¬ (11 ∣ N.factorization p + 1)) ∧
        (¬ (11 ∣ p - 1) → ¬ (orderOf (p : ZMod 11) ∣ N.factorization p + 1))) := by
  have hval : (2 * N + 1).factorization 11 = 1 :=
    qpn_factorization_two_mul_add_one_eq_one_of_mod (by decide) (by decide)
      (by omega) (by omega)
  exact ⟨hval, qpn_unique_prime_exponent_structure_of_factorization_eq_one
    h_qpn (by decide) (by decide) hval⟩

/-- Mod-289 uniqueness template (`q = 17`):
    when `N % 17 = 8` and `N % 289 ≠ 144`, `v_17(2N + 1) = 1`, forcing a unique
    prime factor `p₀ ∣ N` with `v_17(σ(p₀^{v_{p₀}(N)})) = 1` and exact LTE
    exponent constraints on `p₀` and all `p ≠ p₀`. -/
@[ualbf_core_theorem]
theorem qpn_mod_17_unique_prime {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod17 : N % 17 = 8) (hmod289 : N % 289 ≠ 144) :
    (2 * N + 1).factorization 17 = 1 ∧
    ∃ p₀ ∈ N.primeFactors,
      ((17 ∣ p₀ - 1 ∧ (N.factorization p₀ + 1).factorization 17 = 1) ∨
        (¬ (17 ∣ p₀ - 1) ∧
          orderOf (p₀ : ZMod 17) ∣ N.factorization p₀ + 1 ∧
          (p₀ ^ orderOf (p₀ : ZMod 17) - 1).factorization 17 = 1 ∧
          (N.factorization p₀ + 1).factorization 17 = 0)) ∧
      (∀ p ∈ N.primeFactors, p ≠ p₀ →
        (17 ∣ p - 1 → ¬ (17 ∣ N.factorization p + 1)) ∧
        (¬ (17 ∣ p - 1) → ¬ (orderOf (p : ZMod 17) ∣ N.factorization p + 1))) := by
  have hval : (2 * N + 1).factorization 17 = 1 :=
    qpn_factorization_two_mul_add_one_eq_one_of_mod (by decide) (by decide)
      (by omega) (by omega)
  exact ⟨hval, qpn_unique_prime_exponent_structure_of_factorization_eq_one
    h_qpn (by decide) (by decide) hval⟩

/-- Mod-361 uniqueness template (`q = 19`):
    when `N % 19 = 9` and `N % 361 ≠ 180`, `v_19(2N + 1) = 1`, forcing a unique
    prime factor `p₀ ∣ N` with `v_19(σ(p₀^{v_{p₀}(N)})) = 1` and exact LTE
    exponent constraints on `p₀` and all `p ≠ p₀`. -/
@[ualbf_core_theorem]
theorem qpn_mod_19_unique_prime {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod19 : N % 19 = 9) (hmod361 : N % 361 ≠ 180) :
    (2 * N + 1).factorization 19 = 1 ∧
    ∃ p₀ ∈ N.primeFactors,
      ((19 ∣ p₀ - 1 ∧ (N.factorization p₀ + 1).factorization 19 = 1) ∨
        (¬ (19 ∣ p₀ - 1) ∧
          orderOf (p₀ : ZMod 19) ∣ N.factorization p₀ + 1 ∧
          (p₀ ^ orderOf (p₀ : ZMod 19) - 1).factorization 19 = 1 ∧
          (N.factorization p₀ + 1).factorization 19 = 0)) ∧
      (∀ p ∈ N.primeFactors, p ≠ p₀ →
        (19 ∣ p - 1 → ¬ (19 ∣ N.factorization p + 1)) ∧
        (¬ (19 ∣ p - 1) → ¬ (orderOf (p : ZMod 19) ∣ N.factorization p + 1))) := by
  have hval : (2 * N + 1).factorization 19 = 1 :=
    qpn_factorization_two_mul_add_one_eq_one_of_mod (by decide) (by decide)
      (by omega) (by omega)
  exact ⟨hval, qpn_unique_prime_exponent_structure_of_factorization_eq_one
    h_qpn (by decide) (by decide) hval⟩

end UALBF.QPN.ValuationConservation
