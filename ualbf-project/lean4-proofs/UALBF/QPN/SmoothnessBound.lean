import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
import UALBF.QPN.BasicProperties
import UALBF.QPN.LargestPrimeFactor
import UALBF.QPN.Obstruction
import UALBF.QPN.TouchardQPN
import UALBF.QPN.Valuation
import UALBF.Pure.Zsigmondy

/-!
# Unconditional Lower Bound on `P^+(σ(N)) = P^+(2N + 1)` via Smoothness Exclusion

Proves unconditionally (zero `sorry`, zero `axiom`, zero `native_decide`) that
for every quasiperfect number `N`:
1. Every prime factor `q ∈ (sigma N).primeFactors` satisfies `q ≡ 1 or 3 (mod 8)`.
2. `σ(N) = 2N + 1` cannot be 18-smooth (`¬ ∀ q ∈ (sigma N).primeFactors, q < 19`).
3. Consequently, `∃ q ∈ (sigma N).primeFactors, 19 ≤ q` and
   `∃ q ∈ (2 * N + 1).primeFactors, 19 ≤ q`.
4. Combining with `UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_sigma_ge_43`,
   `σ(N) = 2N + 1` cannot be 42-smooth (`qpn_sigma_not_42_smooth`), and
   `∃ q ∈ (sigma N).primeFactors, 43 ≤ q` (`qpn_sigma_largest_prime_factor_ge_43`,
   `qpn_two_mul_add_one_prime_factor_ge_43`).

## Proof Overview

Suppose `IsQuasiperfect N` and every prime factor `q` of `σ(N)` satisfies `q < 19`.
- By Cattaneo's mod-8 obstruction (`legendre_cattaneo_obstruction`), every prime factor
  `q` of `σ(N)` belongs to `{3, 11, 17}`.
- For every `p ∈ N.primeFactors`, `p` is an odd prime (`p ≥ 3`) and `e = N.factorization p`
  is even and `≥ 2`, so `e + 1` is odd and `≥ 3`.
- For every prime `r ∣ e + 1`, `r` is an odd prime (`r = 2t + 1 ≥ 3`). Applying Zsigmondy's
  theorem (`zsigmondy_theorem`) to `p ^ r - 1` yields a prime `q ∣ σ(p ^ (r - 1)) ∣ σ(N)`
  with `q ≡ 1 (mod r)`. Since `q ∈ {3, 11, 17}` and `r ∣ q - 1` with `r` an odd prime,
  only `q = 11` (`q - 1 = 10`) is possible, forcing `r = 5`.
- Because every prime factor of `e + 1` is `5`, neither `3` nor `17` can divide `σ(p ^ e)`
  (for `q ∈ {3, 17}`, `q ≠ 5` and `5 ∤ q - 1`).
- By multiplicativity of `σ` over `N.primeFactors`, neither `3` nor `17` divides `σ(N)`,
  so `(sigma N).primeFactors ⊆ {11}` and `σ(N) = 11 ^ k` for some `k : ℕ`.
- However, `11 ^ k % 24 ∈ {1, 11}` for all `k`, contradicting Touchard's congruence
  `σ(N) % 24 ∈ {3, 19}` (`qpn_sigma_mod_24`).
-/

namespace UALBF.QPN.SmoothnessBound

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.LargestPrimeFactor
open UALBF.QPN.Obstruction
open UALBF.QPN.TouchardQPN
open UALBF.QPN.Valuation
open UALBF.Pure.Zsigmondy

/-- Every prime factor of `σ(N)` for a quasiperfect number `N` satisfies
    `q ≡ 1 or 3 (mod 8)`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_prime_factor_mod_8 {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q ∈ (sigma N).primeFactors) :
    q % 8 = 1 ∨ q % 8 = 3 := by
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq_dvd : q ∣ sigma N := Nat.dvd_of_mem_primeFactors hq
  have hq_ne_two : q ≠ 2 := by
    rintro rfl
    have h_odd : Odd (sigma N) := qpn_sigma_odd h_qpn
    obtain ⟨k, hk⟩ := h_odd
    obtain ⟨c, hc⟩ := hq_dvd
    omega
  exact legendre_cattaneo_obstruction h_qpn hq_prime hq_ne_two hq_dvd

/-- Any prime `q < 19` satisfying `q ≡ 1 or 3 (mod 8)` is in `{3, 11, 17}`. -/
private lemma prime_lt_19_mod_8_cases {q : ℕ} (hq : q.Prime) (hlt : q < 19)
    (hmod : q % 8 = 1 ∨ q % 8 = 3) :
    q = 3 ∨ q = 11 ∨ q = 17 := by
  interval_cases q <;> simp_all (config := { decide := true })

/-- Geometric-series identity `σ(p^e) * (p - 1) = p^(e + 1) - 1` for prime `p`. -/
private lemma sigma_pp_mul_sub_one' {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
  rw [sigma_pp_eq_geom hp]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpow : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp1
  zify [hp1, hpow]
  have h := geom_sum_mul (p : ℤ) (e + 1)
  linarith

/-- If `a ∣ b` with `1 ≤ a` and `1 ≤ b`, then `σ(p^(a - 1)) ∣ σ(p^(b - 1))`. -/
lemma sigma_pp_dvd_sigma_pp_of_dvd {p a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hdvd : a ∣ b) :
    sigma (p ^ (a - 1)) ∣ sigma (p ^ (b - 1)) := by
  have hp_sub : 0 < p - 1 := by have := hp.two_le; omega
  have h1 : sigma (p ^ (a - 1)) * (p - 1) = p ^ a - 1 := by
    have h := sigma_pp_mul_sub_one' (e := a - 1) hp
    rwa [Nat.sub_add_cancel ha] at h
  have h2 : sigma (p ^ (b - 1)) * (p - 1) = p ^ b - 1 := by
    have h := sigma_pp_mul_sub_one' (e := b - 1) hp
    rwa [Nat.sub_add_cancel hb] at h
  obtain ⟨k, rfl⟩ := hdvd
  have hpow_dvd : p ^ a - 1 ∣ (p ^ a) ^ k - 1 := by
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ a) 1 k
  rw [← pow_mul] at hpow_dvd
  rw [← h1, ← h2] at hpow_dvd
  exact (Nat.mul_dvd_mul_iff_right hp_sub).mp hpow_dvd

/-- Multiplicativity of `σ` over the prime-power factorization of any nonzero `N`. -/
private lemma sigma_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ (N.factorization p)) := by
  classical
  have h_sub : ∀ T : Finset ℕ, T ⊆ N.primeFactors →
      sigma (∏ p ∈ T, p ^ (N.factorization p)) =
        ∏ p ∈ T, sigma (p ^ (N.factorization p)) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      simp [sigma]
    | @insert p s hps ih =>
      intro hs_sub
      have hp_mem : p ∈ N.primeFactors := hs_sub (Finset.mem_insert_self p s)
      have hs_mem : s ⊆ N.primeFactors := fun x hx => hs_sub (Finset.mem_insert_of_mem hx)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hcop : Nat.Coprime (p ^ (N.factorization p)) (∏ q ∈ s, q ^ (N.factorization q)) := by
        apply Nat.Coprime.prod_right
        intro q hq
        apply Nat.Coprime.pow
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hs_mem hq)
        have hne : p ≠ q := fun heq => hps (heq ▸ hq)
        exact (Nat.coprime_primes hp_prime hq_prime).mpr hne
      rw [Finset.prod_insert hps, Finset.prod_insert hps, ← ih hs_mem]
      unfold sigma
      exact Nat.Coprime.sum_divisors_mul hcop
  have hfull : ∏ p ∈ N.primeFactors, p ^ (N.factorization p) = N :=
    Nat.prod_factorization_pow_eq_self hN
  conv_lhs => rw [← hfull]
  exact h_sub N.primeFactors (Finset.Subset.refl _)

/-- If `σ(N)` is 18-smooth, then for every `p ∈ N.primeFactors`, every prime factor `r`
    of `N.factorization p + 1` must equal `5`. -/
private lemma exp_succ_prime_factor_eq_five {N p r : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 19)
    (hp : p ∈ N.primeFactors) (hr : r.Prime) (hr_dvd : r ∣ N.factorization p + 1) :
    r = 5 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge_3 : 3 ≤ p := by
    have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
    have hp_ne_2 : p ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ N := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨k, hk⟩ := h_odd_N
      obtain ⟨c, hc⟩ := h2
      omega
    have := hp_prime.two_le
    omega
  have he_even : 2 ∣ N.factorization p := qpn_factorization_even h_qpn p
  have hr_ne_2 : r ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := he_even
    obtain ⟨c, hc⟩ := hr_dvd
    omega
  have hr_ge_3 : 3 ≤ r := by
    have := hr.two_le
    omega
  have hr_odd : Odd r := hr.odd_of_ne_two hr_ne_2
  obtain ⟨t, ht⟩ := hr_odd
  have ht_ge : 2 * t + 1 ≥ 3 := by omega
  obtain ⟨q, hq_prime, hq_dvd_sig_t, _, hq_mod⟩ :=
    zsigmondy_theorem p t hp_prime hp_ge_3 ht_ge
  have h_sig_t_dvd_e : sigma (p ^ (2 * t)) ∣ sigma (p ^ (N.factorization p)) := by
    have h := sigma_pp_dvd_sigma_pp_of_dvd hp_prime (a := r) (b := N.factorization p + 1)
      (by omega) (by omega) hr_dvd
    have hr_sub : r - 1 = 2 * t := by omega
    rwa [hr_sub, Nat.add_sub_cancel] at h
  have h_sig_e_dvd_N : sigma (p ^ (N.factorization p)) ∣ sigma N := by
    rw [sigma_eq_prod_primeFactors h_qpn.1.ne']
    exact Finset.dvd_prod_of_mem _ hp
  have hq_dvd_N : q ∣ sigma N := dvd_trans hq_dvd_sig_t (dvd_trans h_sig_t_dvd_e h_sig_e_dvd_N)
  have hsig_ne : sigma N ≠ 0 := by rw [h_qpn.2]; omega
  have hq_mem : q ∈ (sigma N).primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_N, hsig_ne⟩
  have hq_lt : q < 19 := h_smooth q hq_mem
  have hq_mod8 : q % 8 = 1 ∨ q % 8 = 3 := qpn_sigma_prime_factor_mod_8 h_qpn hq_mem
  have hq_cases : q = 3 ∨ q = 11 ∨ q = 17 := prime_lt_19_mod_8_cases hq_prime hq_lt hq_mod8
  have hr_dvd_q_sub : r ∣ q - 1 := by
    rw [← ht] at hq_mod
    have hq_ge : 1 ≤ q := hq_prime.one_lt.le
    have h_div := Nat.div_add_mod q r
    rw [hq_mod] at h_div
    exact ⟨q / r, by omega⟩
  rcases hq_cases with rfl | rfl | rfl
  · have : r ≤ 2 := Nat.le_of_dvd (by decide) hr_dvd_q_sub
    omega
  · have hr_le : r ≤ 10 := Nat.le_of_dvd (by decide) hr_dvd_q_sub
    interval_cases r <;> simp_all (config := { decide := true })
  · have hr_dvd_2 : r ∣ 2 ^ 4 := by simpa using hr_dvd_q_sub
    have hr_dvd_two : r ∣ 2 := hr.dvd_of_dvd_pow hr_dvd_2
    have : r ≤ 2 := Nat.le_of_dvd (by decide) hr_dvd_two
    omega

/-- If every prime factor of `e + 1` is `5`, then any prime `q` with `q ≠ 5` and `¬ (5 ∣ q - 1)`
    cannot divide `σ(p ^ e)`. -/
private lemma not_dvd_sigma_pp_of_exp_factors_five {p e q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq_ne_5 : q ≠ 5) (h5_ndvd : ¬ (5 ∣ q - 1))
    (h_exp : ∀ r, r.Prime → r ∣ e + 1 → r = 5) :
    ¬ (q ∣ sigma (p ^ e)) := by
  intro hq_dvd_sig
  haveI : Fact q.Prime := ⟨hq⟩
  by_cases hq_dvd_sub : q ∣ p - 1
  · have hp_zmod : (p : ZMod q) = 1 := by
      have h1 : ((p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (p - 1) q).mpr hq_dvd_sub
      have hp1 : 1 ≤ p := hp.one_lt.le
      rw [Nat.cast_sub hp1, Nat.cast_one] at h1
      exact sub_eq_zero.mp h1
    have hsig_zmod : (sigma (p ^ e) : ZMod q) = ((e + 1 : ℕ) : ZMod q) := by
      rw [sigma_pp_eq_geom hp]
      push_cast
      simp [hp_zmod]
    have hsig_zero : (sigma (p ^ e) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (sigma (p ^ e)) q).mpr hq_dvd_sig
    rw [hsig_zmod] at hsig_zero
    have hq_dvd_e1 : q ∣ e + 1 := (ZMod.natCast_eq_zero_iff (e + 1) q).mp hsig_zero
    exact hq_ne_5 (h_exp q hq hq_dvd_e1)
  · have hq_dvd_pow : q ∣ p ^ (e + 1) - 1 := by
      rw [← sigma_pp_mul_sub_one' hp]
      exact dvd_mul_of_dvd_left hq_dvd_sig (p - 1)
    have hp_pow_zmod : (p : ZMod q) ^ (e + 1) = 1 := by
      have h1 : ((p ^ (e + 1) - 1 : ℕ) : ZMod q) = 0 :=
        (ZMod.natCast_eq_zero_iff (p ^ (e + 1) - 1) q).mpr hq_dvd_pow
      have hpow1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.one_lt.le
      rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at h1
      exact sub_eq_zero.mp h1
    have hp_ne_zero : (p : ZMod q) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (Nat.succ_ne_zero e)] at hp_pow_zmod
      exact zero_ne_one hp_pow_zmod
    have hp_fermat : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne_zero
    set d := orderOf (p : ZMod q)
    have hd_dvd_e1 : d ∣ e + 1 := orderOf_dvd_of_pow_eq_one hp_pow_zmod
    have hd_dvd_q1 : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one hp_fermat
    have hd_ne_zero : d ≠ 0 := by
      intro h0
      rw [h0] at hd_dvd_q1
      have hq2 : 2 ≤ q := hq.two_le
      have : q - 1 = 0 := zero_dvd_iff.mp hd_dvd_q1
      omega
    have hd_ne_one : d ≠ 1 := by
      intro h1
      have hp1 : (p : ZMod q) = 1 := by
        simpa [d] using orderOf_eq_one_iff.mp h1
      have hsub0 : ((p - 1 : ℕ) : ZMod q) = 0 := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, hp1, sub_self]
      exact hq_dvd_sub ((ZMod.natCast_eq_zero_iff (p - 1) q).mp hsub0)
    have hr_prime : d.minFac.Prime := Nat.minFac_prime hd_ne_one
    have hr_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
    have hr_eq_5 : d.minFac = 5 := h_exp d.minFac hr_prime (dvd_trans hr_dvd_d hd_dvd_e1)
    have h5_dvd : 5 ∣ q - 1 := by
      rw [← hr_eq_5]
      exact dvd_trans hr_dvd_d hd_dvd_q1
    exact h5_ndvd h5_dvd

/-- For every `k : ℕ`, `11 ^ k % 24` is either `1` or `11`. -/
private lemma eleven_pow_mod_24 (k : ℕ) : 11 ^ k % 24 = 1 ∨ 11 ^ k % 24 = 11 := by
  induction k with
  | zero => left; decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h1 | h11
    · right; rw [h1]
    · left; rw [h11]

/-- Unconditional smoothness exclusion: for any quasiperfect number `N`,
    `σ(N) = 2N + 1` cannot be 18-smooth. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_18_smooth {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 19) := by
  intro h_smooth
  have hsig_ne : sigma N ≠ 0 := by rw [h_qpn.2]; omega
  have h_not_dvd_3 : ¬ (3 ∣ sigma N) := by
    intro h3
    rw [sigma_eq_prod_primeFactors h_qpn.1.ne'] at h3
    obtain ⟨p, hp, h3_p⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp h3
    exact not_dvd_sigma_pp_of_exp_factors_five
      (Nat.prime_of_mem_primeFactors hp) Nat.prime_three (by decide) (by decide)
      (fun r hr hr_dvd => exp_succ_prime_factor_eq_five h_qpn h_smooth hp hr hr_dvd) h3_p
  have h_not_dvd_17 : ¬ (17 ∣ sigma N) := by
    intro h17
    rw [sigma_eq_prod_primeFactors h_qpn.1.ne'] at h17
    have h17_prime : Nat.Prime 17 := by decide
    obtain ⟨p, hp, h17_p⟩ := (h17_prime.prime.dvd_finsetProd_iff _).mp h17
    exact not_dvd_sigma_pp_of_exp_factors_five
      (Nat.prime_of_mem_primeFactors hp) h17_prime (by decide) (by decide)
      (fun r hr hr_dvd => exp_succ_prime_factor_eq_five h_qpn h_smooth hp hr hr_dvd) h17_p
  have h_pf_sub : (sigma N).primeFactors ⊆ {11} := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ sigma N := Nat.dvd_of_mem_primeFactors hq
    have hq_cases := prime_lt_19_mod_8_cases hq_prime (h_smooth q hq)
      (qpn_sigma_prime_factor_mod_8 h_qpn hq)
    rcases hq_cases with rfl | rfl | rfl
    · exact False.elim (h_not_dvd_3 hq_dvd)
    · exact Finset.mem_singleton_self 11
    · exact False.elim (h_not_dvd_17 hq_dvd)
  have h_sig_pow : sigma N = 11 ^ ((sigma N).factorization 11) := by
    have hprod : (∏ q ∈ (sigma N).primeFactors, q ^ ((sigma N).factorization q)) = sigma N :=
      Nat.prod_factorization_pow_eq_self hsig_ne
    have h_eq : (∏ q ∈ (sigma N).primeFactors, q ^ ((sigma N).factorization q)) =
        ∏ q ∈ ({11} : Finset ℕ), q ^ ((sigma N).factorization q) := by
      apply Finset.prod_subset h_pf_sub
      intro q _ hq_not
      have h0 : (sigma N).factorization q = 0 := by
        by_contra hne
        exact hq_not (Finsupp.mem_support_iff.mpr hne)
      rw [h0, pow_zero]
    rw [h_eq, Finset.prod_singleton] at hprod
    exact hprod.symm
  have h_mod24_11 : sigma N % 24 = 1 ∨ sigma N % 24 = 11 := by
    rw [h_sig_pow]
    exact eleven_pow_mod_24 ((sigma N).factorization 11)
  have h_touchard : sigma N % 24 = 3 ∨ sigma N % 24 = 19 := qpn_sigma_mod_24 h_qpn
  omega

/-- Unconditional lower bound on the largest prime factor of `σ(N)`:
    for every quasiperfect number `N`, there exists a prime factor `q` of `σ(N)`
    with `q ≥ 19`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_largest_prime_factor_ge_19 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (sigma N).primeFactors, 19 ≤ q := by
  by_contra h_no
  push Not at h_no
  exact qpn_sigma_not_18_smooth h_qpn h_no

/-- Equivalent form stated directly in terms of `2 * N + 1`:
    for every quasiperfect number `N`, `2 * N + 1` has a prime factor `q ≥ 19`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_prime_factor_ge_19 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (2 * N + 1).primeFactors, 19 ≤ q := by
  rw [← h_qpn.2]
  exact qpn_sigma_largest_prime_factor_ge_19 h_qpn

/-- Unconditional 42-smoothness exclusion: for every quasiperfect number `N`,
    `σ(N) = 2N + 1` cannot be 42-smooth. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_42_smooth {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 43) := by
  intro h_smooth
  obtain ⟨q, hq_prime, hq_dvd, hq_ge⟩ := exists_prime_dvd_sigma_ge_43 h_qpn
  have hsig_ne : sigma N ≠ 0 := by rw [h_qpn.2]; omega
  have hq_dvd_sig : q ∣ sigma N := by rwa [h_qpn.2]
  have hq_mem : q ∈ (sigma N).primeFactors := Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_sig, hsig_ne⟩
  have hq_lt : q < 43 := h_smooth q hq_mem
  omega

/-- Unconditional lower bound on the largest prime factor of `σ(N)`:
    for every quasiperfect number `N`, there exists a prime factor `q` of `σ(N)`
    with `q ≥ 43`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_largest_prime_factor_ge_43 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (sigma N).primeFactors, 43 ≤ q := by
  by_contra h_no
  push Not at h_no
  exact qpn_sigma_not_42_smooth h_qpn h_no

/-- Equivalent form stated directly in terms of `2 * N + 1`:
    for every quasiperfect number `N`, `2 * N + 1` has a prime factor `q ≥ 43`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_prime_factor_ge_43 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ q ∈ (2 * N + 1).primeFactors, 43 ≤ q := by
  rw [← h_qpn.2]
  exact qpn_sigma_largest_prime_factor_ge_43 h_qpn

end UALBF.QPN.SmoothnessBound
