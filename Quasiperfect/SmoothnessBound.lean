import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
import NumberTheory.RationalBounds
import NumberTheory.Zsigmondy
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.Kernel.SigmaSmoothnessCore
import Quasiperfect.TouchardQPN
import Quasiperfect.Valuation
/-!
# Unconditional Lower Bound on `P^+(σ(N)) = P^+(2N + 1)` via Smoothness Exclusion

Proves unconditionally (zero `sorry`, zero `axiom`, zero `native_decide`) that
for every quasiperfect number `N`:
1. Every prime factor `q ∈ (sigma N).primeFactors` satisfies `q ≡ 1 or 3 (mod 8)`.
2. `σ(N) = 2N + 1` cannot be 18-smooth (`qpn_sigma_not_18_smooth`, `≥ 19`).
3. `σ(N) = 2N + 1` cannot be 138-smooth (`qpn_sigma_not_138_smooth`), establishing
   `∃ q ∈ (sigma N).primeFactors, 139 ≤ q` (`qpn_sigma_largest_prime_factor_ge_139`)
   and `∃ q ∈ (2 * N + 1).primeFactors, 139 ≤ q` (`qpn_two_mul_add_one_prime_factor_ge_139`)
   via prime-`minFac` reduction, the `3 ∣ N` coprimality split, multi-variable
   geometric-series bounds (`NumberTheory.RationalBounds`), exact rational Rankin
   tail inequalities, and the zero-Mathlib pure-kernel `rfl` verifier
   (`UALBF.QPN.SigmaSmoothness281Verifier` in `Quasiperfect/Kernel/SigmaSmoothnessVerifier.lean`).
4. Preserves `qpn_sigma_not_42_smooth`, `qpn_sigma_largest_prime_factor_ge_43`, and
   `qpn_two_mul_add_one_prime_factor_ge_43` as backward-compatible corollaries.
-/

namespace UALBF.QPN.SmoothnessBound

open UALBF
open NumberTheory.RationalBounds
open NumberTheory.Zsigmondy
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.TouchardQPN
open UALBF.QPN.Valuation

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

/-! ### Prime-`minFac` Reduction, `3 ∣ N` Coprimality Split, and Rankin Tail Proof (`P^+(σ(N)) ≥ 139`) -/

private def Q139 : List ℕ :=
  [3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137]

/-- The 9 odd primes `r` dividing `q - 1` for some `q ∈ Q_{<139}`. -/
def R139 : List ℕ := [3, 5, 7, 11, 13, 17, 29, 41, 53]

/-- The allowed prime factors `D_r = {q ∈ Q_{<139} | q = r ∨ q ≡ 1 (mod r)}`. -/
def DForR (r : ℕ) : List ℕ :=
  match r with
  | 3 => [3, 19, 43, 67, 73, 97]
  | 5 => [11, 41, 131]
  | 7 => [43, 113]
  | 11 => [11, 67, 89]
  | 13 => [131]
  | 17 => [17, 137]
  | 29 => [59]
  | 41 => [41, 83]
  | 53 => [107]
  | _ => []

private lemma prime_lt_139_mod_8_mem_Q139 {q : ℕ} (hq : q.Prime) (hlt : q < 139)
    (hmod : q % 8 = 1 ∨ q % 8 = 3) : q ∈ Q139 := by
  have hdec : ∀ x < 139, x.Prime → (x % 8 = 1 ∨ x % 8 = 3) → x ∈ Q139 := by decide
  exact hdec q hlt hq hmod

private lemma odd_prime_dvd_pred_Q139_mem_R139 {q r : ℕ} (hq : q ∈ Q139)
    (hr : r.Prime) (hr_ne_2 : r ≠ 2) (hdvd : r ∣ q - 1) : r ∈ R139 := by
  have hq_dvd_M : q - 1 ∣ 2 ^ 5 * (3 ^ 2 * (5 * (7 * (11 * (13 * (17 * (29 * (41 * 53)))))))) := by
    have hdec : ∀ x ∈ Q139,
        x - 1 ∣ 2 ^ 5 * (3 ^ 2 * (5 * (7 * (11 * (13 * (17 * (29 * (41 * 53)))))))) := by decide
    exact hdec q hq
  have hr_dvd_M := dvd_trans hdvd hq_dvd_M
  have hr_ndvd_2 : ¬ (r ∣ 2 ^ 5) := fun h => hr_ne_2
    ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one)
  have hr_dvd_odd := (hr.dvd_mul.mp hr_dvd_M).resolve_left hr_ndvd_2
  simp only [R139, List.mem_cons, List.not_mem_nil, or_false]
  rcases hr.dvd_mul.mp hr_dvd_odd with h3 | hrest
  · left; exact (Nat.prime_three.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h3)).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h5 | hrest
  · right; left; exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd r h5).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h7 | hrest
  · right; right; left; exact ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd r h7).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h11 | hrest
  · right; right; right; left
    exact ((by decide : Nat.Prime 11).eq_one_or_self_of_dvd r h11).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h13 | hrest
  · right; right; right; right; left
    exact ((by decide : Nat.Prime 13).eq_one_or_self_of_dvd r h13).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h17 | hrest
  · right; right; right; right; right; left
    exact ((by decide : Nat.Prime 17).eq_one_or_self_of_dvd r h17).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h29 | hrest
  · right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 29).eq_one_or_self_of_dvd r h29).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h41 | h53
  · right; right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 41).eq_one_or_self_of_dvd r h41).resolve_left hr.ne_one
  · right; right; right; right; right; right; right; right
    exact ((by decide : Nat.Prime 53).eq_one_or_self_of_dvd r h53).resolve_left hr.ne_one

private lemma mem_DForR_of_Q139 {q r : ℕ} (hq : q ∈ Q139) (hr : r ∈ R139)
    (hrel : q = r ∨ r ∣ q - 1) : q ∈ DForR r := by
  have hdec : ∀ x ∈ Q139, ∀ y ∈ R139, (x = y ∨ y ∣ x - 1) → x ∈ DForR y := by decide
  exact hdec q hq r hr hrel

private lemma one_add_pow_of_sq_zero {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0) :
    ∀ j : ℕ, (1 + x) ^ j = 1 + (j : R) * x
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_sq_zero hx j]
    push_cast
    have hx2 : x * x = 0 := by simpa [pow_two] using hx
    calc (1 + (j : R) * x) * (1 + x)
        = 1 + ((j : R) + 1) * x + (j : R) * (x * x) := by ring
      _ = 1 + ((j : R) + 1) * x := by rw [hx2, mul_zero, add_zero]

/-- For any prime `p` and odd prime `r ≥ 3`, `v_r(σ(p^(r - 1))) ≤ 1`. -/
lemma sigma_pp_factorization_r_le_one {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr3 : 3 ≤ r) :
    (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hsig_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by
    rw [sigma_pp_eq_geom hp]
    have hpos : 0 < ∑ k ∈ Finset.range (r - 1 + 1), p ^ k :=
      Finset.sum_pos (fun k _ => pow_pos hp.pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hr2_dvd : r ^ 2 ∣ sigma (p ^ (r - 1)) :=
    dvd_trans (Nat.pow_dvd_pow r hgt) (Nat.ordProj_dvd (sigma (p ^ (r - 1))) r)
  have hr_dvd_sig : r ∣ sigma (p ^ (r - 1)) :=
    dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2_dvd
  -- First show r ∣ p - 1
  have hr_dvd_sub : r ∣ p - 1 := by
    by_contra hndvd
    haveI : Fact r.Prime := ⟨hr⟩
    have hr_dvd_pow : r ∣ p ^ r - 1 := by
      have hmul := sigma_pp_mul_sub_one' (e := r - 1) hp
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hmul
      rw [← hmul]
      exact dvd_mul_of_dvd_left hr_dvd_sig (p - 1)
    have hp_pow_zmod : (p : ZMod r) ^ r = 1 := by
      have h1 : ((p ^ r - 1 : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff (p ^ r - 1) r).mpr hr_dvd_pow
      have hpow1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.one_lt.le
      rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at h1
      exact sub_eq_zero.mp h1
    have hp_ne_zero : (p : ZMod r) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by omega : r ≠ 0)] at hp_pow_zmod
      exact zero_ne_one hp_pow_zmod
    have hp_fermat : (p : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne_zero
    set d := orderOf (p : ZMod r)
    have hd_dvd_r : d ∣ r := orderOf_dvd_of_pow_eq_one hp_pow_zmod
    have hd_dvd_r1 : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one hp_fermat
    have hd_ne_one : d ≠ 1 := by
      intro h1
      have hp1 : (p : ZMod r) = 1 := by simpa [d] using orderOf_eq_one_iff.mp h1
      have hsub0 : ((p - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, hp1, sub_self]
      exact hndvd ((ZMod.natCast_eq_zero_iff (p - 1) r).mp hsub0)
    have hd_eq_r : d = r := (hr.eq_one_or_self_of_dvd d hd_dvd_r).resolve_left hd_ne_one
    rw [hd_eq_r] at hd_dvd_r1
    have hle : r ≤ r - 1 := Nat.le_of_dvd (by omega) hd_dvd_r1
    omega
  -- Write p = 1 + k * r and expand σ(p^(r - 1)) in ZMod (r^2)
  obtain ⟨k, hk⟩ := hr_dvd_sub
  have hp_eq : p = 1 + k * r := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    rw [mul_comm] at hk
    omega
  set x : ZMod (r ^ 2) := (k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))
  have hr2_z : (r : ZMod (r ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (r ^ 2)
  have hx2 : x ^ 2 = 0 := by
    dsimp only [x]
    calc ((k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) ^ 2
        = (k : ZMod (r ^ 2)) ^ 2 * (r : ZMod (r ^ 2)) ^ 2 := by ring
      _ = 0 := by rw [hr2_z, mul_zero]
  have hp_zmod : (p : ZMod (r ^ 2)) = 1 + x := by
    rw [hp_eq]
    push_cast
    rfl
  have hsig_zmod : (sigma (p ^ (r - 1)) : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
    rw [sigma_pp_eq_geom hp, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    push_cast
    have hterm : ∀ j ∈ Finset.range r, (p : ZMod (r ^ 2)) ^ j = 1 + (j : ZMod (r ^ 2)) * x := by
      intro j _
      rw [hp_zmod]
      exact one_add_pow_of_sq_zero hx2 j
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    have hsum_nat : ∑ j ∈ Finset.range r, j = r * ((r - 1) / 2) := by
      have h2 := Finset.sum_range_id_mul_two r
      have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
      obtain ⟨t, ht⟩ := hr_odd
      have hdiv : (r - 1) / 2 = t := by omega
      have hmul : r * (r - 1) = (r * t) * 2 := by
        have hsub : r - 1 = 2 * t := by omega
        rw [hsub]
        ring
      rw [hdiv]
      omega
    have hsum_cast : (∑ j ∈ Finset.range r, (j : ZMod (r ^ 2))) =
        ((r * ((r - 1) / 2) : ℕ) : ZMod (r ^ 2)) := by
      rw [← hsum_nat, Nat.cast_sum]
    rw [hsum_cast]
    dsimp only [x]
    push_cast
    have hzero :
        (r : ZMod (r ^ 2)) * (((r - 1) / 2 : ℕ) : ZMod (r ^ 2)) *
          ((k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) = 0 := by
      calc (r : ZMod (r ^ 2)) * (((r - 1) / 2 : ℕ) : ZMod (r ^ 2)) *
              ((k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)))
          = (((r - 1) / 2 : ℕ) : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) *
              (r : ZMod (r ^ 2)) ^ 2 := by ring
        _ = 0 := by rw [hr2_z, mul_zero]
    rw [hzero, add_zero]
  have hsig_zero : (sigma (p ^ (r - 1)) : ZMod (r ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hr2_dvd
  rw [hsig_zmod] at hsig_zero
  have hr2_dvd_r : r ^ 2 ∣ r := (ZMod.natCast_eq_zero_iff r (r ^ 2)).mp hsig_zero
  have hle : r ^ 2 ≤ r := Nat.le_of_dvd (by omega) hr2_dvd_r
  nlinarith

/-- Prime-`minFac` reduction for 138-smooth `σ(N)`:
    for every `p ∈ N.primeFactors`, letting `r = (N.factorization p + 1).minFac`,
    we have `r.Prime`, `3 ≤ r`, `r ∈ R(Q_{<139})`, `σ(p^(r - 1)) ∣ σ(N)`,
    every prime factor of `σ(p^(r - 1))` lies in `D_r`, and `v_r(σ(p^(r - 1))) ≤ 1`. -/
@[ualbf_core_theorem]
theorem prime_minFac_reduction_139 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 139)
    (hp : p ∈ N.primeFactors) :
    let r := (N.factorization p + 1).minFac
    r.Prime ∧ 3 ≤ r ∧ r ∈ R139 ∧ sigma (p ^ (r - 1)) ∣ sigma N ∧
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r) ∧
      (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
  intro r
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
  have he_ge_2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ N.factorization p + 1 := Nat.minFac_dvd _
  have hr_ne_2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hr_dvd
    obtain ⟨k, hk⟩ := he_even
    obtain ⟨c, hc⟩ := hr_dvd
    omega
  have hr_ge_3 : 3 ≤ r := by
    have := hr_prime.two_le
    omega
  have hsig_r_dvd_e : sigma (p ^ (r - 1)) ∣ sigma (p ^ N.factorization p) := by
    have h := sigma_pp_dvd_sigma_pp_of_dvd hp_prime (a := r) (b := N.factorization p + 1)
      (by omega) (by omega) hr_dvd
    rwa [Nat.add_sub_cancel] at h
  have hsig_e_dvd_N : sigma (p ^ N.factorization p) ∣ sigma N := by
    rw [sigma_eq_prod_primeFactors h_qpn.1.ne']
    exact Finset.dvd_prod_of_mem _ hp
  have hsig_r_dvd_N : sigma (p ^ (r - 1)) ∣ sigma N := dvd_trans hsig_r_dvd_e hsig_e_dvd_N
  have hsig_ne0 : sigma N ≠ 0 := by rw [h_qpn.2]; omega
  -- Apply Zsigmondy to prove r ∈ R139
  have hr_mem_R139 : r ∈ R139 := by
    obtain ⟨t, ht⟩ := hr_prime.odd_of_ne_two hr_ne_2
    obtain ⟨q, hq_prime, hq_dvd_sig_t, _, hq_mod⟩ :=
      zsigmondy_theorem p t hp_prime hp_ge_3 (by omega)
    have hr_sub : r - 1 = 2 * t := by omega
    have hq_dvd_N : q ∣ sigma N := dvd_trans (hr_sub ▸ hq_dvd_sig_t) hsig_r_dvd_N
    have hq_mem : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_N, hsig_ne0⟩
    have hq_Q139 : q ∈ Q139 :=
      prime_lt_139_mod_8_mem_Q139 hq_prime (h_smooth q hq_mem) (qpn_sigma_prime_factor_mod_8 h_qpn hq_mem)
    have hr_dvd_q1 : r ∣ q - 1 := by
      rw [← ht] at hq_mod
      have hq_ge : 1 ≤ q := hq_prime.one_lt.le
      have hdiv := Nat.div_add_mod q r
      rw [hq_mod] at hdiv
      exact ⟨q / r, by omega⟩
    exact odd_prime_dvd_pred_Q139_mem_R139 hq_Q139 hr_prime hr_ne_2 hr_dvd_q1
  -- Show every prime factor of σ(p^(r - 1)) lies in DForR r
  have h_Dr_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_sig : q ∣ sigma (p ^ (r - 1)) := Nat.dvd_of_mem_primeFactors hq
    have hq_mem_N : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_sig hsig_r_dvd_N, hsig_ne0⟩
    have hq_Q139 : q ∈ Q139 :=
      prime_lt_139_mod_8_mem_Q139 hq_prime (h_smooth q hq_mem_N)
        (qpn_sigma_prime_factor_mod_8 h_qpn hq_mem_N)
    haveI : Fact q.Prime := ⟨hq_prime⟩
    have hrel : q = r ∨ r ∣ q - 1 := by
      by_cases hq_sub : q ∣ p - 1
      · left
        have hp_zmod : (p : ZMod q) = 1 := by
          have h1 : ((p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (p - 1) q).mpr hq_sub
          rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one] at h1
          exact sub_eq_zero.mp h1
        have hsig_zmod : (sigma (p ^ (r - 1)) : ZMod q) = (r : ZMod q) := by
          rw [sigma_pp_eq_geom hp_prime, Nat.sub_add_cancel (by omega : 1 ≤ r)]
          push_cast
          simp [hp_zmod]
        have hsig_zero : (sigma (p ^ (r - 1)) : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_sig
        rw [hsig_zmod] at hsig_zero
        have hq_dvd_r : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hsig_zero
        exact (hr_prime.eq_one_or_self_of_dvd q hq_dvd_r).resolve_left hq_prime.ne_one
      · right
        have hq_dvd_pow : q ∣ p ^ r - 1 := by
          have hmul := sigma_pp_mul_sub_one' (e := r - 1) hp_prime
          rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hmul
          rw [← hmul]
          exact dvd_mul_of_dvd_left hq_dvd_sig (p - 1)
        have hp_pow_zmod : (p : ZMod q) ^ r = 1 := by
          have h1 : ((p ^ r - 1 : ℕ) : ZMod q) = 0 :=
            (ZMod.natCast_eq_zero_iff (p ^ r - 1) q).mpr hq_dvd_pow
          have hpow1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp_prime.one_lt.le
          rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at h1
          exact sub_eq_zero.mp h1
        have hp_ne_zero : (p : ZMod q) ≠ 0 := by
          intro hz
          rw [hz, zero_pow (by omega : r ≠ 0)] at hp_pow_zmod
          exact zero_ne_one hp_pow_zmod
        have hp_fermat : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne_zero
        set d := orderOf (p : ZMod q)
        have hd_dvd_r : d ∣ r := orderOf_dvd_of_pow_eq_one hp_pow_zmod
        have hd_dvd_q1 : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one hp_fermat
        have hd_ne_one : d ≠ 1 := by
          intro h1
          have hp1 : (p : ZMod q) = 1 := by simpa [d] using orderOf_eq_one_iff.mp h1
          have hsub0 : ((p - 1 : ℕ) : ZMod q) = 0 := by
            rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one, hp1, sub_self]
          exact hq_sub ((ZMod.natCast_eq_zero_iff (p - 1) q).mp hsub0)
        have hd_eq_r : d = r := (hr_prime.eq_one_or_self_of_dvd d hd_dvd_r).resolve_left hd_ne_one
        rwa [← hd_eq_r]
    exact mem_DForR_of_Q139 hq_Q139 hr_mem_R139 hrel
  exact ⟨hr_prime, hr_ge_3, hr_mem_R139, hsig_r_dvd_N, h_Dr_smooth,
    sigma_pp_factorization_r_le_one hp_prime hr_prime hr_ge_3⟩

private lemma sigma_pp_strictMono {p₁ p₂ r : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hr : 3 ≤ r) (hlt : p₁ < p₂) : sigma (p₁ ^ (r - 1)) < sigma (p₂ ^ (r - 1)) := by
  rw [sigma_pp_eq_geom hp₁, sigma_pp_eq_geom hp₂, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  apply Finset.sum_lt_sum
  · intro k _
    exact Nat.pow_le_pow_left hlt.le k
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hlt⟩

private lemma sigma_pp_eq_prod_of_smooth {p r : ℕ} {D : Finset ℕ}
    (hp : p.Prime)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ D) :
    sigma (p ^ (r - 1)) = ∏ q ∈ D, q ^ ((sigma (p ^ (r - 1))).factorization q) := by
  have hsig_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by
    rw [sigma_pp_eq_geom hp]
    have hpos : 0 < ∑ k ∈ Finset.range (r - 1 + 1), p ^ k :=
      Finset.sum_pos (fun k _ => pow_pos hp.pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hprod : (∏ q ∈ (sigma (p ^ (r - 1))).primeFactors,
      q ^ ((sigma (p ^ (r - 1))).factorization q)) = sigma (p ^ (r - 1)) :=
    Nat.prod_factorization_pow_eq_self hsig_ne0
  conv_lhs => rw [← hprod]
  apply Finset.prod_subset h_smooth
  intro q _ hq_not
  have h0 : (sigma (p ^ (r - 1))).factorization q = 0 := by
    by_contra hne
    exact hq_not (Finsupp.mem_support_iff.mpr hne)
  rw [h0, pow_zero]

/-- Generic Rankin bucket sum bound for a single odd prime `r ≥ 3` and allowed prime set `D`. -/
private lemma rankin_bucket_sum_le {r : ℕ} {D S : Finset ℕ} {ρ : ℕ → ℚ}
    (hr : 3 ≤ r)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ D)
    (hS_cap : ∀ p ∈ S, (sigma (p ^ (r - 1))).factorization r ≤ 1)
    (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1)
    (hρ_spec : ∀ q ∈ D, (1 : ℚ) ≤ (q : ℚ) * (ρ q) ^ (4 * (r - 1))) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤
      (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) := by
  let e : ℕ → ℕ → ℕ := fun p q => (sigma (p ^ (r - 1))).factorization q
  have hterm : ∀ p ∈ S,
      (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / 4096 : ℚ) * ∏ q ∈ D, (ρ q) ^ (e p q) := by
    intro p hp
    have hp_prime := hS_prime p hp
    have hp_ge := hS_ge p hp
    have hsig_pos : 0 < sigma (p ^ (r - 1)) := by
      rw [sigma_pp_eq_geom hp_prime]
      exact Finset.sum_pos (fun k _ => pow_pos hp_prime.pos k)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hsig_lt : sigma (p ^ (r - 1)) < (p + 1) ^ (r - 1) := by
      rw [sigma_pp_eq_geom hp_prime]
      exact geom_sum_succ_lt_succ_pow hp_prime.one_lt.le (by omega)
    have hsig_eq : sigma (p ^ (r - 1)) = ∏ q ∈ D, q ^ (e p q) :=
      sigma_pp_eq_prod_of_smooth hp_prime (hS_smooth p hp)
    exact inv_pred_le_rankin_prod hp_ge hr hsig_pos hsig_lt hsig_eq hρ0 hρ_spec
  have he_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, (∀ q ∈ D, e p₁ q = e p₂ q) → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only [e] at hEq
    have hs1 := sigma_pp_eq_prod_of_smooth (hS_prime p₁ hp₁) (hS_smooth p₁ hp₁)
    have hs2 := sigma_pp_eq_prod_of_smooth (hS_prime p₂ hp₂) (hS_smooth p₂ hp₂)
    have hsig_eq : sigma (p₁ ^ (r - 1)) = sigma (p₂ ^ (r - 1)) := by
      rw [hs1, hs2]
      exact Finset.prod_congr rfl (fun q hq => by rw [hEq q hq])
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsig_eq (ne_of_lt (sigma_pp_strictMono (hS_prime p₁ hp₁) (hS_prime p₂ hp₂) hr hlt))
    · exact absurd hsig_eq (ne_of_gt (sigma_pp_strictMono (hS_prime p₂ hp₂) (hS_prime p₁ hp₁) hr hgt))
  have hgeom := sum_prod_pow_le_prod_geom_cap_one_of_injOn D r S e he_inj hS_cap ρ hρ0 hρ1
  calc ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1)
      ≤ ∑ p ∈ S, ((1 / 4096 : ℚ) * ∏ q ∈ D, (ρ q) ^ (e p q)) := Finset.sum_le_sum hterm
    _ = (1 / 4096 : ℚ) * ∑ p ∈ S, ∏ q ∈ D, (ρ q) ^ (e p q) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) :=
        mul_le_mul_of_nonneg_left hgeom (by norm_num)

private lemma rho_spec_of_nat_pow {q num d : ℕ}
    (h : 100000 ^ d ≤ q * num ^ d) :
    (1 : ℚ) ≤ (q : ℚ) * ((num : ℚ) / 100000) ^ d := by
  rw [div_pow, mul_div_assoc', one_le_div (by positivity : (0 : ℚ) < (100000 : ℚ) ^ d)]
  exact_mod_cast h

private lemma bucket_r3_no3_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ ({19, 43, 67, 73, 97} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 28604 / (10 ^ 6) := by
  let D : Finset ℕ := {19, 43, 67, 73, 97}
  let ρ : ℕ → ℚ := fun q => match q with
    | 19 => 69208 / 100000 | 43 => 62491 / 100000 | 67 => 59121 / 100000
    | 73 => 58491 / 100000 | 97 => 56449 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 3) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 19 * 69208 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ (42 + 1) * 62491 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 67 * 59121 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 73 * 58491 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 97 * 56449 ^ 8))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 3 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      28604 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket_r3_all_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ ({3, 19, 43, 67, 73, 97} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 53538 / (10 ^ 6) := by
  let D : Finset ℕ := {3, 19, 43, 67, 73, 97}
  let ρ : ℕ → ℚ := fun q => match q with
    | 3 => 87169 / 100000 | 19 => 69208 / 100000 | 43 => 62491 / 100000
    | 67 => 59121 / 100000 | 73 => 58491 / 100000 | 97 => 56449 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 3) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 3 * 87169 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 19 * 69208 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ (42 + 1) * 62491 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 67 * 59121 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 73 * 58491 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 97 * 56449 ^ 8))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 3 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      53538 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket_r5_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 4)).primeFactors, q ∈ ({11, 41, 131} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 4)).factorization 5 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 32246 / (10 ^ 6) := by
  let D : Finset ℕ := {11, 41, 131}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 86083 / 100000 | 41 => 79287 / 100000 | 131 => 73735 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 5) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 16 ≤ 11 * 86083 ^ 16)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 16 ≤ 41 * 79287 ^ 16)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 16 ≤ 131 * 73735 ^ 16))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 5 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      32246 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket_r7_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 6)).primeFactors, q ∈ ({43, 113} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 6)).factorization 7 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 9415 / (10 ^ 6) := by
  let D : Finset ℕ := {43, 113}
  let ρ : ℕ → ℚ := fun q => match q with
    | 43 => 85495 / 100000 | 113 => 82122 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 7) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 24 ≤ (42 + 1) * 85495 ^ 24)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 24 ≤ 113 * 82122 ^ 24))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 7 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      9415 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket_r11_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 10)).primeFactors, q ∈ ({11, 67, 89} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 10)).factorization 11 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 44764 / (10 ^ 6) := by
  let D : Finset ℕ := {11, 67, 89}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 94182 / 100000 | 67 => 90022 / 100000 | 89 => 89386 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 11) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 40 ≤ 11 * 94182 ^ 40)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 40 ≤ 67 * 90022 ^ 40)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 40 ≤ 89 * 89386 ^ 40))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 11 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      44764 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket_r13_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 12)).primeFactors, q ∈ ({131} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 12)).factorization 13 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 2529 / (10 ^ 6) := by
  let D : Finset ℕ := {131}
  let ρ : ℕ → ℚ := fun q => match q with | 131 => 90343 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 13) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      exact rho_spec_of_nat_pow (by decide : 100000 ^ 48 ≤ 131 * 90343 ^ 48))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 13 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      2529 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket_r17_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 16)).primeFactors, q ∈ ({17, 137} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 16)).factorization 17 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 6457 / (10 ^ 6) := by
  let D : Finset ℕ := {17, 137}
  let ρ : ℕ → ℚ := fun q => match q with
    | 17 => 95670 / 100000 | 137 => 92601 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 17) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 64 ≤ 17 * 95670 ^ 64)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 64 ≤ 137 * 92601 ^ 64))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 17 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      6457 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket_r29_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 28)).primeFactors, q ∈ ({59} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 28)).factorization 29 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 6830 / (10 ^ 6) := by
  let D : Finset ℕ := {59}
  let ρ : ℕ → ℚ := fun q => match q with | 59 => 96425 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 29) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      exact rho_spec_of_nat_pow (by decide : 100000 ^ 112 ≤ 59 * 96425 ^ 112))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 29 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      6830 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket_r41_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 40)).primeFactors, q ∈ ({41, 83} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 40)).factorization 41 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 17727 / (10 ^ 6) := by
  let D : Finset ℕ := {41, 83}
  let ρ : ℕ → ℚ := fun q => match q with
    | 41 => 97706 / 100000 | 83 => 97277 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 41) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 160 ≤ 41 * 97706 ^ 160)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 160 ≤ 83 * 97277 ^ 160))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 41 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      17727 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket_r53_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 52)).primeFactors, q ∈ ({107} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 52)).factorization 53 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 10993 / (10 ^ 6) := by
  let D : Finset ℕ := {107}
  let ρ : ℕ → ℚ := fun q => match q with | 107 => 97779 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 53) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      exact rho_spec_of_nat_pow (by decide : 100000 ^ 208 ≤ 107 * 97779 ^ 208))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 53 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      10993 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma sigma_pp_div_le_one_add_inv_pred' {p e : ℕ} (hp : p.Prime) :
    (sigma (p ^ e) : ℚ) / (p ^ e : ℚ) ≤ 1 + (1 : ℚ) / ((p : ℚ) - 1) := by
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hp_sub_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpe_pos : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have hmul : (sigma (p ^ e) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
    have hnat := sigma_pp_mul_sub_one' (e := e) hp
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpow1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp1
    have hcast : ((sigma (p ^ e) * (p - 1) : ℕ) : ℚ) = ((p ^ (e + 1) - 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at hcast
    exact hcast
  have h1 : (sigma (p ^ e) : ℚ) / (p ^ e : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    rw [div_le_div_iff₀ hpe_pos hp_sub_pos, hmul, pow_succ]
    linarith
  have h2 : (p : ℚ) / ((p : ℚ) - 1) = 1 + (1 : ℚ) / ((p : ℚ) - 1) := by
    field_simp
    ring
  linarith

private lemma abundancy_index_eq_prod_primeFactors' {N : ℕ} (hN : N ≠ 0) :
    abundancy_index N =
      ∏ p ∈ N.primeFactors, (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ) := by
  unfold abundancy_index
  have hprod_N : (N : ℚ) = ∏ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℚ) := by
    have h := Nat.prod_factorization_pow_eq_self hN
    conv_lhs => rw [← h]
    push_cast
    rfl
  have hprod_sig : (sigma N : ℚ) = ∏ p ∈ N.primeFactors, (sigma (p ^ N.factorization p) : ℚ) := by
    rw [sigma_eq_prod_primeFactors hN]
    push_cast
    rfl
  rw [hprod_sig, hprod_N, Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  push_cast
  rfl

/-- Helper: partition `T` by `(N.factorization p + 1).minFac ∈ R139` and bound
    `∑ p ∈ T, 1 / (p - 1)` in both the `3 ∣ N` (`≤ 159715/1000000`) and
    `3 ∤ N` (`≤ 184669/1000000`) cases. -/
private lemma tail_sum_rankin_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 139)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, 65539 ≤ p) :
    (3 ∣ N → ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 159565 / (10 ^ 6)) ∧
    (¬ (3 ∣ N) → ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 184499 / (10 ^ 6)) := by
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  let RFin : Finset ℕ := {3, 5, 7, 11, 13, 17, 29, 41, 53}
  have hmaps : ∀ p ∈ T, rOf p ∈ RFin := by
    intro p hp
    have hred := prime_minFac_reduction_139 h_qpn h_smooth (hT_sub hp)
    have hr_mem : rOf p ∈ R139 := hred.2.2.1
    simp only [R139, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    simp only [RFin, Finset.mem_insert, Finset.mem_singleton]
    exact hr_mem
  have hfiber :
      ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) =
        ∑ r ∈ RFin, ∑ p ∈ T.filter (fun p => rOf p = r), (1 : ℚ) / ((p : ℚ) - 1) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hRFin_expand :
      ∑ r ∈ RFin, ∑ p ∈ T.filter (fun p => rOf p = r), (1 : ℚ) / ((p : ℚ) - 1) =
        (∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 5), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 7), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 11), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 13), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 17), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 29), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 41), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 53), (1 : ℚ) / ((p : ℚ) - 1)) := by
    simp [RFin]
    ring
  have hprime_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), p.Prime :=
    fun _ p hp => Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1)
  have hge_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), 65539 ≤ p :=
    fun _ p hp => hT_ge p (Finset.mem_filter.mp hp).1
  have hcap_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
    intro r p hp
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_139 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.2
  have hsmooth_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r := by
    intro r p hp
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_139 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.1
  have hb5 : ∑ p ∈ T.filter (fun p => rOf p = 5), (1 : ℚ) / ((p : ℚ) - 1) ≤ 32246 / (10 ^ 6) :=
    bucket_r5_le (hprime_f 5) (hge_f 5)
      (fun p hp q hq => by
        have hmem := hsmooth_f 5 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmem)
      (hcap_f 5)
  have hb7 : ∑ p ∈ T.filter (fun p => rOf p = 7), (1 : ℚ) / ((p : ℚ) - 1) ≤ 9415 / (10 ^ 6) :=
    bucket_r7_le (hprime_f 7) (hge_f 7)
      (fun p hp q hq => by
        have hmem := hsmooth_f 7 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmem)
      (hcap_f 7)
  have hb11 : ∑ p ∈ T.filter (fun p => rOf p = 11), (1 : ℚ) / ((p : ℚ) - 1) ≤ 44764 / (10 ^ 6) :=
    bucket_r11_le (hprime_f 11) (hge_f 11)
      (fun p hp q hq => by
        have hmem := hsmooth_f 11 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmem)
      (hcap_f 11)
  have hb13 : ∑ p ∈ T.filter (fun p => rOf p = 13), (1 : ℚ) / ((p : ℚ) - 1) ≤ 2529 / (10 ^ 6) :=
    bucket_r13_le (hprime_f 13) (hge_f 13)
      (fun p hp q hq => by
        have hmem := hsmooth_f 13 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]
        exact hmem)
      (hcap_f 13)
  have hb17 : ∑ p ∈ T.filter (fun p => rOf p = 17), (1 : ℚ) / ((p : ℚ) - 1) ≤ 6457 / (10 ^ 6) :=
    bucket_r17_le (hprime_f 17) (hge_f 17)
      (fun p hp q hq => by
        have hmem := hsmooth_f 17 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmem)
      (hcap_f 17)
  have hb29 : ∑ p ∈ T.filter (fun p => rOf p = 29), (1 : ℚ) / ((p : ℚ) - 1) ≤ 6830 / (10 ^ 6) :=
    bucket_r29_le (hprime_f 29) (hge_f 29)
      (fun p hp q hq => by
        have hmem := hsmooth_f 29 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]
        exact hmem)
      (hcap_f 29)
  have hb41 : ∑ p ∈ T.filter (fun p => rOf p = 41), (1 : ℚ) / ((p : ℚ) - 1) ≤ 17727 / (10 ^ 6) :=
    bucket_r41_le (hprime_f 41) (hge_f 41)
      (fun p hp q hq => by
        have hmem := hsmooth_f 41 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmem)
      (hcap_f 41)
  have hb53 : ∑ p ∈ T.filter (fun p => rOf p = 53), (1 : ℚ) / ((p : ℚ) - 1) ≤ 10993 / (10 ^ 6) :=
    bucket_r53_le (hprime_f 53) (hge_f 53)
      (fun p hp q hq => by
        have hmem := hsmooth_f 53 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]
        exact hmem)
      (hcap_f 53)
  constructor
  · intro h3_dvd
    have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
      fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
    have hb3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 28604 / (10 ^ 6) :=
      bucket_r3_no3_le (hprime_f 3) (hge_f 3)
        (fun p hp q hq => by
          have hp' := Finset.mem_filter.mp hp
          have hred := prime_minFac_reduction_139 h_qpn h_smooth (hT_sub hp'.1)
          have hmem := hsmooth_f 3 p hp q hq
          have hq_ne_3 : q ≠ 3 := by
            rintro rfl
            have h3_dvd_p : 3 ∣ sigma (p ^ 2) := Nat.dvd_of_mem_primeFactors hq
            have hsig_dvd : sigma (p ^ 2) ∣ sigma N := by
              simpa [rOf, hp'.2] using hred.2.2.2.1
            exact h3_ndvd_sig (dvd_trans h3_dvd_p hsig_dvd)
          simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hmem with rfl | hrest
          · exact False.elim (hq_ne_3 rfl)
          · exact hrest)
        (hcap_f 3)
    rw [hfiber, hRFin_expand]
    linarith
  · intro _
    have hb3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 53538 / (10 ^ 6) :=
      bucket_r3_all_le (hprime_f 3) (hge_f 3)
        (fun p hp q hq => by
          have hmem := hsmooth_f 3 p hp q hq
          simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hmem)
        (hcap_f 3)
    rw [hfiber, hRFin_expand]
    linarith

/-- Parameterized 138-smoothness exclusion given the small-prime classification below `65539`. -/
theorem qpn_sigma_not_138_smooth_of_small_primes
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < 65539 → r ∈ R139 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 139) := by
  intro h_smooth
  have hN_ne0 : N ≠ 0 := h_qpn.1.ne'
  have hN_pos_q : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
  have habund_gt2 : (2 : ℚ) < abundancy_index N := by
    have htarget : abundancy_index N = 2 + 1 / (N : ℚ) := by
      unfold abundancy_index
      rw [h_qpn.2]
      push_cast
      have hne : (N : ℚ) ≠ 0 := ne_of_gt hN_pos_q
      field_simp
    rw [htarget]
    have hinv : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hN_pos_q
    linarith
  let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
  have hfAb_nn : ∀ p, (0 : ℚ) ≤ fAb p := fun p => by dsimp only [fAb]; positivity
  by_cases h3_dvd : 3 ∣ N
  · -- Case 1: 3 ∣ N. By gcd(N, σ(N)) = 1, 3 ∤ σ(N), excluding (p = 7, r = 3).
    have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
      fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
    have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hN_ne0⟩
    set T := N.primeFactors.erase 3
    have hT_sub : T ⊆ N.primeFactors := Finset.erase_subset 3 N.primeFactors
    have hT_ge : ∀ p ∈ T, 65539 ≤ p := by
      intro p hp
      have hp_ne_3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_ge_3 : 3 ≤ p := by
        have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
        have hp_ne_2 : p ≠ 2 := by
          rintro rfl
          obtain ⟨k, hk⟩ := h_odd_N
          obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp_mem
          omega
        have := hp_prime.two_le
        omega
      by_contra hlt
      push Not at hlt
      have hred := prime_minFac_reduction_139 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt
        hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, hr3⟩ | ⟨rfl, _⟩
      · have hsig_dvd : sigma (7 ^ 2) ∣ sigma N := by simpa [hr3] using hred.2.2.2.1
        have h3_dvd_57 : 3 ∣ sigma (7 ^ 2) := by
          rw [sigma_pp_eq_geom (by decide : Nat.Prime 7)]
          decide
        exact h3_ndvd_sig (dvd_trans h3_dvd_57 hsig_dvd)
      · exact hp_ne_3 rfl
    have hsum_tight : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 159565 / (10 ^ 6) :=
      (tail_sum_rankin_le h_qpn h_smooth T hT_sub hT_ge).1 h3_dvd
    have h10_6 : ((10 : ℚ) ^ 6) = (1000 : ℚ) * 1000 := by
      have h10_3 : (10 : ℚ) ^ 3 = 1000 := by norm_num
      rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, h10_3]
    have hsum_le : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 4 / 25 := by
      have hfrac : (159565 : ℚ) / ((10 : ℚ) ^ 6) ≤ 4 / 25 := by
        rw [h10_6, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (159565 : ℚ) ≤ 160 * 1000 := by norm_num
        calc (159565 : ℚ) * 25 ≤ (160 * 1000) * 25 := by linarith
          _ = 4 * (1000 * 1000) := by ring
      exact le_trans hsum_tight hfrac
    have hinv_nn : ∀ p ∈ T, (0 : ℚ) ≤ (1 : ℚ) / ((p : ℚ) - 1) := by
      intro p hp
      have hp_ge := hT_ge p hp
      have : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (65539 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge
        linarith
      positivity
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 1 / (1 - 4 / 25) := by
      have hstep1 : ∏ p ∈ T, fAb p ≤ ∏ p ∈ T, (1 + (1 : ℚ) / ((p : ℚ) - 1)) := by
        apply Finset.prod_le_prod (fun p _ => hfAb_nn p)
        intro p hp
        exact sigma_pp_div_le_one_add_inv_pred' (Nat.prime_of_mem_primeFactors (hT_sub hp))
      have hweier := prod_one_plus_le_inv T (fun p => (1 : ℚ) / ((p : ℚ) - 1)) hinv_nn (by linarith)
      have hden_pos : (0 : ℚ) < 1 - 4 / 25 := by norm_num
      have hinv_le : 1 / (1 - ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1)) ≤ 1 / (1 - 4 / 25) :=
        div_le_div_of_nonneg_left one_pos.le hden_pos (by linarith)
      exact le_trans hstep1 (le_trans hweier hinv_le)
    have hf3_le : fAb 3 ≤ 3 / 2 := by
      have h := sigma_pp_div_le_one_add_inv_pred' (e := N.factorization 3) Nat.prime_three
      dsimp only [fAb]
      linarith
    have habund_le : abundancy_index N ≤ 25 / 14 := by
      rw [abundancy_index_eq_prod_primeFactors' hN_ne0, ← Finset.mul_prod_erase _ fAb h3_mem]
      have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
      calc fAb 3 * ∏ p ∈ T, fAb p
          ≤ (3 / 2 : ℚ) * (1 / (1 - 4 / 25)) :=
            mul_le_mul hf3_le hprod_T_le hT_nn (by norm_num)
        _ ≤ 25 / 14 := by norm_num
    linarith
  · -- Case 2: 3 ∤ N. Then 3 ∉ N.primeFactors, excluding (p = 3, r = 5).
    set T := N.primeFactors.erase 7
    have hT_sub : T ⊆ N.primeFactors := Finset.erase_subset 7 N.primeFactors
    have hT_ge : ∀ p ∈ T, 65539 ≤ p := by
      intro p hp
      have hp_ne_7 : p ≠ 7 := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_ge_3 : 3 ≤ p := by
        have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
        have hp_ne_2 : p ≠ 2 := by
          rintro rfl
          obtain ⟨k, hk⟩ := h_odd_N
          obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp_mem
          omega
        have := hp_prime.two_le
        omega
      by_contra hlt
      push Not at hlt
      have hred := prime_minFac_reduction_139 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt
        hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hp_ne_7 rfl
      · exact h3_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
    have hsum_tight : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 184499 / (10 ^ 6) :=
      (tail_sum_rankin_le h_qpn h_smooth T hT_sub hT_ge).2 h3_dvd
    have h10_6 : ((10 : ℚ) ^ 6) = (1000 : ℚ) * 1000 := by
      have h10_3 : (10 : ℚ) ^ 3 = 1000 := by norm_num
      rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, h10_3]
    have hsum_le : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 37 / 200 := by
      have hfrac : (184499 : ℚ) / ((10 : ℚ) ^ 6) ≤ 37 / 200 := by
        rw [h10_6, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (184499 : ℚ) ≤ 185 * 1000 := by norm_num
        calc (184499 : ℚ) * 200 ≤ (185 * 1000) * 200 := by linarith
          _ = 37 * (1000 * 1000) := by ring
      exact le_trans hsum_tight hfrac
    have hinv_nn : ∀ p ∈ T, (0 : ℚ) ≤ (1 : ℚ) / ((p : ℚ) - 1) := by
      intro p hp
      have hp_ge := hT_ge p hp
      have : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (65539 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge
        linarith
      positivity
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 1 / (1 - 37 / 200) := by
      have hstep1 : ∏ p ∈ T, fAb p ≤ ∏ p ∈ T, (1 + (1 : ℚ) / ((p : ℚ) - 1)) := by
        apply Finset.prod_le_prod (fun p _ => hfAb_nn p)
        intro p hp
        exact sigma_pp_div_le_one_add_inv_pred' (Nat.prime_of_mem_primeFactors (hT_sub hp))
      have hweier := prod_one_plus_le_inv T (fun p => (1 : ℚ) / ((p : ℚ) - 1)) hinv_nn (by linarith)
      have hden_pos : (0 : ℚ) < 1 - 37 / 200 := by norm_num
      have hinv_le : 1 / (1 - ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1)) ≤ 1 / (1 - 37 / 200) :=
        div_le_div_of_nonneg_left one_pos.le hden_pos (by linarith)
      exact le_trans hstep1 (le_trans hweier hinv_le)
    have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
    have habund_le : abundancy_index N ≤ 1400 / 978 := by
      rw [abundancy_index_eq_prod_primeFactors' hN_ne0]
      by_cases h7 : 7 ∈ N.primeFactors
      · rw [← Finset.mul_prod_erase _ fAb h7]
        have hf7_le : fAb 7 ≤ 7 / 6 := by
          have h := sigma_pp_div_le_one_add_inv_pred' (e := N.factorization 7)
            (by decide : Nat.Prime 7)
          dsimp only [fAb]
          linarith
        calc fAb 7 * ∏ p ∈ T, fAb p
            ≤ (7 / 6 : ℚ) * (1 / (1 - 37 / 200)) :=
              mul_le_mul hf7_le hprod_T_le hT_nn (by norm_num)
          _ ≤ 1400 / 978 := by norm_num
      · have hTeq : T = N.primeFactors := Finset.erase_eq_of_notMem h7
        rw [← hTeq]
        calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
          _ ≤ (7 / 6 : ℚ) * (1 / (1 - 37 / 200)) :=
              mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
          _ ≤ 1400 / 978 := by norm_num
    linarith

/-! ### Generalized Per-Bucket Rankin & Fiber Weierstrass Proof (`P^+(σ(N)) ≥ 281`) -/

open UALBF.QPN.SigmaSmoothness281

private def Q281 : List ℕ :=
  [3, 11, 17, 19, 41, 43, 59, 67, 73, 83, 89, 97, 107, 113, 131, 137,
   139, 163, 179, 193, 211, 227, 233, 241, 251, 257]

private lemma prime_lt_281_mod_8_mem_Q281 {q : ℕ} (hq : q.Prime) (hlt : q < 281)
    (hmod : q % 8 = 1 ∨ q % 8 = 3) : q ∈ Q281 := by
  have hnot_comp : ∀ d : ℕ, 2 ≤ d → d * d ≤ q → q % d ≠ 0 := by
    intro d hd2 hsq hm
    rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with h1 | hself
    · omega
    · nlinarith
  have hq2 : 2 ≤ q := hq.two_le
  have hk_lt : q / 8 < 36 := by omega
  rcases hmod with h1 | h3
  · have hq_eq : q = 8 * (q / 8) + 1 := by omega
    have hdec : ∀ k ∈ List.range 36,
        let x := 8 * k + 1
        x < 281 → 2 ≤ x → (∀ d ∈ List.range 17, 2 ≤ d → d * d ≤ x → x % d ≠ 0) → x ∈ Q281 := by
      decide
    rw [hq_eq]
    exact hdec (q / 8) (List.mem_range.mpr hk_lt) (by omega) (by omega)
      (fun d _ hd2 hsq => by rw [← hq_eq] at hsq ⊢; exact hnot_comp d hd2 hsq)
  · have hq_eq : q = 8 * (q / 8) + 3 := by omega
    have hdec : ∀ k ∈ List.range 36,
        let x := 8 * k + 3
        x < 281 → 2 ≤ x → (∀ d ∈ List.range 17, 2 ≤ d → d * d ≤ x → x % d ≠ 0) → x ∈ Q281 := by
      decide
    rw [hq_eq]
    exact hdec (q / 8) (List.mem_range.mpr hk_lt) (by omega) (by omega)
      (fun d _ hd2 hsq => by rw [← hq_eq] at hsq ⊢; exact hnot_comp d hd2 hsq)

private lemma odd_prime_dvd_pred_Q281_mem_R281 {q r : ℕ} (hq : q ∈ Q281)
    (hr : r.Prime) (hr_ne_2 : r ≠ 2) (hdvd : r ∣ q - 1) : r ∈ R281 := by
  -- Note: Fermat prime 257 satisfies 257 - 1 = 2^8, contributing zero odd prime divisors.
  have hq_dvd_M : q - 1 ∣
      2 ^ 8 * (3 ^ 4 * (5 ^ 3 * (7 * (11 * (13 * (17 * (23 * (29 * (41 * (53 * (89 * 113))))))))))) := by
    have hdec : ∀ x ∈ Q281, x - 1 ∣
        2 ^ 8 * (3 ^ 4 * (5 ^ 3 * (7 * (11 * (13 * (17 * (23 * (29 * (41 * (53 * (89 * 113))))))))))) := by
      decide
    exact hdec q hq
  have hr_dvd_M := dvd_trans hdvd hq_dvd_M
  have hr_ndvd_2 : ¬ (r ∣ 2 ^ 8) := fun h => hr_ne_2
    ((Nat.prime_two.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h)).resolve_left hr.ne_one)
  have hr_dvd_odd := (hr.dvd_mul.mp hr_dvd_M).resolve_left hr_ndvd_2
  simp only [R281, List.mem_cons, List.not_mem_nil, or_false]
  rcases hr.dvd_mul.mp hr_dvd_odd with h3 | hrest
  · left; exact (Nat.prime_three.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h3)).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h5 | hrest
  · right; left; exact ((by decide : Nat.Prime 5).eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow h5)).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h7 | hrest
  · right; right; left; exact ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd r h7).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h11 | hrest
  · right; right; right; left
    exact ((by decide : Nat.Prime 11).eq_one_or_self_of_dvd r h11).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h13 | hrest
  · right; right; right; right; left
    exact ((by decide : Nat.Prime 13).eq_one_or_self_of_dvd r h13).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h17 | hrest
  · right; right; right; right; right; left
    exact ((by decide : Nat.Prime 17).eq_one_or_self_of_dvd r h17).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h23 | hrest
  · right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 23).eq_one_or_self_of_dvd r h23).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h29 | hrest
  · right; right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 29).eq_one_or_self_of_dvd r h29).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h41 | hrest
  · right; right; right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 41).eq_one_or_self_of_dvd r h41).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h53 | hrest
  · right; right; right; right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 53).eq_one_or_self_of_dvd r h53).resolve_left hr.ne_one
  rcases hr.dvd_mul.mp hrest with h89 | h113
  · right; right; right; right; right; right; right; right; right; right; left
    exact ((by decide : Nat.Prime 89).eq_one_or_self_of_dvd r h89).resolve_left hr.ne_one
  · right; right; right; right; right; right; right; right; right; right; right
    exact ((by decide : Nat.Prime 113).eq_one_or_self_of_dvd r h113).resolve_left hr.ne_one

private lemma mem_DForR281_of_Q281 {q r : ℕ} (hq : q ∈ Q281) (hr : r ∈ R281)
    (hrel : q = r ∨ r ∣ q - 1) : q ∈ DForR281 r := by
  have hdec : ∀ x ∈ Q281, ∀ y ∈ R281, (x = y ∨ y ∣ x - 1) → x ∈ DForR281 y := by decide
  exact hdec q hq r hr hrel

/-- Prime-`minFac` reduction for 280-smooth `σ(N)`:
    for every `p ∈ N.primeFactors`, letting `r = (N.factorization p + 1).minFac`,
    we have `r.Prime`, `3 ≤ r`, `r ∈ R281`, `σ(p^(r - 1)) ∣ σ(N)`,
    every prime factor of `σ(p^(r - 1))` lies in `DForR281 r`, and `v_r(σ(p^(r - 1))) ≤ 1`. -/
@[ualbf_core_theorem]
theorem prime_minFac_reduction_281 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 281)
    (hp : p ∈ N.primeFactors) :
    let r := (N.factorization p + 1).minFac
    r.Prime ∧ 3 ≤ r ∧ r ∈ R281 ∧ sigma (p ^ (r - 1)) ∣ sigma N ∧
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) ∧
      (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
  intro r
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_ge_3 : 3 ≤ p := by
    have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
    have hp_ne_2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := h_odd_N
      obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp
      omega
    have := hp_prime.two_le
    omega
  have he_even : 2 ∣ N.factorization p := qpn_factorization_even h_qpn p
  have he_ge_2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd : r ∣ N.factorization p + 1 := Nat.minFac_dvd _
  have hr_ne_2 : r ≠ 2 := by
    intro hr2
    rw [hr2] at hr_dvd
    obtain ⟨k, hk⟩ := he_even
    obtain ⟨c, hc⟩ := hr_dvd
    omega
  have hr_ge_3 : 3 ≤ r := by
    have := hr_prime.two_le
    omega
  have hsig_r_dvd_e : sigma (p ^ (r - 1)) ∣ sigma (p ^ N.factorization p) := by
    have h := sigma_pp_dvd_sigma_pp_of_dvd hp_prime (a := r) (b := N.factorization p + 1)
      (by omega) (by omega) hr_dvd
    rwa [Nat.add_sub_cancel] at h
  have hsig_e_dvd_N : sigma (p ^ N.factorization p) ∣ sigma N := by
    rw [sigma_eq_prod_primeFactors h_qpn.1.ne']
    exact Finset.dvd_prod_of_mem _ hp
  have hsig_r_dvd_N : sigma (p ^ (r - 1)) ∣ sigma N := dvd_trans hsig_r_dvd_e hsig_e_dvd_N
  have hsig_ne0 : sigma N ≠ 0 := by rw [h_qpn.2]; omega
  have hr_mem_R281 : r ∈ R281 := by
    obtain ⟨t, ht⟩ := hr_prime.odd_of_ne_two hr_ne_2
    obtain ⟨q, hq_prime, hq_dvd_sig_t, _, hq_mod⟩ :=
      zsigmondy_theorem p t hp_prime hp_ge_3 (by omega)
    have hr_sub : r - 1 = 2 * t := by omega
    have hq_dvd_N : q ∣ sigma N := dvd_trans (hr_sub ▸ hq_dvd_sig_t) hsig_r_dvd_N
    have hq_mem : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_N, hsig_ne0⟩
    have hq_Q281 : q ∈ Q281 :=
      prime_lt_281_mod_8_mem_Q281 hq_prime (h_smooth q hq_mem) (qpn_sigma_prime_factor_mod_8 h_qpn hq_mem)
    have hr_dvd_q1 : r ∣ q - 1 := by
      rw [← ht] at hq_mod
      have hq_ge : 1 ≤ q := hq_prime.one_lt.le
      have hdiv := Nat.div_add_mod q r
      rw [hq_mod] at hdiv
      exact ⟨q / r, by omega⟩
    exact odd_prime_dvd_pred_Q281_mem_R281 hq_Q281 hr_prime hr_ne_2 hr_dvd_q1
  have h_Dr_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_sig : q ∣ sigma (p ^ (r - 1)) := Nat.dvd_of_mem_primeFactors hq
    have hq_mem_N : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd_sig hsig_r_dvd_N, hsig_ne0⟩
    have hq_Q281 : q ∈ Q281 :=
      prime_lt_281_mod_8_mem_Q281 hq_prime (h_smooth q hq_mem_N)
        (qpn_sigma_prime_factor_mod_8 h_qpn hq_mem_N)
    haveI : Fact q.Prime := ⟨hq_prime⟩
    have hrel : q = r ∨ r ∣ q - 1 := by
      by_cases hq_sub : q ∣ p - 1
      · left
        have hp_zmod : (p : ZMod q) = 1 := by
          have h1 : ((p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (p - 1) q).mpr hq_sub
          rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one] at h1
          exact sub_eq_zero.mp h1
        have hsig_zmod : (sigma (p ^ (r - 1)) : ZMod q) = (r : ZMod q) := by
          rw [sigma_pp_eq_geom hp_prime, Nat.sub_add_cancel (by omega : 1 ≤ r)]
          push_cast
          simp [hp_zmod]
        have hsig_zero : (sigma (p ^ (r - 1)) : ZMod q) = 0 :=
          (ZMod.natCast_eq_zero_iff _ q).mpr hq_dvd_sig
        rw [hsig_zmod] at hsig_zero
        have hq_dvd_r : q ∣ r := (ZMod.natCast_eq_zero_iff r q).mp hsig_zero
        exact (hr_prime.eq_one_or_self_of_dvd q hq_dvd_r).resolve_left hq_prime.ne_one
      · right
        have hq_dvd_pow : q ∣ p ^ r - 1 := by
          have hmul := sigma_pp_mul_sub_one' (e := r - 1) hp_prime
          rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hmul
          rw [← hmul]
          exact dvd_mul_of_dvd_left hq_dvd_sig (p - 1)
        have hp_pow_zmod : (p : ZMod q) ^ r = 1 := by
          have h1 : ((p ^ r - 1 : ℕ) : ZMod q) = 0 :=
            (ZMod.natCast_eq_zero_iff (p ^ r - 1) q).mpr hq_dvd_pow
          have hpow1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp_prime.one_lt.le
          rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at h1
          exact sub_eq_zero.mp h1
        have hp_ne_zero : (p : ZMod q) ≠ 0 := by
          intro hz
          rw [hz, zero_pow (by omega : r ≠ 0)] at hp_pow_zmod
          exact zero_ne_one hp_pow_zmod
        have hp_fermat : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne_zero
        set d := orderOf (p : ZMod q)
        have hd_dvd_r : d ∣ r := orderOf_dvd_of_pow_eq_one hp_pow_zmod
        have hd_dvd_q1 : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one hp_fermat
        have hd_ne_one : d ≠ 1 := by
          intro h1
          have hp1 : (p : ZMod q) = 1 := by simpa [d] using orderOf_eq_one_iff.mp h1
          have hsub0 : ((p - 1 : ℕ) : ZMod q) = 0 := by
            rw [Nat.cast_sub hp_prime.one_lt.le, Nat.cast_one, hp1, sub_self]
          exact hq_sub ((ZMod.natCast_eq_zero_iff (p - 1) q).mp hsub0)
        have hd_eq_r : d = r := (hr_prime.eq_one_or_self_of_dvd d hd_dvd_r).resolve_left hd_ne_one
        rwa [← hd_eq_r]
    exact mem_DForR281_of_Q281 hq_Q281 hr_mem_R281 hrel
  exact ⟨hr_prime, hr_ge_3, hr_mem_R281, hsig_r_dvd_N, h_Dr_smooth,
    sigma_pp_factorization_r_le_one hp_prime hr_prime hr_ge_3⟩

/-- Generalized Rankin bucket sum bound for a single odd prime `r ≥ 3`, allowed prime set `D`,
    per-bucket rational exponent `a / b`, cutoff `P_cut`, and prefactor `C_num / C_den`. -/
private lemma rankin_bucket_sum_le_gen {r a b P_cut C_num C_den : ℕ} {D S : Finset ℕ} {ρ : ℕ → ℚ}
    (ha : 1 ≤ a) (hab : a < b) (hP_ge : 3 ≤ P_cut) (hr : 3 ≤ r)
    (hC_num : 0 < C_num) (hC_den : 0 < C_den)
    (hC_spec : C_den ^ b * (P_cut + 1) ^ a ≤ C_num ^ b * (P_cut - 1) ^ b)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_ge : ∀ p ∈ S, P_cut ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ D)
    (hS_cap : ∀ p ∈ S, (sigma (p ^ (r - 1))).factorization r ≤ 1)
    (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1)
    (hρ_spec : ∀ q ∈ D, (1 : ℚ) ≤ (q : ℚ) ^ a * (ρ q) ^ (b * (r - 1))) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤
      ((C_num : ℚ) / (C_den : ℚ)) * ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) := by
  let e : ℕ → ℕ → ℕ := fun p q => (sigma (p ^ (r - 1))).factorization q
  have hterm : ∀ p ∈ S,
      (1 : ℚ) / ((p : ℚ) - 1) ≤ ((C_num : ℚ) / (C_den : ℚ)) * ∏ q ∈ D, (ρ q) ^ (e p q) := by
    intro p hp
    have hp_prime := hS_prime p hp
    have hp_ge := hS_ge p hp
    have hsig_pos : 0 < sigma (p ^ (r - 1)) := by
      rw [sigma_pp_eq_geom hp_prime]
      exact Finset.sum_pos (fun k _ => pow_pos hp_prime.pos k)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hsig_lt : sigma (p ^ (r - 1)) < (p + 1) ^ (r - 1) := by
      rw [sigma_pp_eq_geom hp_prime]
      exact geom_sum_succ_lt_succ_pow hp_prime.one_lt.le (by omega)
    have hsig_eq : sigma (p ^ (r - 1)) = ∏ q ∈ D, q ^ (e p q) :=
      sigma_pp_eq_prod_of_smooth hp_prime (hS_smooth p hp)
    exact inv_pred_le_rankin_prod_gen ha hab hP_ge hp_ge hr hC_num hC_den hC_spec
      hsig_pos hsig_lt hsig_eq hρ0 hρ_spec
  have he_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, (∀ q ∈ D, e p₁ q = e p₂ q) → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only [e] at hEq
    have hs1 := sigma_pp_eq_prod_of_smooth (hS_prime p₁ hp₁) (hS_smooth p₁ hp₁)
    have hs2 := sigma_pp_eq_prod_of_smooth (hS_prime p₂ hp₂) (hS_smooth p₂ hp₂)
    have hsig_eq : sigma (p₁ ^ (r - 1)) = sigma (p₂ ^ (r - 1)) := by
      rw [hs1, hs2]
      exact Finset.prod_congr rfl (fun q hq => by rw [hEq q hq])
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsig_eq (ne_of_lt (sigma_pp_strictMono (hS_prime p₁ hp₁) (hS_prime p₂ hp₂) hr hlt))
    · exact absurd hsig_eq (ne_of_gt (sigma_pp_strictMono (hS_prime p₂ hp₂) (hS_prime p₁ hp₁) hr hgt))
  have hgeom := sum_prod_pow_le_prod_geom_cap_one_of_injOn D r S e he_inj hS_cap ρ hρ0 hρ1
  calc ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1)
      ≤ ∑ p ∈ S, (((C_num : ℚ) / (C_den : ℚ)) * ∏ q ∈ D, (ρ q) ^ (e p q)) := Finset.sum_le_sum hterm
    _ = ((C_num : ℚ) / (C_den : ℚ)) * ∑ p ∈ S, ∏ q ∈ D, (ρ q) ^ (e p q) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((C_num : ℚ) / (C_den : ℚ)) * ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)

private lemma rho_spec_of_nat_pow_gen {q a num d : ℕ}
    (h : 100000 ^ d ≤ q ^ a * num ^ d) :
    (1 : ℚ) ≤ (q : ℚ) ^ a * ((num : ℚ) / 100000) ^ d := by
  rw [div_pow, mul_div_assoc', one_le_div (by positivity : (0 : ℚ) < (100000 : ℚ) ^ d)]
  exact_mod_cast h

private lemma bucket281_r3_no3_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 1048579 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors,
      q ∈ ({19, 43, 67, 73, 97, 139, 163, 193, 211, 241} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 45452 / (10 ^ 6) := by
  let D : Finset ℕ := {19, 43, 67, 73, 97, 139, 163, 193, 211, 241}
  let ρ : ℕ → ℚ := fun q => match q with
    | 19 => 53209 / 100000 | 43 => 44666 / 100000 | 67 => 40617 / 100000
    | 73 => 39877 / 100000 | 97 => 37521 / 100000 | 139 => 34737 / 100000
    | 163 => 33571 / 100000 | 193 => 32378 / 100000 | 211 => 31765 / 100000
    | 241 => 30873 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 3) (a := 3) (b := 7) (P_cut := 1048579)
    (C_num := 363) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 7 * (1048579 + 1) ^ 3 ≤ 363 ^ 7 * (1048579 - 1) ^ 7)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 19 ^ 3 * 53209 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ (42 + 1) ^ 3 * 44666 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 67 ^ 3 * 40617 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 73 ^ 3 * 39877 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 97 ^ 3 * 37521 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 139 ^ 3 * 34737 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 163 ^ 3 * 33571 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 193 ^ 3 * 32378 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 211 ^ 3 * 31765 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 241 ^ 3 * 30873 ^ 14))
  have hnum : ((363 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 3 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 45452 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r3_all_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 1048579 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors,
      q ∈ ({3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 81370 / (10 ^ 6) := by
  let D : Finset ℕ := {3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241}
  let ρ : ℕ → ℚ := fun q => match q with
    | 3 => 79025 / 100000 | 19 => 53209 / 100000 | 43 => 44666 / 100000
    | 67 => 40617 / 100000 | 73 => 39877 / 100000 | 97 => 37521 / 100000
    | 139 => 34737 / 100000 | 163 => 33571 / 100000 | 193 => 32378 / 100000
    | 211 => 31765 / 100000 | 241 => 30873 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 3) (a := 3) (b := 7) (P_cut := 1048579)
    (C_num := 363) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 7 * (1048579 + 1) ^ 3 ≤ 363 ^ 7 * (1048579 - 1) ^ 7)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 3 ^ 3 * 79025 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 19 ^ 3 * 53209 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ (42 + 1) ^ 3 * 44666 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 67 ^ 3 * 40617 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 73 ^ 3 * 39877 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 97 ^ 3 * 37521 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 139 ^ 3 * 34737 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 163 ^ 3 * 33571 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 193 ^ 3 * 32378 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 211 ^ 3 * 31765 ^ 14)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 14 ≤ 241 ^ 3 * 30873 ^ 14))
  have hnum : ((363 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 3 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 81370 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r5_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 1048579 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 4)).primeFactors,
      q ∈ ({11, 41, 131, 211, 241, 251} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 4)).factorization 5 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 123741 / (10 ^ 6) := by
  let D : Finset ℕ := {11, 41, 131, 211, 241, 251}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 81888 / 100000 | 41 => 73384 / 100000 | 131 => 66614 / 100000
    | 211 => 64020 / 100000 | 241 => 63314 / 100000 | 251 => 63100 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 5) (a := 1) (b := 3) (P_cut := 1048579)
    (C_num := 97) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 3 * (1048579 + 1) ^ 1 ≤ 97 ^ 3 * (1048579 - 1) ^ 3)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 12 ≤ 11 ^ 1 * 81888 ^ 12)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 12 ≤ 41 ^ 1 * 73384 ^ 12)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 12 ≤ 131 ^ 1 * 66614 ^ 12)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 12 ≤ 211 ^ 1 * 64020 ^ 12)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 12 ≤ 241 ^ 1 * 63314 ^ 12)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 12 ≤ 251 ^ 1 * 63100 ^ 12))
  have hnum : ((97 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 5 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 123741 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r7_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 6)).primeFactors, q ∈ ({43, 113, 211} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 6)).factorization 7 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 16747 / (10 ^ 6) := by
  let D : Finset ℕ := {43, 113, 211}
  let ρ : ℕ → ℚ := fun q => match q with
    | 43 => 88217 / 100000 | 113 => 85421 / 100000 | 211 => 83662 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 7) (a := 1) (b := 5) (P_cut := 262147)
    (C_num := 47) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (262147 + 1) ^ 1 ≤ 47 ^ 5 * (262147 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 30 ≤ (42 + 1) ^ 1 * 88217 ^ 30)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 30 ≤ 113 ^ 1 * 85421 ^ 30)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 30 ≤ 211 ^ 1 * 83662 ^ 30))
  have hnum : ((47 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 7 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 16747 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r11_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 10)).primeFactors, q ∈ ({11, 67, 89} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 10)).factorization 11 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 13257 / (10 ^ 6) := by
  let D : Finset ℕ := {11, 67, 89}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 95318 / 100000 | 67 => 91935 / 100000 | 89 => 91414 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 11) (a := 1) (b := 5) (P_cut := 262147)
    (C_num := 47) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (262147 + 1) ^ 1 ≤ 47 ^ 5 * (262147 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 50 ≤ 11 ^ 1 * 95318 ^ 50)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 50 ≤ 67 ^ 1 * 91935 ^ 50)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 50 ≤ 89 ^ 1 * 91414 ^ 50))
  have hnum : ((47 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 11 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 13257 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r13_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 12)).primeFactors, q ∈ ({131} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 12)).factorization 13 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 1807 / (10 ^ 6) := by
  let D : Finset ℕ := {131}
  let ρ : ℕ → ℚ := fun q => match q with | 131 => 92197 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 13) (a := 1) (b := 5) (P_cut := 65539)
    (C_num := 141) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (65539 + 1) ^ 1 ≤ 141 ^ 5 * (65539 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 60 ≤ 131 ^ 1 * 92197 ^ 60))
  have hnum : ((141 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 13 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 1807 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r17_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 16)).primeFactors, q ∈ ({17, 137} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 16)).factorization 17 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 4647 / (10 ^ 6) := by
  let D : Finset ℕ := {17, 137}
  let ρ : ℕ → ℚ := fun q => match q with
    | 17 => 96521 / 100000 | 137 => 94036 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 17) (a := 1) (b := 5) (P_cut := 65539)
    (C_num := 141) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (65539 + 1) ^ 1 ≤ 141 ^ 5 * (65539 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 80 ≤ 17 ^ 1 * 96521 ^ 80)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 80 ≤ 137 ^ 1 * 94036 ^ 80))
  have hnum : ((141 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 17 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 4647 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r23_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 22)).primeFactors, q ∈ ({139} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 22)).factorization 23 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 3215 / (10 ^ 6) := by
  let D : Finset ℕ := {139}
  let ρ : ℕ → ℚ := fun q => match q with | 139 => 95614 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 23) (a := 1) (b := 5) (P_cut := 65539)
    (C_num := 141) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (65539 + 1) ^ 1 ≤ 141 ^ 5 * (65539 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 110 ≤ 139 ^ 1 * 95614 ^ 110))
  have hnum : ((141 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 23 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 3215 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r29_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 1048579 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 28)).primeFactors, q ∈ ({59, 233} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 28)).factorization 29 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 14602 / (10 ^ 6) := by
  let D : Finset ℕ := {59, 233}
  let ρ : ℕ → ℚ := fun q => match q with
    | 59 => 97130 / 100000 | 233 => 96182 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 29) (a := 1) (b := 5) (P_cut := 1048579)
    (C_num := 16) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (1048579 + 1) ^ 1 ≤ 16 ^ 5 * (1048579 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 140 ≤ 59 ^ 1 * 97130 ^ 140)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 140 ≤ 233 ^ 1 * 96182 ^ 140))
  have hnum : ((16 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 29 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 14602 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r41_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 40)).primeFactors, q ∈ ({41, 83} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 40)).factorization 41 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 12788 / (10 ^ 6) := by
  let D : Finset ℕ := {41, 83}
  let ρ : ℕ → ℚ := fun q => match q with
    | 41 => 98161 / 100000 | 83 => 97815 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 41) (a := 1) (b := 5) (P_cut := 65539)
    (C_num := 141) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (65539 + 1) ^ 1 ≤ 141 ^ 5 * (65539 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 200 ≤ 41 ^ 1 * 98161 ^ 200)
      · exact rho_spec_of_nat_pow_gen (by decide : 100000 ^ 200 ≤ 83 ^ 1 * 97815 ^ 200))
  have hnum : ((141 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 41 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 12788 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r53_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 52)).primeFactors, q ∈ ({107} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 52)).factorization 53 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 7917 / (10 ^ 6) := by
  let D : Finset ℕ := {107}
  let ρ : ℕ → ℚ := fun q => match q with | 107 => 98219 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 53) (a := 1) (b := 5) (P_cut := 65539)
    (C_num := 141) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (65539 + 1) ^ 1 ≤ 141 ^ 5 * (65539 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      apply rho_spec_of_nat_pow_gen
      rw [show (5 * (53 - 1) : ℕ) = 130 * 2 by rfl, pow_mul, pow_mul]
      decide)
  have hnum : ((141 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 53 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 7917 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r89_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 88)).primeFactors, q ∈ ({89, 179} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 88)).factorization 89 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 7980 / (10 ^ 6) := by
  let D : Finset ℕ := {89, 179}
  let ρ : ℕ → ℚ := fun q => match q with
    | 89 => 98986 / 100000 | 179 => 98828 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 89) (a := 1) (b := 5) (P_cut := 262147)
    (C_num := 47) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (262147 + 1) ^ 1 ≤ 47 ^ 5 * (262147 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_of_nat_pow_gen
        rw [show (5 * (89 - 1) : ℕ) = 110 * 4 by rfl, pow_mul, pow_mul]
        decide
      · apply rho_spec_of_nat_pow_gen
        rw [show (5 * (89 - 1) : ℕ) = 110 * 4 by rfl, pow_mul, pow_mul]
        decide)
  have hnum : ((47 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 89 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 7980 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

private lemma bucket281_r113_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 112)).primeFactors, q ∈ ({113, 227} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 112)).factorization 113 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 9711 / (10 ^ 6) := by
  let D : Finset ℕ := {113, 227}
  let ρ : ℕ → ℚ := fun q => match q with
    | 113 => 99160 / 100000 | 227 => 99036 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_gen (r := 113) (a := 1) (b := 5) (P_cut := 262147)
    (C_num := 47) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (262147 + 1) ^ 1 ≤ 47 ^ 5 * (262147 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_of_nat_pow_gen
        rw [show (5 * (113 - 1) : ℕ) = 140 * 4 by rfl, pow_mul, pow_mul]
        decide
      · apply rho_spec_of_nat_pow_gen
        rw [show (5 * (113 - 1) : ℕ) = 140 * 4 by rfl, pow_mul, pow_mul]
        decide)
  have hnum : ((47 : ℚ) / (10 ^ 6 : ℕ)) *
      ∏ q ∈ D, (if q = 113 then 1 + ρ q else 1 / (1 - ρ q)) ≤ 9711 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

/-- Single-fiber Weierstrass bound: if `∑_{p ∈ S} 1 / (p - 1) ≤ B < 1`, then
    `∏_{p ∈ S} σ(p^(v_p(N))) / p^(v_p(N)) ≤ 1 / (1 - B)`. -/
private lemma fiber_prod_le_inv_weierstrass {N : ℕ} {S : Finset ℕ} {B : ℚ}
    (hS_sub : S ⊆ N.primeFactors)
    (hsum : ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ B) (hB : B < 1) :
    ∏ p ∈ S, ((sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)) ≤
      1 / (1 - B) := by
  have hf_nn : ∀ p ∈ S,
      (0 : ℚ) ≤ (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ) :=
    fun _ _ => by positivity
  have hinv_nn : ∀ p ∈ S, (0 : ℚ) ≤ (1 : ℚ) / ((p : ℚ) - 1) := by
    intro p hp
    have hp_gt1 : (1 : ℚ) < (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (hS_sub hp)).one_lt
    have : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    positivity
  have hstep1 :
      ∏ p ∈ S, ((sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)) ≤
        ∏ p ∈ S, (1 + (1 : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_le_prod hf_nn
    intro p hp
    exact sigma_pp_div_le_one_add_inv_pred' (Nat.prime_of_mem_primeFactors (hS_sub hp))
  have hweier := prod_one_plus_le_inv S (fun p => (1 : ℚ) / ((p : ℚ) - 1)) hinv_nn (by linarith)
  have hden_pos : (0 : ℚ) < 1 - B := by linarith
  have hinv_le : 1 / (1 - ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1)) ≤ 1 / (1 - B) :=
    div_le_div_of_nonneg_left one_pos.le hden_pos (by linarith)
  exact le_trans hstep1 (le_trans hweier hinv_le)

/-- Per-fiber Weierstrass product bound over all 12 buckets `r ∈ R281` for a tail set `T ⊆ N.primeFactors`
    whose elements satisfy `P_cut_281 (rOf p) ≤ p`. -/
private lemma tail_prod_weierstrass_281_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 281)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p) :
    let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
    (3 ∣ N → ∏ p ∈ T, fAb p ≤ 1313 / 1000) ∧
    (¬ (3 ∣ N) → ∏ p ∈ T, fAb p ≤ 1364 / 1000) := by
  intro fAb
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  let RFin : Finset ℕ := {3, 5, 7, 11, 13, 17, 23, 29, 41, 53, 89, 113}
  have hmaps : ∀ p ∈ T, rOf p ∈ RFin := by
    intro p hp
    have hr_mem : rOf p ∈ R281 := (prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp)).2.2.1
    simp only [R281, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    simp only [RFin, Finset.mem_insert, Finset.mem_singleton]
    exact hr_mem
  have hfiber :
      ∏ p ∈ T, fAb p = ∏ r ∈ RFin, ∏ p ∈ T.filter (fun p => rOf p = r), fAb p :=
    (Finset.prod_fiberwise_of_maps_to hmaps _).symm
  have hprime_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), p.Prime :=
    fun _ p hp => Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1)
  have hsub_f : ∀ r, T.filter (fun p => rOf p = r) ⊆ N.primeFactors :=
    fun _ p hp => hT_sub (Finset.mem_filter.mp hp).1
  have hge_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), P_cut_281 r ≤ p := by
    intro r p hp
    have hp' := Finset.mem_filter.mp hp
    simpa [rOf, hp'.2] using hT_ge p hp'.1
  have hcap_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
    intro r p hp
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.2
  have hsmooth_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r := by
    intro r p hp
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.1
  have hsum_5 : ∑ p ∈ T.filter (fun p => rOf p = 5), (1 : ℚ) / ((p : ℚ) - 1) ≤ 123741 / (10 ^ 6) :=
    bucket281_r5_le (hprime_f 5) (hge_f 5)
      (fun p hp q hq => by
        have hmem := hsmooth_f 5 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 5)
  have hsum_7 : ∑ p ∈ T.filter (fun p => rOf p = 7), (1 : ℚ) / ((p : ℚ) - 1) ≤ 16747 / (10 ^ 6) :=
    bucket281_r7_le (hprime_f 7) (hge_f 7)
      (fun p hp q hq => by
        have hmem := hsmooth_f 7 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 7)
  have hsum_11 : ∑ p ∈ T.filter (fun p => rOf p = 11), (1 : ℚ) / ((p : ℚ) - 1) ≤ 13257 / (10 ^ 6) :=
    bucket281_r11_le (hprime_f 11) (hge_f 11)
      (fun p hp q hq => by
        have hmem := hsmooth_f 11 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 11)
  have hsum_13 : ∑ p ∈ T.filter (fun p => rOf p = 13), (1 : ℚ) / ((p : ℚ) - 1) ≤ 1807 / (10 ^ 6) :=
    bucket281_r13_le (hprime_f 13) (hge_f 13)
      (fun p hp q hq => by
        have hmem := hsmooth_f 13 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]; exact hmem)
      (hcap_f 13)
  have hsum_17 : ∑ p ∈ T.filter (fun p => rOf p = 17), (1 : ℚ) / ((p : ℚ) - 1) ≤ 4647 / (10 ^ 6) :=
    bucket281_r17_le (hprime_f 17) (hge_f 17)
      (fun p hp q hq => by
        have hmem := hsmooth_f 17 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 17)
  have hsum_23 : ∑ p ∈ T.filter (fun p => rOf p = 23), (1 : ℚ) / ((p : ℚ) - 1) ≤ 3215 / (10 ^ 6) :=
    bucket281_r23_le (hprime_f 23) (hge_f 23)
      (fun p hp q hq => by
        have hmem := hsmooth_f 23 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]; exact hmem)
      (hcap_f 23)
  have hsum_29 : ∑ p ∈ T.filter (fun p => rOf p = 29), (1 : ℚ) / ((p : ℚ) - 1) ≤ 14602 / (10 ^ 6) :=
    bucket281_r29_le (hprime_f 29) (hge_f 29)
      (fun p hp q hq => by
        have hmem := hsmooth_f 29 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 29)
  have hsum_41 : ∑ p ∈ T.filter (fun p => rOf p = 41), (1 : ℚ) / ((p : ℚ) - 1) ≤ 12788 / (10 ^ 6) :=
    bucket281_r41_le (hprime_f 41) (hge_f 41)
      (fun p hp q hq => by
        have hmem := hsmooth_f 41 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 41)
  have hsum_53 : ∑ p ∈ T.filter (fun p => rOf p = 53), (1 : ℚ) / ((p : ℚ) - 1) ≤ 7917 / (10 ^ 6) :=
    bucket281_r53_le (hprime_f 53) (hge_f 53)
      (fun p hp q hq => by
        have hmem := hsmooth_f 53 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]; exact hmem)
      (hcap_f 53)
  have hsum_89 : ∑ p ∈ T.filter (fun p => rOf p = 89), (1 : ℚ) / ((p : ℚ) - 1) ≤ 7980 / (10 ^ 6) :=
    bucket281_r89_le (hprime_f 89) (hge_f 89)
      (fun p hp q hq => by
        have hmem := hsmooth_f 89 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 89)
  have hsum_113 : ∑ p ∈ T.filter (fun p => rOf p = 113), (1 : ℚ) / ((p : ℚ) - 1) ≤ 9711 / (10 ^ 6) :=
    bucket281_r113_le (hprime_f 113) (hge_f 113)
      (fun p hp q hq => by
        have hmem := hsmooth_f 113 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 113)
  let B_rest : ℕ → ℚ := fun r => match r with
    | 5 => 123741 / (10 ^ 6) | 7 => 16747 / (10 ^ 6) | 11 => 13257 / (10 ^ 6)
    | 13 => 1807 / (10 ^ 6) | 17 => 4647 / (10 ^ 6) | 23 => 3215 / (10 ^ 6)
    | 29 => 14602 / (10 ^ 6) | 41 => 12788 / (10 ^ 6) | 53 => 7917 / (10 ^ 6)
    | 89 => 7980 / (10 ^ 6) | 113 => 9711 / (10 ^ 6) | _ => 0
  have hprod_nn : ∀ r, (0 : ℚ) ≤ ∏ p ∈ T.filter (fun p => rOf p = r), fAb p :=
    fun _ => Finset.prod_nonneg (fun _ _ => by dsimp only [fAb]; positivity)
  constructor
  · intro h3_dvd
    have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
      fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
    have hsum_3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 45452 / (10 ^ 6) :=
      bucket281_r3_no3_le (hprime_f 3) (hge_f 3)
        (fun p hp q hq => by
          have hp' := Finset.mem_filter.mp hp
          have hred := prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp'.1)
          have hmem := hsmooth_f 3 p hp q hq
          have hq_ne_3 : q ≠ 3 := by
            rintro rfl
            have h3_dvd_p : 3 ∣ sigma (p ^ 2) := Nat.dvd_of_mem_primeFactors hq
            have hsig_dvd : sigma (p ^ 2) ∣ sigma N := by simpa [rOf, hp'.2] using hred.2.2.2.1
            exact h3_ndvd_sig (dvd_trans h3_dvd_p hsig_dvd)
          simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hmem with rfl | hrest
          · exact False.elim (hq_ne_3 rfl)
          · exact hrest)
        (hcap_f 3)
    let B : ℕ → ℚ := fun r => if r = 3 then 45452 / (10 ^ 6) else B_rest r
    have hstep : ∏ p ∈ T, fAb p ≤ ∏ r ∈ RFin, (1 / (1 - B r)) := by
      rw [hfiber]
      apply Finset.prod_le_prod (fun r _ => hprod_nn r)
      intro r hr
      fin_cases hr
      · exact fiber_prod_le_inv_weierstrass (hsub_f 3) hsum_3 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 5) hsum_5 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 7) hsum_7 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 11) hsum_11 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 13) hsum_13 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 17) hsum_17 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 23) hsum_23 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 29) hsum_29 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 41) hsum_41 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 53) hsum_53 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 89) hsum_89 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 113) hsum_113 (by norm_num [B, B_rest])
    have hnum : ∏ r ∈ RFin, (1 / (1 - B r)) ≤ 1313 / 1000 := by norm_num [RFin, B, B_rest]
    exact le_trans hstep hnum
  · intro _
    have hsum_3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 81370 / (10 ^ 6) :=
      bucket281_r3_all_le (hprime_f 3) (hge_f 3)
        (fun p hp q hq => by
          have hmem := hsmooth_f 3 p hp q hq
          simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
        (hcap_f 3)
    let B : ℕ → ℚ := fun r => if r = 3 then 81370 / (10 ^ 6) else B_rest r
    have hstep : ∏ p ∈ T, fAb p ≤ ∏ r ∈ RFin, (1 / (1 - B r)) := by
      rw [hfiber]
      apply Finset.prod_le_prod (fun r _ => hprod_nn r)
      intro r hr
      fin_cases hr
      · exact fiber_prod_le_inv_weierstrass (hsub_f 3) hsum_3 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 5) hsum_5 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 7) hsum_7 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 11) hsum_11 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 13) hsum_13 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 17) hsum_17 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 23) hsum_23 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 29) hsum_29 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 41) hsum_41 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 53) hsum_53 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 89) hsum_89 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 113) hsum_113 (by norm_num [B, B_rest])
    have hnum : ∏ r ∈ RFin, (1 / (1 - B r)) ≤ 1364 / 1000 := by norm_num [RFin, B, B_rest]
    exact le_trans hstep hnum

/-- Parameterized 280-smoothness exclusion given the per-bucket small-prime classification
    below `P_cut_281 r`. -/
theorem qpn_sigma_not_280_smooth_of_small_primes
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < P_cut_281 r → r ∈ R281 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 281) := by
  intro h_smooth
  have hN_ne0 : N ≠ 0 := h_qpn.1.ne'
  have hN_pos_q : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
  have habund_gt2 : (2 : ℚ) < abundancy_index N := by
    have htarget : abundancy_index N = 2 + 1 / (N : ℚ) := by
      unfold abundancy_index
      rw [h_qpn.2]
      push_cast
      have hne : (N : ℚ) ≠ 0 := ne_of_gt hN_pos_q
      field_simp
    rw [htarget]
    have hinv : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hN_pos_q
    linarith
  let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
  have hfAb_nn : ∀ p, (0 : ℚ) ≤ fAb p := fun p => by dsimp only [fAb]; positivity
  by_cases h3_dvd : 3 ∣ N
  · have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
      fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
    have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hN_ne0⟩
    set T := N.primeFactors.erase 3
    have hT_sub : T ⊆ N.primeFactors := Finset.erase_subset 3 N.primeFactors
    have hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p := by
      intro p hp
      have hp_ne_3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_ge_3 : 3 ≤ p := by
        have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
        have hp_ne_2 : p ≠ 2 := by
          rintro rfl
          obtain ⟨k, hk⟩ := h_odd_N
          obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp_mem
          omega
        have := hp_prime.two_le
        omega
      by_contra hlt
      push Not at hlt
      have hred := prime_minFac_reduction_281 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, hr3⟩ | ⟨rfl, _⟩
      · have hsig_dvd : sigma (7 ^ 2) ∣ sigma N := by simpa [hr3] using hred.2.2.2.1
        have h3_dvd_57 : 3 ∣ sigma (7 ^ 2) := by
          rw [sigma_pp_eq_geom (by decide : Nat.Prime 7)]
          decide
        exact h3_ndvd_sig (dvd_trans h3_dvd_57 hsig_dvd)
      · exact hp_ne_3 rfl
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 1313 / 1000 :=
      (tail_prod_weierstrass_281_le h_qpn h_smooth T hT_sub hT_ge).1 h3_dvd
    have hf3_le : fAb 3 ≤ 3 / 2 := by
      have h := sigma_pp_div_le_one_add_inv_pred' (e := N.factorization 3) Nat.prime_three
      dsimp only [fAb]
      linarith
    have habund_le : abundancy_index N ≤ 197 / 100 := by
      rw [abundancy_index_eq_prod_primeFactors' hN_ne0, ← Finset.mul_prod_erase _ fAb h3_mem]
      have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
      calc fAb 3 * ∏ p ∈ T, fAb p
          ≤ (3 / 2 : ℚ) * (1313 / 1000) := mul_le_mul hf3_le hprod_T_le hT_nn (by norm_num)
        _ ≤ 197 / 100 := by norm_num
    linarith
  · set T := N.primeFactors.erase 7
    have hT_sub : T ⊆ N.primeFactors := Finset.erase_subset 7 N.primeFactors
    have hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p := by
      intro p hp
      have hp_ne_7 : p ≠ 7 := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_ge_3 : 3 ≤ p := by
        have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
        have hp_ne_2 : p ≠ 2 := by
          rintro rfl
          obtain ⟨k, hk⟩ := h_odd_N
          obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp_mem
          omega
        have := hp_prime.two_le
        omega
      by_contra hlt
      push Not at hlt
      have hred := prime_minFac_reduction_281 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hp_ne_7 rfl
      · exact h3_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 1364 / 1000 :=
      (tail_prod_weierstrass_281_le h_qpn h_smooth T hT_sub hT_ge).2 h3_dvd
    have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
    have habund_le : abundancy_index N ≤ 160 / 100 := by
      rw [abundancy_index_eq_prod_primeFactors' hN_ne0]
      by_cases h7 : 7 ∈ N.primeFactors
      · rw [← Finset.mul_prod_erase _ fAb h7]
        have hf7_le : fAb 7 ≤ 7 / 6 := by
          have h := sigma_pp_div_le_one_add_inv_pred' (e := N.factorization 7)
            (by decide : Nat.Prime 7)
          dsimp only [fAb]
          linarith
        calc fAb 7 * ∏ p ∈ T, fAb p
            ≤ (7 / 6 : ℚ) * (1364 / 1000) := mul_le_mul hf7_le hprod_T_le hT_nn (by norm_num)
          _ ≤ 160 / 100 := by norm_num
      · have hTeq : T = N.primeFactors := Finset.erase_eq_of_notMem h7
        rw [← hTeq]
        calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
          _ ≤ (7 / 6 : ℚ) * (1364 / 1000) := mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
          _ ≤ 160 / 100 := by norm_num
    linarith

end UALBF.QPN.SmoothnessBound
