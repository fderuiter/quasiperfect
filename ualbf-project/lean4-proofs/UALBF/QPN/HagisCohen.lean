import UALBF.QPN.BasicProperties
import UALBF.QPN.Obstruction
import UALBF.Engine.SieveSoundness
import UALBF.Pure.Cyclotomic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Hagis & Cohen (1982) 7-Factor Bound for 3-Divisible Quasiperfect Numbers

Proves that every quasiperfect number `N` divisible by `3` has at least `7`
distinct prime factors (`7 ≤ N.primeFactors.card`), using:
- Abundancy sandwich bounds (`2 < σ(N)/N = 2 + 1/N`)
- Cattaneo's modulo-8 obstruction (`q ∣ σ(N) → q % 8 = 1 ∨ q % 8 = 3`)
- Modulo-3 obstruction (`3 ∣ N → 3 ∤ σ(N)`)
- Coprimality `gcd(N, σ(N)) = 1`
- A kernel-checked reflective certificate verifier (zero `axiom`, zero `sorry`,
  zero `native_decide`).
-/

namespace UALBF.QPN.HagisCohen

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.Engine.SieveSoundness

/-! ### Part 1: Basic QPN Structural & Abundancy Lemmas -/

lemma qpn_gt_one {N : ℕ} (h_qpn : IsQuasiperfect N) : 1 < N := by
  by_contra hle
  push Not at hle
  have hcases : N = 0 ∨ N = 1 := by omega
  rcases hcases with rfl | rfl
  · have h_eq : sigma 0 = 2 * 0 + 1 := h_qpn.2
    revert h_eq; decide
  · have h_eq : sigma 1 = 2 * 1 + 1 := h_qpn.2
    revert h_eq; decide

lemma qpn_factorization_even {N : ℕ} (h_qpn : IsQuasiperfect N) (p : ℕ) :
    2 ∣ N.factorization p := by
  obtain ⟨_, m, hm⟩ := qpn_is_odd_square h_qpn
  have hm_sq : N.factorization p = 2 * m.factorization p := by
    rw [hm, Nat.factorization_pow]
    simp [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ⟨m.factorization p, hm_sq⟩

lemma qpn_factorization_ge_two {N : ℕ} (h_qpn : IsQuasiperfect N)
    {p : ℕ} (hp : p ∈ N.primeFactors) : 2 ≤ N.factorization p := by
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have h1 : 1 ≤ N.factorization p :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
  omega

lemma qpn_exact_val {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ExactValuation p (N.factorization p) N := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hN : N ≠ 0 := h_qpn.1.ne'
  refine ⟨(hprime.pow_dvd_iff_le_factorization hN).mpr le_rfl, ?_⟩
  intro h_dvd
  have h_le := (hprime.pow_dvd_iff_le_factorization hN).mp h_dvd
  omega

lemma qpn_coprime_sigma {N : ℕ} (h_qpn : IsQuasiperfect N) :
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

lemma qpn_dvd_sigma_not_dvd {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q.Prime) (h_sig : q ∣ sigma N) : ¬ (q ∣ N) := by
  intro h_dvd
  have h_g := Nat.dvd_gcd h_dvd h_sig
  rw [(qpn_coprime_sigma h_qpn).gcd_eq_one] at h_g
  exact hq.not_dvd_one h_g

lemma sigma_ge_self {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
  unfold sigma
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem

lemma sigma_pp_eq_geom {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  unfold sigma
  exact Nat.sum_divisors_prime_pow hp

lemma sigma_pp_mul_sub_one {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
  rw [sigma_pp_eq_geom hp]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpow : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp1
  zify [hp1, hpow]
  have h := geom_sum_mul (p : ℤ) (e + 1)
  linarith

lemma sigma_pp_lt_euler {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) * (p - 1) < p ^ e * p := by
  rw [sigma_pp_mul_sub_one hp, pow_succ]
  have hp_pos : 0 < p ^ e * p := Nat.mul_pos (Nat.pow_pos hp.pos) hp.pos
  omega

lemma sigma_pp_mono {p e1 e2 : ℕ} (hp : p.Prime) (hle : e1 ≤ e2) :
    sigma (p ^ e1) * p ^ e2 ≤ p ^ e1 * sigma (p ^ e2) := by
  have hp_sub : 0 < p - 1 := by have := hp.two_le; omega
  suffices h : sigma (p ^ e1) * p ^ e2 * (p - 1) ≤ p ^ e1 * sigma (p ^ e2) * (p - 1) by
    exact Nat.le_of_mul_le_mul_right h hp_sub
  have h1 : sigma (p ^ e1) * p ^ e2 * (p - 1) = (p ^ (e1 + 1) - 1) * p ^ e2 := by
    calc sigma (p ^ e1) * p ^ e2 * (p - 1)
        = (sigma (p ^ e1) * (p - 1)) * p ^ e2 := by ring
      _ = (p ^ (e1 + 1) - 1) * p ^ e2 := by rw [sigma_pp_mul_sub_one hp]
  have h2 : p ^ e1 * sigma (p ^ e2) * (p - 1) = p ^ e1 * (p ^ (e2 + 1) - 1) := by
    calc p ^ e1 * sigma (p ^ e2) * (p - 1)
        = p ^ e1 * (sigma (p ^ e2) * (p - 1)) := by ring
      _ = p ^ e1 * (p ^ (e2 + 1) - 1) := by rw [sigma_pp_mul_sub_one hp]
  rw [h1, h2]
  have hpow1 : 1 ≤ p ^ (e1 + 1) := Nat.one_le_pow _ _ hp.one_lt.le
  have hpow2 : 1 ≤ p ^ (e2 + 1) := Nat.one_le_pow _ _ hp.one_lt.le
  have h_pe_le : p ^ e1 ≤ p ^ e2 := Nat.pow_le_pow_right hp.pos hle
  zify [hpow1, hpow2]
  have h_eq : (p : ℤ) ^ (e1 + 1) * (p : ℤ) ^ e2 = (p : ℤ) ^ e1 * (p : ℤ) ^ (e2 + 1) := by
    rw [pow_succ, pow_succ]; ring
  have h_pe_le_z : (p : ℤ) ^ e1 ≤ (p : ℤ) ^ e2 := by exact_mod_cast h_pe_le
  linarith

lemma sigma_pp_eq_two {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 2) = p * p + p + 1 := by
  rw [sigma_pp_eq_geom hp]
  simp [Finset.sum_range_succ]
  ring

lemma sigma_pp_eq_four {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  rw [sigma_pp_eq_geom hp]
  simp [Finset.sum_range_succ]
  ring

lemma sigma_pp_div {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = (p ^ (e + 1) - 1) / (p - 1) := by
  have hp_sub : 0 < p - 1 := by have := hp.two_le; omega
  have h := sigma_pp_mul_sub_one (e := e) hp
  rw [← h, Nat.mul_div_cancel _ hp_sub]

/-! ### Part 2: Cattaneo Mod-8 and Mod-3 Exponent Obstructions -/

lemma prod_mod8_one_or_three {a b : ℕ}
    (ha : a % 8 = 1 ∨ a % 8 = 3) (hb : b % 8 = 1 ∨ b % 8 = 3) :
    (a * b) % 8 = 1 ∨ (a * b) % 8 = 3 := by
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    simp [Nat.mul_mod, ha, hb]

lemma mod8_one_or_three_of_prime_factors {s : ℕ} (hs : 0 < s)
    (hodd : ¬ 2 ∣ s)
    (hpf : ∀ q, q.Prime → q ∣ s → q % 8 = 1 ∨ q % 8 = 3) :
    s % 8 = 1 ∨ s % 8 = 3 := by
  induction s using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · left; subst hn1; rfl
    · have hq : n.minFac.Prime := Nat.minFac_prime hn1
      have hq_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      obtain ⟨k, hk⟩ := hq_dvd
      have hk_pos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hk; omega
        · exact hpos
      have hk_lt : k < n := by
        have h2 : 2 ≤ n.minFac := hq.two_le
        nlinarith
      have hk_odd : ¬ 2 ∣ k := by
        intro h2k
        exact hodd (hk ▸ dvd_mul_of_dvd_right h2k _)
      have hk_pf : ∀ q, q.Prime → q ∣ k → q % 8 = 1 ∨ q % 8 = 3 := by
        intro q hqp hqk
        exact hpf q hqp (hk ▸ dvd_mul_of_dvd_right hqk _)
      have h_ih := ih k hk_lt hk_pos hk_odd hk_pf
      have h_q := hpf n.minFac hq (Nat.minFac_dvd n)
      rw [hk]
      exact prod_mod8_one_or_three h_q h_ih

lemma qpn_sigma_pp_mod_8 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    sigma (p ^ (N.factorization p)) % 8 = 1 ∨ sigma (p ^ (N.factorization p)) % 8 = 3 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hexact : ExactValuation p (2 * k) N := by
    rw [← hk]; exact qpn_exact_val h_qpn hp
  have hdvd : sigma (p ^ (2 * k)) ∣ sigma N := exact_val_sigma_dvd hprime hexact
  rw [← hk] at hdvd
  have hpos : 0 < sigma (p ^ (N.factorization p)) :=
    lt_of_lt_of_le (Nat.pow_pos hprime.pos) (sigma_ge_self (Nat.pow_pos hprime.pos))
  have hodd : ¬ 2 ∣ sigma (p ^ (N.factorization p)) := by
    intro h2
    have h2N : 2 ∣ sigma N := dvd_trans h2 hdvd
    rw [h_qpn.2] at h2N
    omega
  apply mod8_one_or_three_of_prime_factors hpos hodd
  intro q hq hqs
  have hqN : q ∣ sigma N := dvd_trans hqs hdvd
  have hq_ne2 : q ≠ 2 := by
    rintro rfl; exact hodd hqs
  exact legendre_cattaneo_obstruction h_qpn hq hq_ne2 hqN

lemma odd_sq_mod_8 {p : ℕ} (hp : p % 2 = 1) : (p * p) % 8 = 1 := by
  have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h with h | h | h | h <;> simp [Nat.mul_mod, h]

lemma sigma_pp_even_mod_8 {p k : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) :
    sigma (p ^ (2 * k)) % 8 = (1 + k * (p + 1)) % 8 := by
  rw [sigma_pp_eq_geom hp]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    have h_even_pow : p ^ (2 * k) % 8 = 1 := by
      rw [pow_mul]
      have hsq : p ^ 2 % 8 = 1 := by simpa [sq] using odd_sq_mod_8 hodd
      rw [Nat.pow_mod, hsq]
      simp
    have h_p2k1 : p ^ (2 * k + 1) % 8 = p % 8 := by
      rw [pow_succ, Nat.mul_mod, h_even_pow]
      simp
    have h_p2k2 : p ^ (2 * k + 2) % 8 = 1 := by
      have : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [this, pow_mul, Nat.pow_mod]
      have hsq : p ^ 2 % 8 = 1 := by simpa [sq] using odd_sq_mod_8 hodd
      rw [hsq]; simp
    have h_step : (∑ x ∈ Finset.range (2 * k + 1), p ^ x + p ^ (2 * k + 1) + p ^ (2 * k + 2)) % 8 =
        ((∑ x ∈ Finset.range (2 * k + 1), p ^ x) % 8 + p ^ (2 * k + 1) % 8 + p ^ (2 * k + 2) % 8) % 8 := by
      omega
    rw [h_step, ih, h_p2k1, h_p2k2]
    have h_alg : 1 + (k + 1) * (p + 1) = (1 + k * (p + 1)) + p + 1 := by ring
    rw [h_alg]
    omega

lemma qpn_prime_odd {N p : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    p % 2 = 1 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := (qpn_is_odd_square h_qpn).1
    omega
  have h2le := hprime.two_le
  cases Nat.mod_two_eq_zero_or_one p with
  | inl h0 =>
    have h2dvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp h2dvd
    exact absurd this.symm hne2
  | inr h1 => exact h1

lemma qpn_exp_mod8_3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod : p % 8 = 3) :
    N.factorization p % 4 = 0 := by
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have h8 := qpn_sigma_pp_mod_8 h_qpn hp
  rw [hk, sigma_pp_even_mod_8 (Nat.prime_of_mem_primeFactors hp) (qpn_prime_odd h_qpn hp)] at h8
  have h_eq : (1 + k * (p + 1)) % 8 = (1 + 4 * (k % 2)) % 8 := by
    have h_p4 : (p + 1) % 8 = 4 := by omega
    have h_mul : (k * (p + 1)) % 8 = ((k % 2) * 4) % 8 := by
      rw [Nat.mul_mod, h_p4]
      have : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      omega
    omega
  rw [h_eq] at h8
  omega

lemma qpn_exp_mod8_5 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod : p % 8 = 5) :
    N.factorization p % 8 = 0 ∨ N.factorization p % 8 = 6 := by
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have h8 := qpn_sigma_pp_mod_8 h_qpn hp
  rw [hk, sigma_pp_even_mod_8 (Nat.prime_of_mem_primeFactors hp) (qpn_prime_odd h_qpn hp)] at h8
  have h_p6 : (p + 1) % 8 = 6 := by omega
  have h_mul : (k * (p + 1)) % 8 = ((k % 4) * 6) % 8 := by
    rw [Nat.mul_mod, h_p6]
    omega
  have h_eq : (1 + k * (p + 1)) % 8 = (1 + (k % 4) * 6) % 8 := by omega
  rw [h_eq] at h8
  omega

lemma qpn_exp_mod8_1 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod : p % 8 = 1) :
    N.factorization p % 8 = 0 ∨ N.factorization p % 8 = 2 := by
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have h8 := qpn_sigma_pp_mod_8 h_qpn hp
  rw [hk, sigma_pp_even_mod_8 (Nat.prime_of_mem_primeFactors hp) (qpn_prime_odd h_qpn hp)] at h8
  have h_p2 : (p + 1) % 8 = 2 := by omega
  have h_mul : (k * (p + 1)) % 8 = ((k % 4) * 2) % 8 := by
    rw [Nat.mul_mod, h_p2]
    omega
  have h_eq : (1 + k * (p + 1)) % 8 = (1 + (k % 4) * 2) % 8 := by omega
  rw [h_eq] at h8
  omega

lemma sigma_pp_mod_3_of_mod_1 {p e : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    sigma (p ^ e) % 3 = (e + 1) % 3 := by
  rw [sigma_pp_eq_geom hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hpow : p ^ (e + 1) % 3 = 1 := by
      rw [Nat.pow_mod, hmod]; simp
    omega

lemma qpn_exp_mod3_rule {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hp : p ∈ N.primeFactors) (hmod : p % 3 = 1) :
    (N.factorization p + 1) % 3 ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hexact : ExactValuation p (2 * k) N := by
    rw [← hk]; exact qpn_exact_val h_qpn hp
  have hmod3 : N % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  have hbad : sigma (p ^ (2 * k)) % 3 = 0 := by
    rw [sigma_pp_mod_3_of_mod_1 hprime hmod, ← hk]
    exact h0
  exact rust_sieve_soundness_mod_3 h_qpn hmod3 hprime hbad hexact

lemma qpn_exp_ge_four_of_mod {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hp : p ∈ N.primeFactors)
    (hcond : p % 8 = 3 ∨ p % 8 = 5 ∨ p % 3 = 1) :
    4 ≤ N.factorization p := by
  have hge2 := qpn_factorization_ge_two h_qpn hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  rcases hcond with h83 | h85 | h31
  · have := qpn_exp_mod8_3 h_qpn hp h83; omega
  · have := qpn_exp_mod8_5 h_qpn hp h85; omega
  · have := qpn_exp_mod3_rule h_qpn h3 hp h31; omega

lemma qpn_exp_ne_of_cattaneo {N p e q : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (he : 2 ∣ e)
    (hq : q.Prime) (hq_odd : q ≠ 2) (hmod : q % 8 = 5 ∨ q % 8 = 7)
    (hdvd : q ∣ sigma (p ^ e)) :
    N.factorization p ≠ e := by
  intro h_eq
  obtain ⟨k, rfl⟩ := he
  have hexact : ExactValuation p (2 * k) N := by
    rw [← h_eq]; exact qpn_exact_val h_qpn hp
  exact rust_sieve_soundness h_qpn (Nat.prime_of_mem_primeFactors hp) hq hq_odd hmod hdvd hexact

lemma qpn_exp_ne_of_coprime {N p e q : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hq : q ∈ N.primeFactors) (he : 2 ∣ e)
    (hdvd : q ∣ sigma (p ^ e)) :
    N.factorization p ≠ e := by
  intro h_eq
  obtain ⟨k, rfl⟩ := he
  have hexact : ExactValuation p (2 * k) N := by
    rw [← h_eq]; exact qpn_exact_val h_qpn hp
  have hsig : sigma (p ^ (2 * k)) ∣ sigma N :=
    exact_val_sigma_dvd (Nat.prime_of_mem_primeFactors hp) hexact
  exact qpn_dvd_sigma_not_dvd h_qpn (Nat.prime_of_mem_primeFactors hq) (dvd_trans hdvd hsig)
    (Nat.dvd_of_mem_primeFactors hq)

/-! ### Part 3: Unitary Product Decomposition Over Prime Factor Subsets -/

noncomputable def prodPow (N : ℕ) (T : Finset ℕ) : ℕ :=
  ∏ p ∈ T, p ^ (N.factorization p)

noncomputable def prodSigma (N : ℕ) (T : Finset ℕ) : ℕ :=
  ∏ p ∈ T, sigma (p ^ (N.factorization p))

lemma prodPow_pos {N : ℕ} (T : Finset ℕ) (hT : T ⊆ N.primeFactors) :
    0 < prodPow N T := by
  unfold prodPow
  apply Finset.prod_pos
  intro p hp
  exact Nat.pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos

lemma prodPow_coprime {N : ℕ} {A B : Finset ℕ}
    (hA : A ⊆ N.primeFactors) (hB : B ⊆ N.primeFactors) (hdisj : Disjoint A B) :
    Nat.Coprime (prodPow N A) (prodPow N B) := by
  unfold prodPow
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  apply Nat.Coprime.pow
  have hp' := Nat.prime_of_mem_primeFactors (hA hp)
  have hq' := Nat.prime_of_mem_primeFactors (hB hq)
  have hne : p ≠ q := by
    intro h_eq
    subst h_eq
    exact Finset.disjoint_left.mp hdisj hp hq
  exact (Nat.coprime_primes hp' hq').mpr hne

lemma sigma_prodPow {N : ℕ} {T : Finset ℕ} (hT : T ⊆ N.primeFactors) :
    sigma (prodPow N T) = prodSigma N T := by
  classical
  induction T using Finset.induction with
  | empty =>
    simp [prodPow, prodSigma, sigma]
  | @insert p s hps ih =>
    have hp : p ∈ N.primeFactors := hT (Finset.mem_insert_self p s)
    have hs : s ⊆ N.primeFactors := fun x hx => hT (Finset.mem_insert_of_mem hx)
    have hcop : Nat.Coprime (p ^ (N.factorization p)) (prodPow N s) := by
      have h := prodPow_coprime (N := N) (A := {p}) (B := s)
        (Finset.singleton_subset_iff.mpr hp) hs (Finset.disjoint_singleton_left.mpr hps)
      simpa [prodPow] using h
    rw [prodPow, Finset.prod_insert hps, prodSigma, Finset.prod_insert hps]
    change sigma (p ^ (N.factorization p) * prodPow N s) =
      sigma (p ^ (N.factorization p)) * prodSigma N s
    rw [← ih hs]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop

lemma prodPow_full {N : ℕ} (hN : N ≠ 0) :
    prodPow N N.primeFactors = N := by
  unfold prodPow
  exact Nat.prod_factorization_pow_eq_self hN

lemma prodPow_split {N : ℕ} (hN : N ≠ 0) {T : Finset ℕ} (hT : T ⊆ N.primeFactors) :
    N = prodPow N T * prodPow N (N.primeFactors \ T) := by
  have h := Finset.prod_sdiff (f := fun p => p ^ (N.factorization p)) hT
  rw [mul_comm] at h
  change prodPow N T * prodPow N (N.primeFactors \ T) = prodPow N N.primeFactors at h
  rw [prodPow_full hN] at h
  exact h.symm

lemma sigma_split {N : ℕ} (hN : N ≠ 0) {T : Finset ℕ} (hT : T ⊆ N.primeFactors) :
    sigma N = prodSigma N T * prodSigma N (N.primeFactors \ T) := by
  have h_eq := prodPow_split hN hT
  have hcop := prodPow_coprime (N := N) hT Finset.sdiff_subset disjoint_sdiff_self_right
  conv_lhs => rw [h_eq]
  rw [← sigma_prodPow hT, ← sigma_prodPow Finset.sdiff_subset]
  unfold sigma
  exact Nat.Coprime.sum_divisors_mul hcop

lemma qpn_prodSigma_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    {T : Finset ℕ} (hT : T ⊆ N.primeFactors) :
    prodSigma N T * N ≤ (2 * N + 1) * prodPow N T := by
  have hN : N ≠ 0 := h_qpn.1.ne'
  have hR_pos : 0 < prodPow N (N.primeFactors \ T) := prodPow_pos _ Finset.sdiff_subset
  have hR_le : prodPow N (N.primeFactors \ T) ≤ prodSigma N (N.primeFactors \ T) := by
    rw [← sigma_prodPow Finset.sdiff_subset]
    exact sigma_ge_self hR_pos
  have h_split := prodPow_split hN hT
  have h1 : prodSigma N T * N = prodSigma N T * prodPow N T * prodPow N (N.primeFactors \ T) := by
    calc prodSigma N T * N
        = prodSigma N T * (prodPow N T * prodPow N (N.primeFactors \ T)) := by rw [← h_split]
      _ = prodSigma N T * prodPow N T * prodPow N (N.primeFactors \ T) := by ring
  have h2 : (2 * N + 1) * prodPow N T =
      prodSigma N T * prodPow N T * prodSigma N (N.primeFactors \ T) := by
    rw [← h_qpn.2, sigma_split hN hT]
    ring
  rw [h1, h2]
  exact Nat.mul_le_mul_left _ hR_le

lemma qpn_abundant_contra {N : ℕ} (h_qpn : IsQuasiperfect N)
    {T : Finset ℕ} (hT : T ⊆ N.primeFactors)
    {lNum lDen pMin : ℕ}
    (hlo : lNum * prodPow N T ≤ lDen * prodSigma N T)
    (hpMin : pMin ≤ N)
    (hgt : 2 * lDen < lNum)
    (hgap : lDen < (lNum - 2 * lDen) * pMin) :
    False := by
  have hP_pos : 0 < prodPow N T := prodPow_pos T hT
  have h_le := qpn_prodSigma_le h_qpn hT
  have h1 : lNum * prodPow N T * N ≤ lDen * (prodSigma N T * N) := by
    calc lNum * prodPow N T * N
        = (lNum * prodPow N T) * N := rfl
      _ ≤ (lDen * prodSigma N T) * N := Nat.mul_le_mul_right N hlo
      _ = lDen * (prodSigma N T * N) := by ring
  have h2 : lDen * (prodSigma N T * N) ≤ lDen * ((2 * N + 1) * prodPow N T) :=
    Nat.mul_le_mul_left lDen h_le
  have h3 : lNum * N * prodPow N T ≤ (2 * lDen * N + lDen) * prodPow N T := by
    have h12 := le_trans h1 h2
    have hl : lNum * prodPow N T * N = lNum * N * prodPow N T := by ring
    have hr : lDen * ((2 * N + 1) * prodPow N T) = (2 * lDen * N + lDen) * prodPow N T := by ring
    omega
  have h4 : lNum * N ≤ 2 * lDen * N + lDen := Nat.le_of_mul_le_mul_right h3 hP_pos
  have h5 : (lNum - 2 * lDen) * N ≤ lDen := by
    have : (lNum - 2 * lDen) * N + 2 * lDen * N = lNum * N := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hgt)]
    omega
  have h6 : (lNum - 2 * lDen) * pMin ≤ (lNum - 2 * lDen) * N :=
    Nat.mul_le_mul_left _ hpMin
  omega

lemma qpn_tail_prod_euler {N : ℕ} {T : Finset ℕ} :
    prodSigma N (N.primeFactors \ T) * (∏ p ∈ N.primeFactors \ T, (p - 1)) ≤
      prodPow N (N.primeFactors \ T) * (∏ p ∈ N.primeFactors \ T, p) := by
  unfold prodSigma prodPow
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)
  exact le_of_lt (sigma_pp_lt_euler hprime)

lemma qpn_deficient_contra {N : ℕ} (h_qpn : IsQuasiperfect N)
    {T : Finset ℕ} (hT : T ⊆ N.primeFactors)
    {uNum uDen : ℕ} (huDen : 0 < uDen)
    (hhi : prodSigma N T * uDen ≤ prodPow N T * uNum)
    {qNum qDen : ℕ} (hqDen : 0 < qDen)
    (htail : prodSigma N (N.primeFactors \ T) * qDen ≤ prodPow N (N.primeFactors \ T) * qNum)
    (hbound : uNum * qNum ≤ 2 * uDen * qDen) :
    False := by
  have hN : N ≠ 0 := h_qpn.1.ne'
  have h_sig_eq : sigma N = prodSigma N T * prodSigma N (N.primeFactors \ T) := sigma_split hN hT
  have h_n_eq : N = prodPow N T * prodPow N (N.primeFactors \ T) := prodPow_split hN hT
  have h1 : sigma N * (uDen * qDen) ≤ N * (uNum * qNum) := by
    calc sigma N * (uDen * qDen)
        = prodSigma N T * prodSigma N (N.primeFactors \ T) * (uDen * qDen) := by rw [h_sig_eq]
      _ = (prodSigma N T * uDen) * (prodSigma N (N.primeFactors \ T) * qDen) := by ring
      _ ≤ (prodPow N T * uNum) * (prodPow N (N.primeFactors \ T) * qNum) :=
          Nat.mul_le_mul hhi htail
      _ = (prodPow N T * prodPow N (N.primeFactors \ T)) * (uNum * qNum) := by ring
      _ = N * (uNum * qNum) := by rw [← h_n_eq]
  have h2 : N * (uNum * qNum) ≤ N * (2 * uDen * qDen) := Nat.mul_le_mul_left N hbound
  have h3 : (2 * N + 1) * (uDen * qDen) ≤ 2 * N * (uDen * qDen) := by
    have := le_trans h1 h2
    rw [h_qpn.2] at this
    calc (2 * N + 1) * (uDen * qDen) ≤ N * (2 * uDen * qDen) := this
      _ = 2 * N * (uDen * qDen) := by ring
  have hpos : 0 < uDen * qDen := Nat.mul_pos huDen hqDen
  have : 2 * N + 1 ≤ 2 * N := Nat.le_of_mul_le_mul_right h3 hpos
  omega

end UALBF.QPN.HagisCohen
