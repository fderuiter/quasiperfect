import UALBF.QPN.BasicProperties
import UALBF.QPN.Obstruction
import UALBF.Pure.Cyclotomic
import UALBF.Engine.SieveSoundness
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# QPN Valuation Constraints (Cattaneo 1951; Hagis & Cohen 1982)

Consolidated algebraic valuation constraints for quasiperfect numbers:
- Modulo-8 exponent rules from Cattaneo (1951), *Sui numeri quasiperfetti*,
  Boll. Un. Mat. Ital. (3) 6 (1951), 59–62 (`qpn_exp_mod8_3`, `qpn_exp_mod8_5`,
  `qpn_exp_mod8_1`).
- Modulo-3 exponent rule from Hagis & Cohen (1982), *Some results concerning
  quasiperfect numbers*, J. Austral. Math. Soc. Ser. A 33 (1982), 275–286
  (`qpn_exp_mod3_rule`, `qpn_exp_ge_four_of_mod`).
- Prime-specific valuation lower bounds (`val_3_ge_4`, `val_5_ge_4`,
  `val_7_ge_4`, `val_11_ge_4`, `val_13_ge_4`).
-/

namespace UALBF.QPN.Valuation

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.Pure.Cyclotomic
open UALBF.Engine.SieveSoundness

/-! ### Part 1: Divisor-Sum Helpers for Prime Powers -/

lemma sigma_ge_self {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
  unfold sigma
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hmem

lemma sigma_pp_eq_geom {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  unfold sigma
  exact Nat.sum_divisors_prime_pow hp

/-! ### Part 2: Cattaneo (1951) Modulo-8 and Hagis–Cohen (1982) Modulo-3 Exponent Rules -/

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

/-- Cattaneo (1951): if `p ∣ N` with `p ≡ 3 (mod 8)`, then `4 ∣ v_p(N)`. -/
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

/-- Cattaneo (1951): if `p ∣ N` with `p ≡ 5 (mod 8)`, then `v_p(N) ≡ 0` or `6 (mod 8)`. -/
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

/-- Cattaneo (1951): if `p ∣ N` with `p ≡ 1 (mod 8)`, then `v_p(N) ≡ 0` or `2 (mod 8)`. -/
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

/-- Hagis & Cohen (1982): if `3 ∣ N` and `p ∣ N` with `p ≡ 1 (mod 3)`, then
    `3 ∤ (v_p(N) + 1)`. -/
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

/-- Cattaneo (1951) & Hagis–Cohen (1982): if `3 ∣ N` and `p ∣ N` with
    `p ≡ 3 (mod 8)`, `p ≡ 5 (mod 8)`, or `p ≡ 1 (mod 3)`, then `v_p(N) ≥ 4`. -/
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

/-! ### Part 3: Prime-Specific Valuation Bounds (Cattaneo 1951; Hagis & Cohen 1982) -/

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `3 ∣ N` for a QPN `N`, then `v_3(N) ≥ 4`
    (since `3 ≡ 3 (mod 8)`, equivalently `σ(3^2) = 13 ≡ 5 (mod 8)` is obstructed). -/
theorem val_3_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors) :
    N.factorization 3 ≥ 4 := by
  have hge2 := qpn_factorization_ge_two h_qpn h_3
  have h4 := qpn_exp_mod8_3 h_qpn h_3 (by decide)
  omega

/-- Cattaneo (1951): if `p ∣ N` for a QPN `N` with `p ≡ 5 (mod 8)`, then `v_p(N) ≥ 6`
    (directly from `qpn_exp_mod8_5`, which proves `v_p(N) % 8 ∈ {0, 6}`). -/
theorem val_ge_6_of_mod8_5 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod : p % 8 = 5) :
    N.factorization p ≥ 6 := by
  have hge2 := qpn_factorization_ge_two h_qpn hp
  have h8 := qpn_exp_mod8_5 h_qpn hp hmod
  omega

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `5 ∣ N` for a QPN `N`, then `v_5(N) ≥ 6`
    (since `5 ≡ 5 (mod 8)`). -/
theorem val_5_ge_6 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors) :
    N.factorization 5 ≥ 6 :=
  val_ge_6_of_mod8_5 h_qpn h_5 (by decide)

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `5 ∣ N` for a QPN `N`, then `v_5(N) ≥ 4`
    (retained for backward compatibility; see `val_5_ge_6` for the sharper bound). -/
theorem val_5_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors) :
    N.factorization 5 ≥ 4 := by
  have h6 := val_5_ge_6 h_qpn h_5
  omega

/-- Hagis & Cohen (1982): if `3 ∣ N` and `7 ∣ N` for a QPN `N`, then `v_7(N) ≥ 4`
    (since `7 ≡ 1 (mod 3)`, equivalently `3 ∣ σ(7^2) = 57` contradicts `3 ∤ σ(N)`). -/
theorem val_7_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h_7 : 7 ∈ N.primeFactors) :
    N.factorization 7 ≥ 4 := by
  have hge2 := qpn_factorization_ge_two h_qpn h_7
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
  have hmod3 := qpn_exp_mod3_rule h_qpn h3 h_7 (by decide)
  omega

/-- Reusable helper: if an odd prime `q ≡ 5 or 7 (mod 8)` divides `σ(p^(2e))`,
    then `v_p(N) ≠ 2e` for any quasiperfect `N` divisible by `p`. -/
lemma qpn_not_exact_val_of_prime_dvd_sigma {N p e q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_odd : q ≠ 2)
    (h_bad_mod : q % 8 = 5 ∨ q % 8 = 7)
    (h_dvd : q ∣ sigma (p ^ (2 * e))) :
    N.factorization p ≠ 2 * e := by
  intro h_eq
  have h_exact : ExactValuation p (2 * e) N := by
    rw [← h_eq]
    exact qpn_exact_val h_qpn hp
  exact rust_sieve_soundness h_qpn (Nat.prime_of_mem_primeFactors hp)
    hq hq_odd h_bad_mod h_dvd h_exact

/-- Reusable cyclotomic helper: if a prime `q ≡ 5 or 7 (mod 8)` divides `|Φ_d(p)|`
    for some `d > 1` with `d ∣ 2e + 1`, then `v_p(N) ≠ 2e` for any QPN `N`. -/
lemma qpn_not_val_of_cyclotomic_mod8 {N p e d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (h_bad_mod : q % 8 = 5 ∨ q % 8 = 7)
    (hd1 : 1 < d)
    (hd : d ∣ 2 * e + 1)
    (hq_phi : q ∣ (Polynomial.eval (p : ℤ) (Polynomial.cyclotomic d ℤ)).natAbs) :
    N.factorization p ≠ 2 * e := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_odd : q ≠ 2 := by omega
  have h_dvd : q ∣ sigma (p ^ (2 * e)) :=
    dvd_trans hq_phi (cyclotomic_eval_dvd_sigma_pp p e d hp_prime hd hd1)
  exact qpn_not_exact_val_of_prime_dvd_sigma h_qpn hp hq hq_odd h_bad_mod h_dvd

/-- Unconditional cyclotomic mod-8 valuation floor for `p = 11`:
    if `11 ∣ N` for a QPN `N`, then `v_11(N) ≥ 16`.
    Combines `qpn_exp_mod8_3` (`4 ∣ v_11(N)`) with prime witnesses
    `5 ∣ Φ_5(11) = 16105`, `7 ∣ Φ_3(11) = 133`, and `1093 ∣ Φ_13(11)`. -/
theorem val_11_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_11 : 11 ∈ N.primeFactors) :
    N.factorization 11 ≥ 16 := by
  have hge2 := qpn_factorization_ge_two h_qpn h_11
  have h4 := qpn_exp_mod8_3 h_qpn h_11 (by decide)
  have h_ne4 : N.factorization 11 ≠ 4 := by
    have hphi : 5 ∣ (Polynomial.eval ((11 : ℕ) : ℤ) (Polynomial.cyclotomic 5 ℤ)).natAbs := by
      rw [cyclotomic_prime_eval_natAbs 11 5 (by decide)]
      norm_num [Finset.sum_range_succ]
    exact qpn_not_val_of_cyclotomic_mod8 (e := 2) (d := 5) (q := 5)
      h_qpn h_11 (by decide) (Or.inl (by decide)) (by decide) (by decide) hphi
  have h_ne8 : N.factorization 11 ≠ 8 := by
    have hphi : 7 ∣ (Polynomial.eval ((11 : ℕ) : ℤ) (Polynomial.cyclotomic 3 ℤ)).natAbs := by
      rw [cyclotomic_prime_eval_natAbs 11 3 (by decide)]
      norm_num [Finset.sum_range_succ]
    exact qpn_not_val_of_cyclotomic_mod8 (e := 4) (d := 3) (q := 7)
      h_qpn h_11 (by decide) (Or.inr (by decide)) (by decide) (by decide) hphi
  have h_ne12 : N.factorization 11 ≠ 12 := by
    have hphi : 1093 ∣ (Polynomial.eval ((11 : ℕ) : ℤ) (Polynomial.cyclotomic 13 ℤ)).natAbs := by
      rw [cyclotomic_prime_eval_natAbs 11 13 (by decide)]
      norm_num [Finset.sum_range_succ]
    exact qpn_not_val_of_cyclotomic_mod8 (e := 6) (d := 13) (q := 1093)
      h_qpn h_11 (by norm_num) (Or.inl (by decide)) (by decide) (by decide) hphi
  omega

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `11 ∣ N` for a QPN `N`, then `v_11(N) ≥ 4`
    (retained for backward compatibility; see `val_11_ge_16` for the sharper bound). -/
theorem val_11_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_11 : 11 ∈ N.primeFactors) :
    N.factorization 11 ≥ 4 :=
  le_trans (by decide : 4 ≤ 16) (val_11_ge_16 h_qpn h_11)

/-- Unconditional cyclotomic mod-8 valuation floor for `p = 19`:
    if `19 ∣ N` for a QPN `N`, then `v_19(N) ≥ 16`.
    Combines `qpn_exp_mod8_3` (`4 ∣ v_19(N)`) with prime witnesses
    `151 ∣ Φ_5(19) = 137561`, `127 ∣ Φ_3(19) = 381`, and `599 ∣ Φ_13(19)`. -/
theorem val_19_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_19 : 19 ∈ N.primeFactors) :
    N.factorization 19 ≥ 16 := by
  have hge2 := qpn_factorization_ge_two h_qpn h_19
  have h4 := qpn_exp_mod8_3 h_qpn h_19 (by decide)
  have h_ne4 : N.factorization 19 ≠ 4 := by
    have hphi : 151 ∣ (Polynomial.eval ((19 : ℕ) : ℤ) (Polynomial.cyclotomic 5 ℤ)).natAbs := by
      rw [cyclotomic_prime_eval_natAbs 19 5 (by decide)]
      norm_num [Finset.sum_range_succ]
    exact qpn_not_val_of_cyclotomic_mod8 (e := 2) (d := 5) (q := 151)
      h_qpn h_19 (by norm_num) (Or.inr (by decide)) (by decide) (by decide) hphi
  have h_ne8 : N.factorization 19 ≠ 8 := by
    have hphi : 127 ∣ (Polynomial.eval ((19 : ℕ) : ℤ) (Polynomial.cyclotomic 3 ℤ)).natAbs := by
      rw [cyclotomic_prime_eval_natAbs 19 3 (by decide)]
      norm_num [Finset.sum_range_succ]
    exact qpn_not_val_of_cyclotomic_mod8 (e := 4) (d := 3) (q := 127)
      h_qpn h_19 (by norm_num) (Or.inr (by decide)) (by decide) (by decide) hphi
  have h_ne12 : N.factorization 19 ≠ 12 := by
    have hphi : 599 ∣ (Polynomial.eval ((19 : ℕ) : ℤ) (Polynomial.cyclotomic 13 ℤ)).natAbs := by
      rw [cyclotomic_prime_eval_natAbs 19 13 (by decide)]
      norm_num [Finset.sum_range_succ]
    exact qpn_not_val_of_cyclotomic_mod8 (e := 6) (d := 13) (q := 599)
      h_qpn h_19 (by norm_num) (Or.inr (by decide)) (by decide) (by decide) hphi
  omega

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `13 ∣ N` for a QPN `N`, then `v_13(N) ≥ 6`
    (since `13 ≡ 5 (mod 8)`). -/
theorem val_13_ge_6 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_13 : 13 ∈ N.primeFactors) :
    N.factorization 13 ≥ 6 :=
  val_ge_6_of_mod8_5 h_qpn h_13 (by decide)

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `13 ∣ N` for a QPN `N`, then `v_13(N) ≥ 4`
    (retained for backward compatibility; see `val_13_ge_6` for the sharper bound). -/
theorem val_13_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_13 : 13 ∈ N.primeFactors) :
    N.factorization 13 ≥ 4 := by
  have h6 := val_13_ge_6 h_qpn h_13
  omega

end UALBF.QPN.Valuation
