import NumberTheory.Cyclotomic
import NumberTheory.MultiplicativeOrder
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.SieveSoundness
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
open NumberTheory.Cyclotomic
open NumberTheory.MultiplicativeOrder
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.SieveSoundness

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
  exact sieve_soundness_mod_3 h_qpn hmod3 hprime hbad hexact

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
@[ualbf_core_theorem]
theorem val_3_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors) :
    N.factorization 3 ≥ 4 := by
  have hge2 := qpn_factorization_ge_two h_qpn h_3
  have h4 := qpn_exp_mod8_3 h_qpn h_3 (by decide)
  omega

/-- Cattaneo (1951): if `p ∣ N` for a QPN `N` with `p ≡ 5 (mod 8)`, then `v_p(N) ≥ 6`
    (directly from `qpn_exp_mod8_5`, which proves `v_p(N) % 8 ∈ {0, 6}`). -/
@[ualbf_core_theorem]
theorem val_ge_6_of_mod8_5 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod : p % 8 = 5) :
    N.factorization p ≥ 6 := by
  have hge2 := qpn_factorization_ge_two h_qpn hp
  have h8 := qpn_exp_mod8_5 h_qpn hp hmod
  omega

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `5 ∣ N` for a QPN `N`, then `v_5(N) ≥ 6`
    (since `5 ≡ 5 (mod 8)`). -/
@[ualbf_core_theorem]
theorem val_5_ge_6 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors) :
    N.factorization 5 ≥ 6 :=
  val_ge_6_of_mod8_5 h_qpn h_5 (by decide)

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `5 ∣ N` for a QPN `N`, then `v_5(N) ≥ 4`
    (retained for backward compatibility; see `val_5_ge_6` for the sharper bound). -/
@[ualbf_core_theorem]
theorem val_5_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors) :
    N.factorization 5 ≥ 4 := by
  have h6 := val_5_ge_6 h_qpn h_5
  omega

/-- Hagis & Cohen (1982): if `3 ∣ N` and `7 ∣ N` for a QPN `N`, then `v_7(N) ≥ 4`
    (since `7 ≡ 1 (mod 3)`, equivalently `3 ∣ σ(7^2) = 57` contradicts `3 ∤ σ(N)`). -/
@[ualbf_core_theorem]
theorem val_7_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h_7 : 7 ∈ N.primeFactors) :
    N.factorization 7 ≥ 4 := by
  have hge2 := qpn_factorization_ge_two h_qpn h_7
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
  have hmod3 := qpn_exp_mod3_rule h_qpn h3 h_7 (by decide)
  omega

/-- Relational valuation upgrade for `33 ∣ N`: if `33 ∣ N` for a QPN `N`, then `v_3(N) ≥ 6`.
    From `val_3_ge_4` we have `v_3(N) ≥ 4`, and `v_3(N) = 4` is excluded via
    `qpn_exact_val_sigma_not_dvd` since `11 ∣ σ(3^4) = 121` contradicts `11 ∣ N`. -/
@[ualbf_core_theorem]
theorem val_3_ge_6_of_div_33 {N : ℕ} (h_qpn : IsQuasiperfect N) (h33 : 33 ∣ N) :
    N.factorization 3 ≥ 6 := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 33) h33
  have h11 : 11 ∣ N := dvd_trans (by decide : 11 ∣ 33) h33
  have h3_pf : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, Nat.ne_of_gt h_qpn.1⟩
  have hge4 : N.factorization 3 ≥ 4 := val_3_ge_4 h_qpn h3_pf
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 3
  by_contra hlt
  have hval4 : N.factorization 3 = 2 * 2 := by omega
  have hexact : ExactValuation 3 (2 * 2) N := by
    rw [← hval4]
    exact qpn_exact_val h_qpn h3_pf
  have h11_dvd_sig : 11 ∣ sigma (3 ^ (2 * 2)) := by
    rw [sigma_pp_eq_geom (by decide)]
    decide
  exact qpn_exact_val_sigma_not_dvd h_qpn (by decide) (by decide) hexact h11_dvd_sig h11

/-- Relational valuation upgrade for `7 ∣ N ∧ 19 ∣ N`: if `7 ∣ N` and `19 ∣ N` for a QPN `N`,
    then `v_7(N) ≥ 4`. Since `19 ∣ σ(7^2) = 57`, `v_7(N) = 2` is excluded via
    `qpn_exact_val_sigma_not_dvd`. -/
@[ualbf_core_theorem]
theorem val_7_ge_4_of_div_19 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h7 : 7 ∣ N) (h19 : 19 ∣ N) :
    N.factorization 7 ≥ 4 := by
  have h7_pf : 7 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h7, Nat.ne_of_gt h_qpn.1⟩
  have hge2 : N.factorization 7 ≥ 2 := qpn_factorization_ge_two h_qpn h7_pf
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
  by_contra hlt
  have hval2 : N.factorization 7 = 2 * 1 := by omega
  have hexact : ExactValuation 7 (2 * 1) N := by
    rw [← hval2]
    exact qpn_exact_val h_qpn h7_pf
  have h19_dvd_sig : 19 ∣ sigma (7 ^ (2 * 1)) := by
    rw [sigma_pp_eq_geom (by decide)]
    decide
  exact qpn_exact_val_sigma_not_dvd h_qpn (by decide) (by decide) hexact h19_dvd_sig h19

/-- Relational valuation upgrade for `5 ∣ N ∧ 11 ∣ N`: if `5 ∣ N` and `11 ∣ N` for a QPN `N`,
    then `v_11(N) ≥ 6`. From `qpn_exp_mod8_3` we have `v_11(N) ≥ 4`, and `v_11(N) = 4` is
    excluded via `qpn_exact_val_sigma_not_dvd` since `5 ∣ σ(11^4) = 16105`. -/
@[ualbf_core_theorem]
theorem val_11_ge_6_of_div_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h5 : 5 ∣ N) (h11 : 11 ∣ N) :
    N.factorization 11 ≥ 6 := by
  have h11_pf : 11 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h11, Nat.ne_of_gt h_qpn.1⟩
  have hge2 : N.factorization 11 ≥ 2 := qpn_factorization_ge_two h_qpn h11_pf
  have hmod8 := qpn_exp_mod8_3 h_qpn h11_pf (by decide)
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 11
  by_contra hlt
  have hval4 : N.factorization 11 = 2 * 2 := by omega
  have hexact : ExactValuation 11 (2 * 2) N := by
    rw [← hval4]
    exact qpn_exact_val h_qpn h11_pf
  have h5_dvd_sig : 5 ∣ sigma (11 ^ (2 * 2)) := by
    rw [sigma_pp_eq_geom (by decide)]
    decide
  exact qpn_exact_val_sigma_not_dvd h_qpn (by decide) (by decide) hexact h5_dvd_sig h5

/-- Reusable valuation-exclusion helper: if a prime `q ≡ 5` or `7 (mod 8)` divides
    `σ(p^(2e))`, then `v_p(N) ≠ 2e` for every quasiperfect `N` with `p ∈ N.primeFactors`. -/
lemma qpn_not_exact_val_of_prime_dvd_sigma {N p e q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hq_dvd : q ∣ sigma (p ^ (2 * e))) :
    N.factorization p ≠ 2 * e := by
  intro hval
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_ne_two : q ≠ 2 := by omega
  have hexact : ExactValuation p (2 * e) N := by
    rw [← hval]
    exact qpn_exact_val h_qpn hp
  exact sieve_soundness h_qpn hp_prime hq hq_ne_two hq_bad hq_dvd hexact

/-- Cyclotomic valuation-exclusion helper: a single prime witness `q ≡ 5` or `7 (mod 8)`
    dividing `Φ_d(p) = ∑_{i < d} p^i` for a prime `d ∣ (2e + 1)` rules out `v_p(N) = 2e`. -/
private lemma qpn_not_exact_val_of_prime_cyclotomic_witness {N p e d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hd_prime : d.Prime)
    (hd_dvd : d ∣ 2 * e + 1)
    (hq_prime : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hq_dvd_sum : q ∣ ∑ i ∈ Finset.range d, p ^ i) :
    N.factorization p ≠ 2 * e := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_dvd_phi : q ∣ (Polynomial.eval (p : ℤ) (Polynomial.cyclotomic d ℤ)).natAbs := by
    rw [cyclotomic_prime_eval_natAbs p d hd_prime]
    exact hq_dvd_sum
  have hq_dvd_sigma : q ∣ sigma (p ^ (2 * e)) :=
    dvd_trans hq_dvd_phi (cyclotomic_eval_dvd_sigma_pp p e d hp_prime hd_dvd hd_prime.one_lt)
  exact qpn_not_exact_val_of_prime_dvd_sigma h_qpn hp hq_prime hq_bad hq_dvd_sigma

/-- Unconditional cyclotomic mod-8 valuation floor for `p = 11`:
    if `11 ∣ N` for a quasiperfect `N`, then `v_11(N) ≥ 16`.
    Combines `qpn_exp_mod8_3` (`4 ∣ v_11(N)`) with the cyclotomic prime witnesses
    `5 ∣ Φ_5(11) = 16105`, `7 ∣ Φ_3(11) = 133`, and `1093 ∣ Φ_13(11)`. -/
@[ualbf_core_theorem]
theorem val_11_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_11 : 11 ∈ N.primeFactors) :
    N.factorization 11 ≥ 16 := by
  have hge2 := qpn_factorization_ge_two h_qpn h_11
  have h4 := qpn_exp_mod8_3 h_qpn h_11 (by decide)
  have hne4 : N.factorization 11 ≠ 2 * 2 :=
    qpn_not_exact_val_of_prime_cyclotomic_witness h_qpn h_11
      (d := 5) (q := 5) (by norm_num) (by decide) (by norm_num) (by decide)
      (by norm_num [Finset.sum_range_succ])
  have hne8 : N.factorization 11 ≠ 2 * 4 :=
    qpn_not_exact_val_of_prime_cyclotomic_witness h_qpn h_11
      (d := 3) (q := 7) (by norm_num) (by decide) (by norm_num) (by decide)
      (by norm_num [Finset.sum_range_succ])
  have hne12 : N.factorization 11 ≠ 2 * 6 :=
    qpn_not_exact_val_of_prime_cyclotomic_witness h_qpn h_11
      (d := 13) (q := 1093) (by norm_num) (by decide) (by norm_num) (by decide)
      (by norm_num [Finset.sum_range_succ])
  omega

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `11 ∣ N` for a QPN `N`, then `v_11(N) ≥ 4`
    (retained for backward compatibility; see `val_11_ge_16` for the sharper bound). -/
@[ualbf_core_theorem]
theorem val_11_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_11 : 11 ∈ N.primeFactors) :
    N.factorization 11 ≥ 4 := by
  have h16 := val_11_ge_16 h_qpn h_11
  omega

/-- Unconditional cyclotomic mod-8 valuation floor for `p = 19`:
    if `19 ∣ N` for a quasiperfect `N`, then `v_19(N) ≥ 16`.
    Combines `qpn_exp_mod8_3` (`4 ∣ v_19(N)`) with the cyclotomic prime witnesses
    `151 ∣ Φ_5(19) = 137561`, `127 ∣ Φ_3(19) = 381`, and `599 ∣ Φ_13(19)`. -/
@[ualbf_core_theorem]
theorem val_19_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_19 : 19 ∈ N.primeFactors) :
    N.factorization 19 ≥ 16 := by
  have hge2 := qpn_factorization_ge_two h_qpn h_19
  have h4 := qpn_exp_mod8_3 h_qpn h_19 (by decide)
  have hne4 : N.factorization 19 ≠ 2 * 2 :=
    qpn_not_exact_val_of_prime_cyclotomic_witness h_qpn h_19
      (d := 5) (q := 151) (by norm_num) (by decide) (by norm_num) (by decide)
      (by norm_num [Finset.sum_range_succ])
  have hne8 : N.factorization 19 ≠ 2 * 4 :=
    qpn_not_exact_val_of_prime_cyclotomic_witness h_qpn h_19
      (d := 3) (q := 127) (by norm_num) (by decide) (by norm_num) (by decide)
      (by norm_num [Finset.sum_range_succ])
  have hne12 : N.factorization 19 ≠ 2 * 6 :=
    qpn_not_exact_val_of_prime_cyclotomic_witness h_qpn h_19
      (d := 13) (q := 599) (by norm_num) (by decide) (by norm_num) (by decide)
      (by norm_num [Finset.sum_range_succ])
  omega

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `13 ∣ N` for a QPN `N`, then `v_13(N) ≥ 6`
    (since `13 ≡ 5 (mod 8)`). -/
@[ualbf_core_theorem]
theorem val_13_ge_6 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_13 : 13 ∈ N.primeFactors) :
    N.factorization 13 ≥ 6 :=
  val_ge_6_of_mod8_5 h_qpn h_13 (by decide)

/-- Cattaneo (1951) / Hagis & Cohen (1982): if `13 ∣ N` for a QPN `N`, then `v_13(N) ≥ 4`
    (retained for backward compatibility; see `val_13_ge_6` for the sharper bound). -/
@[ualbf_core_theorem]
theorem val_13_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_13 : 13 ∈ N.primeFactors) :
    N.factorization 13 ≥ 4 := by
  have h6 := val_13_ge_6 h_qpn h_13
  omega

/-! ### Part 4: Universal Multiplicative-Order Obstructions -/

private lemma qpn_sigma_pp_dvd_sigma {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    sigma (p ^ N.factorization p) ∣ sigma N := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hexact : ExactValuation p (2 * k) N := by
    rw [← hk]
    exact qpn_exact_val h_qpn hp
  have hdvd : sigma (p ^ (2 * k)) ∣ sigma N := exact_val_sigma_dvd hp_prime hexact
  rwa [← hk] at hdvd

/-- Universal multiplicative-order obstruction for mod-8 forbidden primes:
    if `q` is a prime with `q ≡ 5` or `7 (mod 8)`, `q ≠ p`, and `q ∤ (p - 1)`, then
    `orderOf (p : ZMod q) ∤ (v_p(N) + 1)` for every quasiperfect `N` with `p ∈ N.primeFactors`. -/
@[ualbf_core_theorem]
theorem qpn_not_orderOf_dvd_val_succ {N p q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1)) :
    ¬ (orderOf (p : ZMod q) ∣ N.factorization p + 1) := by
  intro hord
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_dvd_pp : q ∣ sigma (p ^ N.factorization p) :=
    (prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp_prime hq hne hndvd).mpr hord
  have hq_dvd_N : q ∣ sigma N := dvd_trans hq_dvd_pp (qpn_sigma_pp_dvd_sigma h_qpn hp)
  have hq_ne2 : q ≠ 2 := by omega
  have hgood := legendre_cattaneo_obstruction h_qpn hq hq_ne2 hq_dvd_N
  omega

/-- Universal `q ∣ (p - 1)` obstruction for mod-8 forbidden primes:
    if `q` is a prime with `q ≡ 5` or `7 (mod 8)` and `q ∣ (p - 1)`, then
    `q ∤ (v_p(N) + 1)` for every quasiperfect `N` with `p ∈ N.primeFactors`. -/
@[ualbf_core_theorem]
theorem qpn_not_prime_dvd_val_succ_of_dvd_sub_one {N p q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hdvd : q ∣ p - 1) :
    ¬ (q ∣ N.factorization p + 1) := by
  intro hqdvd
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_dvd_pp : q ∣ sigma (p ^ N.factorization p) :=
    (prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one hp_prime hq hdvd).mpr hqdvd
  have hq_dvd_N : q ∣ sigma N := dvd_trans hq_dvd_pp (qpn_sigma_pp_dvd_sigma h_qpn hp)
  have hq_ne2 : q ≠ 2 := by omega
  have hgood := legendre_cattaneo_obstruction h_qpn hq hq_ne2 hq_dvd_N
  omega

/-- Universal multiplicative-order obstruction for prime divisors `q ∣ N`:
    since `gcd(N, σ(N)) = 1`, if `q ∣ N` with `q ≠ p` and `q ∤ (p - 1)`, then
    `orderOf (p : ZMod q) ∤ (v_p(N) + 1)`. -/
@[ualbf_core_theorem]
theorem qpn_not_orderOf_dvd_val_succ_of_dvd_N {N p q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_dvd_N : q ∣ N)
    (hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1)) :
    ¬ (orderOf (p : ZMod q) ∣ N.factorization p + 1) := by
  intro hord
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_dvd_pp : q ∣ sigma (p ^ N.factorization p) :=
    (prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp_prime hq hne hndvd).mpr hord
  exact qpn_dvd_sigma_not_dvd h_qpn hq (dvd_trans hq_dvd_pp (qpn_sigma_pp_dvd_sigma h_qpn hp)) hq_dvd_N

/-- Universal `q ∣ (p - 1)` obstruction for prime divisors `q ∣ N`, generalizing
    `qpn_exp_mod3_rule` to every prime `q ∣ N`. -/
@[ualbf_core_theorem]
theorem qpn_not_prime_dvd_val_succ_of_dvd_sub_one_of_dvd_N {N p q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_dvd_N : q ∣ N)
    (hdvd : q ∣ p - 1) :
    ¬ (q ∣ N.factorization p + 1) := by
  intro hqdvd
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hq_dvd_pp : q ∣ sigma (p ^ N.factorization p) :=
    (prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one hp_prime hq hdvd).mpr hqdvd
  exact qpn_dvd_sigma_not_dvd h_qpn hq (dvd_trans hq_dvd_pp (qpn_sigma_pp_dvd_sigma h_qpn hp)) hq_dvd_N

/-- Parametric periodic order-obstruction helper via a mod-8 forbidden prime witness `q`:
    if `q` is prime with `q ≡ 5` or `7 (mod 8)`, `q ≠ p`, `q ∤ (p - 1)`, and `p ^ d % q = 1`,
    then `orderOf (p : ZMod q) ∣ d` and hence `(v_p(N) + 1) % d ≠ 0`. -/
@[ualbf_core_theorem]
theorem qpn_not_dvd_val_succ_of_mod_pow_eq_one {N p d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1))
    (hpow : p ^ d % q = 1) :
    (N.factorization p + 1) % d ≠ 0 := by
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn hp hq hq_bad hne hndvd
  have hord : orderOf (p : ZMod q) ∣ d := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have h1 : ((p ^ d : ℕ) : ZMod q) = ((p ^ d % q : ℕ) : ZMod q) :=
      (ZMod.natCast_mod (p ^ d) q).symm
    rw [hpow] at h1
    simpa [Nat.cast_pow] using h1
  intro h0
  exact hnot_ord (dvd_trans hord (Nat.dvd_of_mod_eq_zero h0))

/-- Parametric periodic `q ∣ (p - 1)` obstruction helper in remainder form:
    if `q` is prime with `q ≡ 5` or `7 (mod 8)` and `q ∣ (p - 1)`, then
    `(v_p(N) + 1) % q ≠ 0`. -/
@[ualbf_core_theorem]
theorem qpn_not_dvd_val_succ_of_dvd_sub_one_mod {N p q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hdvd : q ∣ p - 1) :
    (N.factorization p + 1) % q ≠ 0 := by
  have hnot := qpn_not_prime_dvd_val_succ_of_dvd_sub_one h_qpn hp hq hq_bad hdvd
  intro h0
  exact hnot (Nat.dvd_of_mod_eq_zero h0)

/-- Parametric relational periodic order-obstruction helper via a prime divisor `q ∣ N`:
    if `q` is prime with `q ∣ N`, `q ≠ p`, `q ∤ (p - 1)`, and `p ^ d % q = 1`,
    then `(v_p(N) + 1) % d ≠ 0`. -/
@[ualbf_core_theorem]
theorem qpn_not_dvd_val_succ_of_dvd_N_mod_pow_eq_one {N p d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_dvd_N : q ∣ N)
    (hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1))
    (hpow : p ^ d % q = 1) :
    (N.factorization p + 1) % d ≠ 0 := by
  have hnot_ord := qpn_not_orderOf_dvd_val_succ_of_dvd_N h_qpn hp hq hq_dvd_N hne hndvd
  have hord : orderOf (p : ZMod q) ∣ d := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have h1 : ((p ^ d : ℕ) : ZMod q) = ((p ^ d % q : ℕ) : ZMod q) :=
      (ZMod.natCast_mod (p ^ d) q).symm
    rw [hpow] at h1
    simpa [Nat.cast_pow] using h1
  intro h0
  exact hnot_ord (dvd_trans hord (Nat.dvd_of_mod_eq_zero h0))

/-! ### Part 5: Infinite Arithmetic-Progression Valuation Families -/

/-- Infinite family via `q = 7 ≡ 7 (mod 8)`: if `p ∈ N.primeFactors` with `p ≡ 2` or `4 (mod 7)`,
    then `orderOf (p : ZMod 7) ∣ 3`, ruling out `v_p(N) = 2` and yielding `v_p(N) ≥ 4`
    (the first unconditional valuation floor covering primes `p ≡ 7 (mod 8)` such as `p = 23`). -/
@[ualbf_core_theorem]
theorem val_ge_4_of_mod7_2_or_4 {N p : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hmod : p % 7 = 2 ∨ p % 7 = 4) :
    N.factorization p ≥ 4 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hge2 := qpn_factorization_ge_two h_qpn hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hne : (7 : ℕ) ≠ p := by omega
  have hndvd : ¬ (7 ∣ p - 1) := by
    have _ := hp_prime.one_le
    omega
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn hp (by norm_num) (by decide) hne hndvd
  have hord3 : orderOf (p : ZMod 7) ∣ 3 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hcast : (p : ZMod 7) = ((p % 7 : ℕ) : ZMod 7) := (ZMod.natCast_mod p 7).symm
    rw [hcast]
    rcases hmod with h2 | h4
    · rw [h2]; decide
    · rw [h4]; decide
  have hne2 : N.factorization p ≠ 2 := by
    intro h2
    apply hnot_ord
    rw [h2]
    exact hord3
  omega

/-- Infinite family via `q = 13 ≡ 5 (mod 8)`: if `p ∈ N.primeFactors` with `p ≡ 3` or `9 (mod 13)`,
    then `orderOf (p : ZMod 13) ∣ 3`, ruling out `v_p(N) = 2` and yielding `v_p(N) ≥ 4`. -/
@[ualbf_core_theorem]
theorem val_ge_4_of_mod13_3_or_9 {N p : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hmod : p % 13 = 3 ∨ p % 13 = 9) :
    N.factorization p ≥ 4 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hge2 := qpn_factorization_ge_two h_qpn hp
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hne : (13 : ℕ) ≠ p := by omega
  have hndvd : ¬ (13 ∣ p - 1) := by
    have _ := hp_prime.one_le
    omega
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn hp (by norm_num) (by decide) hne hndvd
  have hord3 : orderOf (p : ZMod 13) ∣ 3 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have hcast : (p : ZMod 13) = ((p % 13 : ℕ) : ZMod 13) := (ZMod.natCast_mod p 13).symm
    rw [hcast]
    rcases hmod with h3 | h9
    · rw [h3]; decide
    · rw [h9]; decide
  have hne2 : N.factorization p ≠ 2 := by
    intro h2
    apply hnot_ord
    rw [h2]
    exact hord3
  omega

/-- Infinite family via Cattaneo `p ≡ 3 (mod 8)` and `q = 5 ∣ (p - 1)`:
    if `p ∈ N.primeFactors` with `p ≡ 11 (mod 40)`, then `4 ∣ v_p(N)` and `5 ∤ (v_p(N) + 1)`,
    ruling out `v_p(N) = 4` and yielding `v_p(N) ≥ 8`. -/
@[ualbf_core_theorem]
theorem val_ge_8_of_mod40_11 {N p : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hmod : p % 40 = 11) :
    N.factorization p ≥ 8 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hge2 := qpn_factorization_ge_two h_qpn hp
  have h4 := qpn_exp_mod8_3 h_qpn hp (by omega)
  have h5_dvd : 5 ∣ p - 1 := by
    have _ := hp_prime.one_le
    omega
  have hnot5 := qpn_not_prime_dvd_val_succ_of_dvd_sub_one h_qpn hp (by norm_num) (by decide) h5_dvd
  have hne4 : N.factorization p ≠ 4 := by
    intro h4eq
    apply hnot5
    rw [h4eq]
  omega

/-- Infinite family via Cattaneo `p ≡ 5 (mod 8)` and `q = 7 ∣ (p - 1)`:
    if `p ∈ N.primeFactors` with `p ≡ 29 (mod 56)`, then `v_p(N) % 8 ∈ {0, 6}` and
    `7 ∤ (v_p(N) + 1)`, ruling out `v_p(N) = 6` and yielding `v_p(N) ≥ 8`. -/
@[ualbf_core_theorem]
theorem val_ge_8_of_mod56_29 {N p : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hmod : p % 56 = 29) :
    N.factorization p ≥ 8 := by
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hge2 := qpn_factorization_ge_two h_qpn hp
  have h8 := qpn_exp_mod8_5 h_qpn hp (by omega)
  have h7_dvd : 7 ∣ p - 1 := by
    have _ := hp_prime.one_le
    omega
  have hnot7 := qpn_not_prime_dvd_val_succ_of_dvd_sub_one h_qpn hp (by norm_num) (by decide) h7_dvd
  have hne6 : N.factorization p ≠ 6 := by
    intro h6eq
    apply hnot7
    rw [h6eq]
  omega

/-! ### Part 6: Periodic Congruence Rules for `v_3(N)` and `v_5(N)` -/

/-- Periodic congruence rule for `p = 3`: combining `4 ∣ v_3(N)` with `orderOf (3 : ZMod 13) = 3`
    (`13 ≡ 5 (mod 8)`) rules out `3 ∣ (v_3(N) + 1)`, leaving `v_3(N) ≡ 0` or `4 (mod 12)`. -/
@[ualbf_core_theorem]
theorem val_3_mod_12 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors) :
    N.factorization 3 % 12 = 0 ∨ N.factorization 3 % 12 = 4 := by
  have h4 := qpn_exp_mod8_3 h_qpn h_3 (by decide)
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn h_3
    (q := 13) (by norm_num) (by decide) (by decide) (by decide)
  have hord3 : orderOf (3 : ZMod 13) ∣ 3 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    decide
  have hnot3 : (N.factorization 3 + 1) % 3 ≠ 0 := by
    intro h0
    exact hnot_ord (dvd_trans hord3 (Nat.dvd_of_mod_eq_zero h0))
  omega

/-- Periodic congruence rule for `p = 5`: combining `v_5(N) % 8 ∈ {0, 6}` with
    `orderOf (5 : ZMod 31) = 3` (`31 ≡ 7 (mod 8)`) and `orderOf (5 : ZMod 71) = 5`
    (`71 ≡ 7 (mod 8)`) leaves exactly 16 surviving residue classes modulo 120. -/
@[ualbf_core_theorem]
theorem val_5_mod_120 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors) :
    N.factorization 5 % 120 ∈
      ({0, 6, 16, 22, 30, 40, 46, 48, 70, 72, 78, 88, 96, 102, 112, 118} : Finset ℕ) := by
  have h8 := qpn_exp_mod8_5 h_qpn h_5 (by decide)
  have hnot_ord31 := qpn_not_orderOf_dvd_val_succ h_qpn h_5
    (q := 31) (by norm_num) (by decide) (by decide) (by decide)
  have hord3 : orderOf (5 : ZMod 31) ∣ 3 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    decide
  have hnot3 : (N.factorization 5 + 1) % 3 ≠ 0 := by
    intro h0
    exact hnot_ord31 (dvd_trans hord3 (Nat.dvd_of_mod_eq_zero h0))
  have hnot_ord71 := qpn_not_orderOf_dvd_val_succ h_qpn h_5
    (q := 71) (by norm_num) (by decide) (by decide) (by decide)
  have hord5 : orderOf (5 : ZMod 71) ∣ 5 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    decide
  have hnot5 : (N.factorization 5 + 1) % 5 ≠ 0 := by
    intro h0
    exact hnot_ord71 (dvd_trans hord5 (Nat.dvd_of_mod_eq_zero h0))
  have hdec :
      ∀ r : Fin 120, (r.val % 8 = 0 ∨ r.val % 8 = 6) → (r.val + 1) % 3 ≠ 0 → (r.val + 1) % 5 ≠ 0 →
        r.val ∈ ([0, 6, 16, 22, 30, 40, 46, 48, 70, 72, 78, 88, 96, 102, 112, 118] : List ℕ) := by
    decide
  have hmem := hdec ⟨N.factorization 5 % 120, Nat.mod_lt _ (by decide)⟩
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
  simpa using hmem

/-- If `3 ∣ N` and `v_3(N) ≠ 4`, then `v_3(N) ≥ 12` (direct consequence of `val_3_ge_4`
    and `val_3_mod_12`). -/
@[ualbf_core_theorem]
theorem val_3_ne_4_imp_ge_12 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors)
    (hne : N.factorization 3 ≠ 4) : 12 ≤ N.factorization 3 := by
  have h4 := val_3_ge_4 h_qpn h_3
  have h12 := val_3_mod_12 h_qpn h_3
  omega

/-- If `5 ∣ N` and `v_5(N) ≠ 6`, then `v_5(N) ≥ 16` (direct consequence of `val_5_ge_6`
    and `val_5_mod_120`). -/
@[ualbf_core_theorem]
theorem val_5_ne_6_imp_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors)
    (hne : N.factorization 5 ≠ 6) : 16 ≤ N.factorization 5 := by
  have h6 := val_5_ge_6 h_qpn h_5
  have h120 := val_5_mod_120 h_qpn h_5
  simp only [Finset.mem_insert, Finset.mem_singleton] at h120
  omega

/-- Pure-kernel Cattaneo witness excluding `v_3(N) = 16`:
    `1871` is prime with `1871 ≡ 7 (mod 8)` and `orderOf (3 : ZMod 1871) ∣ 17`, so `1871 ∣ σ(3^16)`. -/
@[ualbf_core_theorem]
theorem val_3_ne_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors) :
    N.factorization 3 ≠ 16 := by
  intro h16
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn h_3
    (q := 1871) (by norm_num) (by decide) (by decide) (by decide)
  have hord17 : orderOf (3 : ZMod 1871) ∣ 17 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    decide
  rw [h16] at hnot_ord
  exact hnot_ord hord17

/-- Pure-kernel Cattaneo witness excluding `v_3(N) = 24`:
    `8951` is prime with `8951 ≡ 7 (mod 8)` and `orderOf (3 : ZMod 8951) ∣ 25`, so `8951 ∣ σ(3^24)`. -/
@[ualbf_core_theorem]
theorem val_3_ne_24 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors) :
    N.factorization 3 ≠ 24 := by
  intro h24
  have hnot_ord := qpn_not_orderOf_dvd_val_succ h_qpn h_3
    (q := 8951) (by norm_num) (by decide) (by decide) (by decide)
  have hord25 : orderOf (3 : ZMod 8951) ∣ 25 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    decide
  rw [h24] at hnot_ord
  exact hnot_ord hord25

/-- If `3 ∣ N` and `v_3(N) ∉ {4, 12}`, then `v_3(N) ≥ 28` (giving `τ(N) ≥ 49,329`),
    combining `val_3_ge_4`, `val_3_mod_12`, `val_3_ne_16`, and `val_3_ne_24`. -/
@[ualbf_core_theorem]
theorem val_3_ne_4_ne_12_imp_ge_28 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∈ N.primeFactors)
    (hne4 : N.factorization 3 ≠ 4) (hne12 : N.factorization 3 ≠ 12) :
    28 ≤ N.factorization 3 := by
  have h4 := val_3_ge_4 h_qpn h_3
  have h12 := val_3_mod_12 h_qpn h_3
  have hne16 := val_3_ne_16 h_qpn h_3
  have hne24 := val_3_ne_24 h_qpn h_3
  omega

/-- If `5 ∣ N` and `v_5(N) ∉ {6, 16}`, then `v_5(N) ≥ 22` (giving `τ(N) ≥ 27,945`),
    directly from `val_5_ge_6` and `val_5_mod_120`. -/
@[ualbf_core_theorem]
theorem val_5_ne_6_ne_16_imp_ge_22 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∈ N.primeFactors)
    (hne6 : N.factorization 5 ≠ 6) (hne16 : N.factorization 5 ≠ 16) :
    22 ≤ N.factorization 5 := by
  have h6 := val_5_ge_6 h_qpn h_5
  have h120 := val_5_mod_120 h_qpn h_5
  simp only [Finset.mem_insert, Finset.mem_singleton] at h120
  omega

end UALBF.QPN.Valuation
