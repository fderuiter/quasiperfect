import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import NumberTheory.Attributes
import NumberTheory.Basic

/-!
# Core Divisor-Sum Identities, Bounds, and Prime-Power GCD Theorem

Canonical Layer 1 divisor-sum (`σ`) API with zero domain-specific hypotheses:
- Prime-power geometric series (`sigma_pp_eq_geom`, `pred_mul_sigma_prime_pow_add_one`,
  `sigma_pp_mul_sub_one`, `sigma_pp_div`, `sigma_pp_lt_euler`, `sigma_pp_mono`)
- Multiplicativity (`sigma_eq_prod_primeFactors`, `sigma_prime_pow_dvd_sigma`)
- Lower bounds (`self_le_sigma`, `sigma_ge_self`, `one_le_sigma`, `add_one_le_sigma`,
  `one_lt_sigma_of_two_le`, `sigma_prime_pow_pos`, `sigma_prime_pow_ne_zero`,
  `sigma_prime_pow_ge_three_terms`)
- Prime-power divisibility and the classical gcd identity (`sigma_pp_dvd_sigma_pp_of_dvd`,
  `gcd_pow_sub_one`, `gcd_sigma_prime_pow_eq`).
-/

namespace UALBF.Pure.DivisorSum

open NumberTheory

/-! ### Prime-Power Geometric Sum & Multiplicativity -/

/-- For any prime `p` and exponent `e`, `σ(p ^ e) = ∑ i ∈ range (e + 1), p ^ i`. -/
lemma sigma_pp_eq_geom {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  unfold sigma
  exact Nat.sum_divisors_prime_pow hp

/-- Multiplicative prime-power decomposition of `σ(n)` for `n ≠ 0`. -/
@[ualbf_core_theorem]
theorem sigma_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    sigma n = ∏ p ∈ n.primeFactors, sigma (p ^ n.factorization p) := by
  have h_lhs : sigma n =
      ∏ p ∈ n.primeFactors, ∑ k ∈ Finset.range (n.factorization p + 1), p ^ k := by
    unfold sigma
    rw [Nat.sum_divisors hn]
  rw [h_lhs]
  apply Finset.prod_congr rfl
  intro p hp
  exact (sigma_pp_eq_geom (Nat.prime_of_mem_primeFactors hp)).symm

/-- For any prime `p` and exponent `e`, `0 < σ(p ^ e)`. -/
lemma sigma_prime_pow_pos {p e : ℕ} (hp : p.Prime) : 0 < sigma (p ^ e) := by
  rw [sigma_pp_eq_geom hp]
  have h0 : 0 ∈ Finset.range (e + 1) := Finset.mem_range.mpr (Nat.succ_pos e)
  have hle : p ^ 0 ≤ ∑ k ∈ Finset.range (e + 1), p ^ k :=
    Finset.single_le_sum (f := fun k => p ^ k) (fun _ _ => Nat.zero_le _) h0
  simpa using hle

/-- For any prime `p` and exponent `e`, `σ(p ^ e) ≠ 0`. -/
lemma sigma_prime_pow_ne_zero {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) ≠ 0 :=
  (sigma_prime_pow_pos hp).ne'

/-- For any nonzero `n` and prime `p`, `σ(p ^ v_p(n)) ∣ σ(n)`. -/
lemma sigma_prime_pow_dvd_sigma {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    sigma (p ^ (n.factorization p)) ∣ sigma n := by
  have hmul : n = p ^ (n.factorization p) * (n / p ^ (n.factorization p)) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
  have hcop : Nat.Coprime (p ^ (n.factorization p)) (n / p ^ (n.factorization p)) :=
    (Nat.coprime_ordCompl hp hn).pow_left (n.factorization p)
  have hsig : sigma n = sigma (p ^ (n.factorization p)) * sigma (n / p ^ (n.factorization p)) := by
    conv_lhs => rw [hmul]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop
  exact ⟨sigma (n / p ^ (n.factorization p)), hsig⟩

/-! ### Elementary Lower Bounds on `σ(n)` -/

/-- Every positive natural number `n` satisfies `n ≤ σ(n)`. -/
lemma self_le_sigma {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
  unfold sigma
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩)

/-- Every positive natural number `n` satisfies `n ≤ σ(n)` (compatibility alias for `self_le_sigma`). -/
lemma sigma_ge_self {n : ℕ} (hn : 0 < n) : n ≤ sigma n :=
  self_le_sigma hn

/-- Every positive natural number `n` satisfies `1 ≤ σ(n)` since `1 ∣ n`. -/
lemma one_le_sigma {n : ℕ} (hn : 0 < n) : 1 ≤ sigma n := by
  unfold sigma
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h1

/-- For every `n > 1`, `n + 1 ≤ σ(n)` since `1` and `n` are distinct divisors of `n`. -/
lemma add_one_le_sigma {n : ℕ} (hn : 1 < n) : n + 1 ≤ sigma n := by
  unfold sigma
  have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors_self n (by omega)
  have hne : (1 : ℕ) ≠ n := by omega
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact hn_mem
  have hsum : ∑ d ∈ ({1, n} : Finset ℕ), d ≤ ∑ d ∈ n.divisors, d :=
    Finset.sum_le_sum_of_subset hsub
  rw [Finset.sum_pair hne] at hsum
  omega

/-- For any `n ≥ 2`, `1 < σ(n)`. -/
lemma one_lt_sigma_of_two_le {n : ℕ} (hn : 2 ≤ n) : 1 < sigma n := by
  have h := add_one_le_sigma (by omega : 1 < n)
  omega

/-! ### Prime-Power Geometric Identities & Inequalities -/

/-- Exact geometric-series identity `σ(p^e) * (p - 1) = p^(e + 1) - 1` for prime `p`. -/
lemma sigma_pp_mul_sub_one {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
  rw [sigma_pp_eq_geom hp]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpow : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp1
  zify [hp1, hpow]
  have h := geom_sum_mul (p : ℤ) (e + 1)
  linarith

/-- Exact geometric-series identity `(p - 1) * σ(p^k) + 1 = p^(k + 1)` for prime `p`. -/
lemma pred_mul_sigma_prime_pow_add_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1) := by
  have h := sigma_pp_mul_sub_one (e := k) hp
  have hpow : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.one_lt.le
  rw [mul_comm] at h
  omega

/-- Exact division formula `σ(p^e) = (p^(e + 1) - 1) / (p - 1)` for prime `p`. -/
lemma sigma_pp_div {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = (p ^ (e + 1) - 1) / (p - 1) := by
  have hp_sub : 0 < p - 1 := by have := hp.two_le; omega
  have h := sigma_pp_mul_sub_one (e := e) hp
  rw [← h, Nat.mul_div_cancel _ hp_sub]

/-- Strict Euler upper bound `σ(p^e) * (p - 1) < p^e * p` for prime `p`. -/
lemma sigma_pp_lt_euler {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) * (p - 1) < p ^ e * p := by
  rw [sigma_pp_mul_sub_one hp, pow_succ]
  have hp_pos : 0 < p ^ e * p := Nat.mul_pos (Nat.pow_pos hp.pos) hp.pos
  omega

/-- Monotonicity of `σ(p^e) / p^e` in the exponent `e`:
    if `e1 ≤ e2`, then `σ(p^e1) * p^e2 ≤ p^e1 * σ(p^e2)`. -/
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

/-- Explicit formula `σ(p^2) = p * p + p + 1` for prime `p`. -/
lemma sigma_pp_eq_two {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 2) = p * p + p + 1 := by
  rw [sigma_pp_eq_geom hp]
  simp [Finset.sum_range_succ]
  ring

/-- Explicit formula `σ(p^4) = p^4 + p^3 + p^2 + p + 1` for prime `p`. -/
lemma sigma_pp_eq_four {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  rw [sigma_pp_eq_geom hp]
  simp [Finset.sum_range_succ]
  ring

/-- Top three terms lower bound: for prime `P` and `2 ≤ a`,
    `P^(a - 2) + P^(a - 1) + P^a ≤ σ(P^a)`. -/
lemma sigma_prime_pow_ge_three_terms {P a : ℕ} (hP : P.Prime) (ha : 2 ≤ a) :
    P ^ (a - 2) + P ^ (a - 1) + P ^ a ≤ sigma (P ^ a) := by
  rw [sigma_pp_eq_geom hP]
  have hsub : ({a - 2, a - 1, a} : Finset ℕ) ⊆ Finset.range (a + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset (f := fun i => P ^ i) hsub
  have h1 : a - 2 ∉ ({a - 1, a} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : a - 1 ∉ ({a} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hle
  linarith

/-! ### Prime-Power Divisibility and Classical GCD Identity -/

/-- If `a ∣ b` with `1 ≤ a` and `1 ≤ b`, then `σ(p^(a - 1)) ∣ σ(p^(b - 1))`. -/
lemma sigma_pp_dvd_sigma_pp_of_dvd {p a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hdvd : a ∣ b) :
    sigma (p ^ (a - 1)) ∣ sigma (p ^ (b - 1)) := by
  have hp_sub : 0 < p - 1 := by have := hp.two_le; omega
  have h1 : sigma (p ^ (a - 1)) * (p - 1) = p ^ a - 1 := by
    have h := sigma_pp_mul_sub_one (e := a - 1) hp
    rwa [Nat.sub_add_cancel ha] at h
  have h2 : sigma (p ^ (b - 1)) * (p - 1) = p ^ b - 1 := by
    have h := sigma_pp_mul_sub_one (e := b - 1) hp
    rwa [Nat.sub_add_cancel hb] at h
  obtain ⟨k, rfl⟩ := hdvd
  have hpow_dvd : p ^ a - 1 ∣ (p ^ a) ^ k - 1 := by
    simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ a) 1 k
  rw [← pow_mul] at hpow_dvd
  rw [← h1, ← h2] at hpow_dvd
  exact (Nat.mul_dvd_mul_iff_right hp_sub).mp hpow_dvd

/-- Classical power-difference gcd identity: for `1 ≤ p`,
    `Nat.gcd (p ^ a - 1) (p ^ b - 1) = p ^ (Nat.gcd a b) - 1`. -/
theorem gcd_pow_sub_one {p : ℕ} (hp : 1 ≤ p) (a b : ℕ) :
    Nat.gcd (p ^ a - 1) (p ^ b - 1) = p ^ (Nat.gcd a b) - 1 := by
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    simp
  | H1 a b ha ih =>
    have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
    have hpow_a : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp
    have hpow_aq : 1 ≤ p ^ (a * (b / a)) := Nat.one_le_pow _ _ hp
    have hpow_r : 1 ≤ p ^ (b % a) := Nat.one_le_pow _ _ hp
    have hpow_b : 1 ≤ p ^ b := Nat.one_le_pow _ _ hp
    have hdvd : p ^ a - 1 ∣ p ^ (a * (b / a)) - 1 := by
      rw [pow_mul]
      simpa [one_pow] using Nat.sub_dvd_pow_sub_pow (p ^ a) 1 (b / a)
    obtain ⟨t, ht⟩ := hdvd
    have hdecomp : p ^ b - 1 = (p ^ (b % a) - 1) + (t * p ^ (b % a)) * (p ^ a - 1) := by
      have h1 : p ^ b = p ^ (a * (b / a)) * p ^ (b % a) := by
        conv_lhs => rw [hdiv, pow_add]
      have h2 : p ^ (a * (b / a)) = (p ^ a - 1) * t + 1 := by omega
      zify [hpow_a, hpow_aq, hpow_r, hpow_b] at h1 h2 ⊢
      rw [h1, h2]
      ring
    rw [hdecomp, Nat.gcd_add_mul_right_right, Nat.gcd_comm, ih, ← Nat.gcd_rec]

/-- **Classical prime-power `σ` gcd identity**:
    for any prime `p` and `1 ≤ a`, `1 ≤ b`,
    `Nat.gcd (σ(p^(a - 1))) (σ(p^(b - 1))) = σ(p^(Nat.gcd a b - 1))`. -/
@[ualbf_core_theorem]
theorem gcd_sigma_prime_pow_eq {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Nat.gcd (sigma (p ^ (a - 1))) (sigma (p ^ (b - 1))) = sigma (p ^ (Nat.gcd a b - 1)) := by
  have hp_sub : 0 < p - 1 := by have := hp.two_le; omega
  have hgcd_pos : 1 ≤ Nat.gcd a b := Nat.pos_of_ne_zero (by
    intro h0
    have ha0 := (Nat.gcd_eq_zero_iff.mp h0).1
    omega)
  have hmul_a : sigma (p ^ (a - 1)) * (p - 1) = p ^ a - 1 := by
    have h := sigma_pp_mul_sub_one (e := a - 1) hp
    rwa [Nat.sub_add_cancel ha] at h
  have hmul_b : sigma (p ^ (b - 1)) * (p - 1) = p ^ b - 1 := by
    have h := sigma_pp_mul_sub_one (e := b - 1) hp
    rwa [Nat.sub_add_cancel hb] at h
  have hmul_g : sigma (p ^ (Nat.gcd a b - 1)) * (p - 1) = p ^ (Nat.gcd a b) - 1 := by
    have h := sigma_pp_mul_sub_one (e := Nat.gcd a b - 1) hp
    rwa [Nat.sub_add_cancel hgcd_pos] at h
  apply Nat.eq_of_mul_eq_mul_right hp_sub
  rw [← Nat.gcd_mul_right, hmul_a, hmul_b, hmul_g]
  exact gcd_pow_sub_one hp.one_lt.le a b

end UALBF.Pure.DivisorSum
