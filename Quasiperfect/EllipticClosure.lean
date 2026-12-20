import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import NumberTheory.Attributes
import NumberTheory.QuadFormNeg2
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.QuadFormNeg2Bridge

/-!
# Unconditional Elliptic / `ℤ[√(-2)]` Infinite-Tail Closure and Reduction

Combines the `ℤ[√(-2)]` norm-split factorization (`qpn_zsqrtd_norm_split` in
`Quasiperfect/QuadFormNeg2Bridge.lean`) with the universal `p`-adic cofactor identity
(`qpn_cofactor_identity_exact` and `qpn_cofactor_pow_dvd` in
`Quasiperfect/CofactorIdentity.lean`) to prove unconditional, kernel-verified
infinite-tail closure and reduction theorems without any conditional hypotheses:

1. **One-prime infinite-tail closure** (`qpn_one_prime_tail_norm_split_cofactor`,
   `qpn_one_prime_tail_finite`, `qpn_one_prime_tail_closure_of_finite_check`):
   for a fixed exact prefix `m₀² ‖ N` with `N = m₀² * p^(2a)` (`a ≥ 1`, `gcd(m₀, p) = 1`),
   coupling `σ(m₀²) ∣ 2(m₀ p^a)² + 1` with `p^(2a) ∣ σ(m₀²) + p - 1` yields the effective
   bounds `p * (p - 1) < σ(m₀²)` and `p^(2a) < 2 * σ(m₀²)`, proving unconditional finiteness
   and reducing one-prime infinite-tail refutation to a finite kernel-checkable set.
2. **Two-prime infinite-tail reduction** (`qpn_two_prime_tail_norm_split_reduction`,
   `qpn_two_prime_tail_subcritical_q_bound`, `qpn_two_prime_tail_fixed_first_prime_finite`):
   for `N = m₀² * p^(2a) * q^(2b)` (`p ≠ q` prime, `a, b ≥ 1`, `gcd(m₀, p q) = 1`),
   isolates the exact `ℤ[√(-2)]` norm equation
   `z * w = 1 + (m₀ p^a q^b)√(-2)` with `z.norm = σ(m₀²)` and
   `w.norm = σ(p^(2a)) * σ(q^(2b))`, pairs it with the coupled cofactor divisibilities for
   `p^(2a)` and `q^(2b)`, proves the unconditional smaller-prime bound
   `(2 m₀² - σ(m₀²)) * p < 4 m₀²` (for `p ≤ q`), the sub-critical `q` bound when
   `2 m₀² (p - 1) > σ(m₀²) * p`, and unconditional finiteness of the second-prime tail for
   every fixed `(m₀, p, a)`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.EllipticClosure

open UALBF
open NumberTheory.QuadFormNeg2
open UALBF.QPN.BasicProperties
open UALBF.QPN.CofactorIdentity
open UALBF.QPN.QuadFormNeg2Bridge

/-! ### Auxiliary Exact-Valuation and Abundancy Lemmas -/

private lemma exactVal_of_coprime_mul {r p k : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime r p) :
    ExactValuation p k (r * p ^ k) := by
  refine ⟨dvd_mul_left (p ^ k) r, ?_⟩
  intro hnext
  rw [pow_succ] at hnext
  have hpk_pos : 0 < p ^ k := Nat.pow_pos hp.pos
  rcases hnext with ⟨m, hm⟩
  have hr_eq : r = p * m := by
    have hmul : p ^ k * r = p ^ k * (p * m) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hpk_pos hmul
  have hp_dvd_r : p ∣ r := ⟨m, hr_eq⟩
  exact hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hp_dvd_r dvd_rfl)

private lemma prime_pow_factorization_eq {r p k : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hcop : Nat.Coprime r p) :
    (r * p ^ k).factorization p = k := by
  have hr_ne : r ≠ 0 := Nat.ne_of_gt hr
  have hpk_ne : p ^ k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hp.pos)
  rw [Nat.factorization_mul hr_ne hpk_ne, Finsupp.add_apply, hp.factorization_pow,
    Finsupp.single_eq_same]
  have hp_not_dvd : ¬ (p ∣ r) := (Nat.Prime.coprime_iff_not_dvd hp).mp hcop.symm
  rw [Nat.factorization_eq_zero_of_not_dvd hp_not_dvd, zero_add]

private lemma sigma_prime_pow_mul_pred_lt {p k : ℕ} (hp : p.Prime) :
    (p - 1) * sigma (p ^ k) < p * p ^ k := by
  have hgeom := pred_mul_sigma_prime_pow_add_one hp k
  rw [pow_succ, mul_comm (p ^ k) p] at hgeom
  omega

/-! ### Part 1: One-Prime Infinite-Tail Closure (`N = m₀² * p^(2a)`) -/

/-- **One-Prime Infinite-Tail Norm-Split + Cofactor Closure Theorem**:
    for a fixed exact prefix `m₀² ‖ N` with `N = m₀² * p^(2a)` (`p` prime, `1 ≤ a`,
    `Nat.Coprime m₀ p`), combines `qpn_zsqrtd_norm_split` with `qpn_cofactor_identity_exact`
    and `qpn_cofactor_pow_dvd` to establish:
    1. the `ℤ[√(-2)]` norm-split factorization of `D = σ(m₀²)` inside `1 + (m₀ p^a)√(-2)`,
    2. the norm-split divisibility `σ(m₀²) ∣ 2 * (m₀ * p ^ a) ^ 2 + 1`,
    3. the exact cofactor identity `(σ(m₀²) * p - 2 * m₀² * (p - 1)) * p^(2a) = σ(m₀²) + p - 1`,
    4. the cofactor divisibility `p^(2a) ∣ σ(m₀²) + p - 1`, and
    5. the effective tail bounds `p * (p - 1) < σ(m₀²)` and `p^(2a) < 2 * σ(m₀²)`. -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_norm_split_cofactor {m₀ p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hcop : Nat.Coprime m₀ p)
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a))) :
    (∃ z : Zsqrtd (-2),
      z.norm = (sigma (m₀ ^ 2) : ℤ) ∧
      z ∣ (⟨1, ((m₀ * p ^ a : ℕ) : ℤ)⟩ : Zsqrtd (-2)) ∧
      star z ∣ (⟨1, -((m₀ * p ^ a : ℕ) : ℤ)⟩ : Zsqrtd (-2)) ∧
      IsRelPrime z (star z)) ∧
    sigma (m₀ ^ 2) ∣ 2 * (m₀ * p ^ a) ^ 2 + 1 ∧
    (sigma (m₀ ^ 2) * p - 2 * m₀ ^ 2 * (p - 1)) * p ^ (2 * a) = sigma (m₀ ^ 2) + p - 1 ∧
    p ^ (2 * a) ∣ sigma (m₀ ^ 2) + p - 1 ∧
    p * (p - 1) < sigma (m₀ ^ 2) ∧
    p ^ (2 * a) < 2 * sigma (m₀ ^ 2) := by
  have hpow_sq : p ^ (2 * a) = (p ^ a) ^ 2 := by rw [← pow_mul, mul_comm]
  have h_qpn_sq : IsQuasiperfect (m₀ ^ 2 * (p ^ a) ^ 2) := hpow_sq ▸ h_qpn
  have hcop_pa : Nat.Coprime m₀ (p ^ a) := hcop.pow_right a
  have hnorm := qpn_zsqrtd_norm_split h_qpn_sq hcop_pa
  have hdvd_norm := (qpn_prefix_sq_sigma_dvd_two_mul_sq_add_one h_qpn_sq hcop_pa).1
  have hm0_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    rw [hm0] at h_qpn
    have := h_qpn.1
    simp at this
  have hm0_sq_pos : 0 < m₀ ^ 2 := Nat.pow_pos hm0_pos
  have hcop_sq : Nat.Coprime (m₀ ^ 2) p := hcop.pow_left 2
  have h_exact : ExactValuation p (2 * a) (m₀ ^ 2 * p ^ (2 * a)) :=
    exactVal_of_coprime_mul hp hcop_sq
  have hdiv : m₀ ^ 2 * p ^ (2 * a) / p ^ (2 * a) = m₀ ^ 2 :=
    Nat.mul_div_cancel (m₀ ^ 2) (Nat.pow_pos hp.pos)
  have hid := qpn_cofactor_identity_exact h_qpn hp h_exact
  dsimp only at hid
  rw [hdiv] at hid
  have hp_mem : p ∈ (m₀ ^ 2 * p ^ (2 * a)).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, Nat.ne_of_gt h_qpn.1⟩
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) (m₀ ^ 2)
  have hfac_eq : (m₀ ^ 2 * p ^ (2 * a)).factorization p = 2 * a :=
    prime_pow_factorization_eq hp hm0_sq_pos hcop_sq
  have h_dvd_pow_raw := qpn_cofactor_pow_dvd h_qpn hp_mem
  dsimp only at h_dvd_pow_raw
  have h2a_div : 2 * ((m₀ ^ 2 * p ^ (2 * a)).factorization p / 2) = 2 * a := by
    rw [hfac_eq]; omega
  rw [h2a_div, hdiv] at h_dvd_pow_raw
  have hle_pow := qpn_cofactor_pow_le_sigma_add_pred h_qpn hp h_exact
  dsimp only at hle_pow
  rw [hdiv] at hle_pow
  have hp2 : 2 ≤ p := hp.two_le
  have hp_sq_le : p ^ 2 ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega)
  have hp_mul_pred : p * (p - 1) + p = p ^ 2 := by
    have : p * (p - 1) + p = p * ((p - 1) + 1) := by ring
    rw [this, Nat.sub_add_cancel (by omega), pow_two]
  have h_p_bound : p * (p - 1) < sigma (m₀ ^ 2) := by omega
  have h_p_lt_D : p ≤ sigma (m₀ ^ 2) := by
    have : p ≤ p * (p - 1) := Nat.le_mul_of_pos_right p (by omega)
    omega
  have h_pow_lt : p ^ (2 * a) < 2 * sigma (m₀ ^ 2) := by omega
  exact ⟨hnorm, hdvd_norm, hid, h_dvd_pow_raw, h_p_bound, h_pow_lt⟩

/-- **Unconditional One-Prime Infinite-Tail Finiteness**:
    for any fixed prefix `m₀`, the set of prime-exponent pairs `(p, a)` (`a ≥ 1`,
    `Nat.Coprime m₀ p`) such that `m₀² * p^(2a)` is quasiperfect is finite, explicitly
    contained in `[0, σ(m₀²)] × [0, 2 * σ(m₀²)]`. -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_finite (m₀ : ℕ) :
    Set.Finite { pa : ℕ × ℕ |
      pa.1.Prime ∧ 1 ≤ pa.2 ∧ Nat.Coprime m₀ pa.1 ∧
      IsQuasiperfect (m₀ ^ 2 * pa.1 ^ (2 * pa.2)) } := by
  set D := sigma (m₀ ^ 2)
  refine ((Finset.range (D + 1) ×ˢ Finset.range (2 * D + 1)).finite_toSet).subset ?_
  intro ⟨p, a⟩ ⟨hp, ha, hcop, h_qpn⟩
  dsimp only at hp ha hcop h_qpn
  obtain ⟨_, _, _, _, hp_bound, hpow_lt⟩ :=
    qpn_one_prime_tail_norm_split_cofactor hp ha hcop h_qpn
  have hp2 : 2 ≤ p := hp.two_le
  have hp_le_D : p ≤ D := by
    have : p ≤ p * (p - 1) := Nat.le_mul_of_pos_right p (by omega)
    omega
  have ha_lt_pow : a < p ^ (2 * a) := by
    calc a ≤ 2 * a := by omega
      _ < 2 ^ (2 * a) := Nat.lt_two_pow_self
      _ ≤ p ^ (2 * a) := Nat.pow_le_pow_left hp2 (2 * a)
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
  exact ⟨by omega, by omega⟩

/-- **One-Prime Infinite-Tail Finite-Box Closure Principle**:
    reduces ruling out the entire infinite one-prime tail `N = m₀² * p^(2a)` (`a ≥ 1`,
    `Nat.Coprime m₀ p`) to checking only the finite set of pairs `(p, a)` satisfying
    `p * (p - 1) < σ(m₀²)`, `p^(2a) ∣ σ(m₀²) + p - 1`, and
    `σ(m₀²) ∣ 2 * (m₀ * p^a)² + 1`. -/
@[ualbf_core_theorem]
theorem qpn_one_prime_tail_closure_of_finite_check {m₀ : ℕ}
    (hfinite : ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime m₀ p →
      p * (p - 1) < sigma (m₀ ^ 2) →
      p ^ (2 * a) ∣ sigma (m₀ ^ 2) + p - 1 →
      sigma (m₀ ^ 2) ∣ 2 * (m₀ * p ^ a) ^ 2 + 1 →
      ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a))) :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime m₀ p →
      ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a)) := by
  intro p a hp ha hcop h_qpn
  obtain ⟨_, hdvd_norm, _, hdvd_cof, hp_bound, _⟩ :=
    qpn_one_prime_tail_norm_split_cofactor hp ha hcop h_qpn
  exact hfinite p a hp ha hcop hp_bound hdvd_cof hdvd_norm h_qpn

/-! ### Part 2: Two-Prime Infinite-Tail Reduction (`N = m₀² * p^(2a) * q^(2b)`) -/

private lemma two_prime_euler_ineq {m₀ p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop_p : Nat.Coprime m₀ p) (hcop_q : Nat.Coprime m₀ q)
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    2 * m₀ ^ 2 * (p - 1) * (q - 1) < sigma (m₀ ^ 2) * p * q := by
  set N := m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)
  have hm0_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    have hN0 : N = 0 := by simp [N, hm0]
    have := h_qpn.1
    omega
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_m0_pq : Nat.Coprime (m₀ ^ 2) (p ^ (2 * a) * q ^ (2 * b)) :=
    ((hcop_p.pow_left 2).pow_right (2 * a)).mul_right ((hcop_q.pow_left 2).pow_right (2 * b))
  have hcop_pa_qb : Nat.Coprime (p ^ (2 * a)) (q ^ (2 * b)) :=
    (hcop_pq.pow_left (2 * a)).pow_right (2 * b)
  have hsigma_N : sigma N = sigma (m₀ ^ 2) * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b))) := by
    have hN_assoc : N = m₀ ^ 2 * (p ^ (2 * a) * q ^ (2 * b)) := by simp [N, mul_assoc]
    rw [hN_assoc]
    unfold sigma
    rw [Nat.Coprime.sum_divisors_mul hcop_m0_pq, Nat.Coprime.sum_divisors_mul hcop_pa_qb]
  have hsp := sigma_prime_pow_mul_pred_lt hp (k := 2 * a)
  have hsq := sigma_prime_pow_mul_pred_lt hq (k := 2 * b)
  have hqpn_gt : 2 * N < sigma N := by have := h_qpn.2; omega
  have hD_pos : 0 < sigma (m₀ ^ 2) := one_le_sigma (Nat.pow_pos hm0_pos)
  have hprod_lt : (p - 1) * sigma (p ^ (2 * a)) * ((q - 1) * sigma (q ^ (2 * b))) <
      (p * p ^ (2 * a)) * (q * q ^ (2 * b)) :=
    Nat.mul_lt_mul'' hsp hsq
  have hstep1 : 2 * N * (p - 1) * (q - 1) < sigma N * (p - 1) * (q - 1) := by
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have hq1 : 0 < q - 1 := by have := hq.two_le; omega
    have := Nat.mul_lt_mul_of_pos_right hqpn_gt (Nat.mul_pos hp1 hq1)
    linarith
  have hstep2 : sigma N * (p - 1) * (q - 1) <
      sigma (m₀ ^ 2) * p * q * (p ^ (2 * a) * q ^ (2 * b)) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hprod_lt hD_pos
    rw [hsigma_N]
    have h1 : sigma (m₀ ^ 2) * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b))) * (p - 1) * (q - 1) =
        sigma (m₀ ^ 2) * ((p - 1) * sigma (p ^ (2 * a)) * ((q - 1) * sigma (q ^ (2 * b)))) := by
      ring
    have h2 : sigma (m₀ ^ 2) * ((p * p ^ (2 * a)) * (q * q ^ (2 * b))) =
        sigma (m₀ ^ 2) * p * q * (p ^ (2 * a) * q ^ (2 * b)) := by
      ring
    linarith
  have hcomb : (2 * m₀ ^ 2 * (p - 1) * (q - 1)) * (p ^ (2 * a) * q ^ (2 * b)) <
      (sigma (m₀ ^ 2) * p * q) * (p ^ (2 * a) * q ^ (2 * b)) := by
    have hN_lhs : 2 * N * (p - 1) * (q - 1) =
        (2 * m₀ ^ 2 * (p - 1) * (q - 1)) * (p ^ (2 * a) * q ^ (2 * b)) := by
      simp [N]; ring
    omega
  exact Nat.lt_of_mul_lt_mul_right hcomb

private lemma smaller_prime_bound_of_euler {m₀ D p q : ℕ}
    (hp : 2 ≤ p) (hpleq : p ≤ q) (hD_lt : D < 2 * m₀ ^ 2)
    (h_euler : 2 * m₀ ^ 2 * (p - 1) * (q - 1) < D * p * q) :
    (2 * m₀ ^ 2 - D) * p < 4 * m₀ ^ 2 := by
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have h_euler_z :
      (2 : ℤ) * (m₀ : ℤ) ^ 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1) < (D : ℤ) * (p : ℤ) * (q : ℤ) := by
    zify [hp1, hq1] at h_euler
    exact h_euler
  have hp_z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
  have hpq_z : (p : ℤ) ≤ (q : ℤ) := by exact_mod_cast hpleq
  have h_rel : ((p : ℤ) - 1) * (q : ℤ) ≤ (p : ℤ) * ((q : ℤ) - 1) := by nlinarith
  have h_sq_q :
      (2 : ℤ) * (m₀ : ℤ) ^ 2 * ((p : ℤ) - 1) ^ 2 * (q : ℤ) <
        (D : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) := by
    have hm_nonneg : (0 : ℤ) ≤ 2 * (m₀ : ℤ) ^ 2 * ((p : ℤ) - 1) :=
      mul_nonneg (by positivity) (by linarith)
    have h1 : 2 * (m₀ : ℤ) ^ 2 * ((p : ℤ) - 1) * (((p : ℤ) - 1) * (q : ℤ)) ≤
        2 * (m₀ : ℤ) ^ 2 * ((p : ℤ) - 1) * ((p : ℤ) * ((q : ℤ) - 1)) :=
      mul_le_mul_of_nonneg_left h_rel hm_nonneg
    have h2 : 2 * (m₀ : ℤ) ^ 2 * ((p : ℤ) - 1) * ((p : ℤ) * ((q : ℤ) - 1)) <
        (D : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) := by
      have hp_pos : (0 : ℤ) < (p : ℤ) := by linarith
      have hmul := mul_lt_mul_of_pos_right h_euler_z hp_pos
      linarith
    linarith
  have h_sq :
      (2 : ℤ) * (m₀ : ℤ) ^ 2 * ((p : ℤ) - 1) ^ 2 < (D : ℤ) * (p : ℤ) ^ 2 := by
    have hq_pos : (0 : ℤ) < (q : ℤ) := by linarith
    exact lt_of_mul_lt_mul_right h_sq_q (le_of_lt hq_pos)
  have h_lin :
      ((2 : ℤ) * (m₀ : ℤ) ^ 2 - (D : ℤ)) * (p : ℤ) * (p : ℤ) <
        4 * (m₀ : ℤ) ^ 2 * (p : ℤ) := by
    have h_m_nonneg : (0 : ℤ) ≤ 2 * (m₀ : ℤ) ^ 2 := by positivity
    linarith
  have h_cancel :
      ((2 : ℤ) * (m₀ : ℤ) ^ 2 - (D : ℤ)) * (p : ℤ) < 4 * (m₀ : ℤ) ^ 2 := by
    have hp_pos : (0 : ℤ) < (p : ℤ) := by linarith
    exact lt_of_mul_lt_mul_right h_lin (le_of_lt hp_pos)
  zify [le_of_lt hD_lt]
  exact h_cancel

/-- **Two-Prime Infinite-Tail Norm-Split & Cofactor Reduction Theorem**:
    for `N = m₀² * p^(2a) * q^(2b)` quasiperfect (`p ≠ q` prime, `p ≤ q`, `1 ≤ a`, `1 ≤ b`,
    `Nat.Coprime m₀ p`, `Nat.Coprime m₀ q`), couples `qpn_zsqrtd_norm_split` with
    `qpn_cofactor_identity_exact` and `qpn_cofactor_pow_dvd` on both primes to prove:
    1. the exact `ℤ[√(-2)]` norm equation `z * w = 1 + (m₀ p^a q^b)√(-2)` with
       `z.norm = σ(m₀²)` and `w.norm = σ(p^(2a)) * σ(q^(2b))` (`IsRelPrime z (star z)`),
    2. the coupled cofactor divisibilities
       `p^(2a) ∣ σ(m₀²) * σ(q^(2b)) + p - 1` and `q^(2b) ∣ σ(m₀²) * σ(p^(2a)) + q - 1`,
    3. the coupled mutual prime-power bounds
       `p^(2a) < 2 * m₀² * q^(2b) + p` and `q^(2b) < 2 * m₀² * p^(2a) + q`, and
    4. the unconditional smaller-prime upper bound
       `σ(m₀²) < 2 * m₀²` and `(2 * m₀² - σ(m₀²)) * p < 4 * m₀²`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_norm_split_reduction {m₀ p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpleq : p ≤ q)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop_p : Nat.Coprime m₀ p) (hcop_q : Nat.Coprime m₀ q)
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    (∃ z w : Zsqrtd (-2),
      z.norm = (sigma (m₀ ^ 2) : ℤ) ∧
      w.norm = ((sigma (p ^ (2 * a)) * sigma (q ^ (2 * b)) : ℕ) : ℤ) ∧
      z * w = (⟨1, ((m₀ * (p ^ a * q ^ b) : ℕ) : ℤ)⟩ : Zsqrtd (-2)) ∧
      IsRelPrime z (star z)) ∧
    p ^ (2 * a) ∣ sigma (m₀ ^ 2) * sigma (q ^ (2 * b)) + p - 1 ∧
    q ^ (2 * b) ∣ sigma (m₀ ^ 2) * sigma (p ^ (2 * a)) + q - 1 ∧
    p ^ (2 * a) < 2 * m₀ ^ 2 * q ^ (2 * b) + p ∧
    q ^ (2 * b) < 2 * m₀ ^ 2 * p ^ (2 * a) + q ∧
    sigma (m₀ ^ 2) < 2 * m₀ ^ 2 ∧
    (2 * m₀ ^ 2 - sigma (m₀ ^ 2)) * p < 4 * m₀ ^ 2 := by
  set N := m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)
  have hm0_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    have hN0 : N = 0 := by simp [N, hm0]
    have := h_qpn.1
    omega
  have hm0_sq_pos : 0 < m₀ ^ 2 := Nat.pow_pos hm0_pos
  have hp_pow_pos : 0 < p ^ (2 * a) := Nat.pow_pos hp.pos
  have hq_pow_pos : 0 < q ^ (2 * b) := Nat.pow_pos hq.pos
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_m1 : Nat.Coprime m₀ (p ^ a * q ^ b) :=
    (hcop_p.pow_right a).mul_right (hcop_q.pow_right b)
  have hN_sq : N = m₀ ^ 2 * (p ^ a * q ^ b) ^ 2 := by
    simp only [N]
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2, mul_assoc]
  have h_qpn_sq : IsQuasiperfect (m₀ ^ 2 * (p ^ a * q ^ b) ^ 2) := hN_sq ▸ h_qpn
  -- 1. Z[sqrt(-2)] norm-split equation
  obtain ⟨z, hz_norm, hz_dvd, _, hz_rel⟩ := qpn_zsqrtd_norm_split h_qpn_sq hcop_m1
  rcases hz_dvd with ⟨w, hw⟩
  have hcop_m0_pq : Nat.Coprime (m₀ ^ 2) (p ^ (2 * a) * q ^ (2 * b)) :=
    ((hcop_p.pow_left 2).pow_right (2 * a)).mul_right ((hcop_q.pow_left 2).pow_right (2 * b))
  have hcop_pa_qb : Nat.Coprime (p ^ (2 * a)) (q ^ (2 * b)) :=
    (hcop_pq.pow_left (2 * a)).pow_right (2 * b)
  have hsigma_N : sigma N = sigma (m₀ ^ 2) * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b))) := by
    have hN_assoc : N = m₀ ^ 2 * (p ^ (2 * a) * q ^ (2 * b)) := by simp [N, mul_assoc]
    rw [hN_assoc]
    unfold sigma
    rw [Nat.Coprime.sum_divisors_mul hcop_m0_pq, Nat.Coprime.sum_divisors_mul hcop_pa_qb]
  have hw_norm : w.norm = ((sigma (p ^ (2 * a)) * sigma (q ^ (2 * b)) : ℕ) : ℤ) := by
    have hnorm_eq : (⟨1, ((m₀ * (p ^ a * q ^ b) : ℕ) : ℤ)⟩ : Zsqrtd (-2)).norm =
        z.norm * w.norm := by
      rw [hw, Zsqrtd.norm_mul]
    have hlhs : (⟨1, ((m₀ * (p ^ a * q ^ b) : ℕ) : ℤ)⟩ : Zsqrtd (-2)).norm =
        ((2 * N + 1 : ℕ) : ℤ) := by
      simp only [Zsqrtd.norm, hN_sq]
      push_cast
      ring
    have hqpn_z : ((2 * N + 1 : ℕ) : ℤ) =
        (sigma (m₀ ^ 2) : ℤ) * ((sigma (p ^ (2 * a)) * sigma (q ^ (2 * b)) : ℕ) : ℤ) := by
      have h2 := h_qpn.2
      rw [hsigma_N] at h2
      exact_mod_cast h2.symm
    have hD_pos : (0 : ℤ) < (sigma (m₀ ^ 2) : ℤ) := by
      exact_mod_cast one_le_sigma hm0_sq_pos
    rw [hlhs, hz_norm, hqpn_z] at hnorm_eq
    exact mul_left_cancel₀ (ne_of_gt hD_pos) hnorm_eq.symm
  -- 2. Coupled cofactor divisibilities and bounds for p^(2a) and q^(2b)
  have hN_rp : N = (m₀ ^ 2 * q ^ (2 * b)) * p ^ (2 * a) := by simp [N]; ring
  have hcop_rp : Nat.Coprime (m₀ ^ 2 * q ^ (2 * b)) p :=
    (hcop_p.pow_left 2).mul_left (hcop_pq.symm.pow_left (2 * b))
  have h_exact_p : ExactValuation p (2 * a) N := by
    rw [hN_rp]
    exact exactVal_of_coprime_mul hp hcop_rp
  have hdiv_p : N / p ^ (2 * a) = m₀ ^ 2 * q ^ (2 * b) := by
    rw [hN_rp, Nat.mul_div_cancel _ hp_pow_pos]
  have hsigma_rp : sigma (m₀ ^ 2 * q ^ (2 * b)) = sigma (m₀ ^ 2) * sigma (q ^ (2 * b)) := by
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul ((hcop_q.pow_left 2).pow_right (2 * b))
  have hp_mem : p ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, Nat.ne_of_gt h_qpn.1⟩
    rw [hN_rp]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  have hfac_p : N.factorization p = 2 * a := by
    rw [hN_rp]
    exact prime_pow_factorization_eq hp (Nat.mul_pos hm0_sq_pos hq_pow_pos) hcop_rp
  have hdvd_p : p ^ (2 * a) ∣ sigma (m₀ ^ 2) * sigma (q ^ (2 * b)) + p - 1 := by
    have hraw := qpn_cofactor_pow_dvd h_qpn hp_mem
    dsimp only at hraw
    have h2a_div : 2 * (N.factorization p / 2) = 2 * a := by rw [hfac_p]; omega
    rw [h2a_div, hdiv_p, hsigma_rp] at hraw
    exact hraw
  have hlin_p := qpn_cofactor_pow_lt_two_mul_cofactor_add_prime h_qpn hp ha h_exact_p
  dsimp only at hlin_p
  rw [hdiv_p] at hlin_p
  have hp_lt_q : p ^ (2 * a) < 2 * m₀ ^ 2 * q ^ (2 * b) + p := by
    have := lt_of_le_of_lt hlin_p.1 hlin_p.2
    linarith
  have hN_rq : N = (m₀ ^ 2 * p ^ (2 * a)) * q ^ (2 * b) := by simp [N]
  have hcop_rq : Nat.Coprime (m₀ ^ 2 * p ^ (2 * a)) q :=
    (hcop_q.pow_left 2).mul_left (hcop_pq.pow_left (2 * a))
  have h_exact_q : ExactValuation q (2 * b) N := by
    rw [hN_rq]
    exact exactVal_of_coprime_mul hq hcop_rq
  have hdiv_q : N / q ^ (2 * b) = m₀ ^ 2 * p ^ (2 * a) := by
    rw [hN_rq, Nat.mul_div_cancel _ hq_pow_pos]
  have hsigma_rq : sigma (m₀ ^ 2 * p ^ (2 * a)) = sigma (m₀ ^ 2) * sigma (p ^ (2 * a)) := by
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul ((hcop_p.pow_left 2).pow_right (2 * a))
  have hq_mem : q ∈ N.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, Nat.ne_of_gt h_qpn.1⟩
    rw [hN_rq]
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hfac_q : N.factorization q = 2 * b := by
    rw [hN_rq]
    exact prime_pow_factorization_eq hq (Nat.mul_pos hm0_sq_pos hp_pow_pos) hcop_rq
  have hdvd_q : q ^ (2 * b) ∣ sigma (m₀ ^ 2) * sigma (p ^ (2 * a)) + q - 1 := by
    have hraw := qpn_cofactor_pow_dvd h_qpn hq_mem
    dsimp only at hraw
    have h2b_div : 2 * (N.factorization q / 2) = 2 * b := by rw [hfac_q]; omega
    rw [h2b_div, hdiv_q, hsigma_rq] at hraw
    exact hraw
  have hlin_q := qpn_cofactor_pow_lt_two_mul_cofactor_add_prime h_qpn hq hb h_exact_q
  dsimp only at hlin_q
  rw [hdiv_q] at hlin_q
  have hq_lt_p : q ^ (2 * b) < 2 * m₀ ^ 2 * p ^ (2 * a) + q := by
    have := lt_of_le_of_lt hlin_q.1 hlin_q.2
    linarith
  -- 3. Unconditional smaller-prime bound from Euler abundancy
  have htail_gt1 : 1 < p ^ (2 * a) * q ^ (2 * b) := by
    have hp1 : 1 < p ^ (2 * a) := by
      calc 1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega)
    calc 1 < p ^ (2 * a) := hp1
      _ ≤ p ^ (2 * a) * q ^ (2 * b) := Nat.le_mul_of_pos_right _ hq_pow_pos
  have hD_lt : sigma (m₀ ^ 2) < 2 * m₀ ^ 2 :=
    qpn_proper_unitary_sigma_lt_two_mul h_qpn hm0_sq_pos htail_gt1
      (by simp [N, mul_assoc]) hcop_m0_pq
  have h_euler : 2 * m₀ ^ 2 * (p - 1) * (q - 1) < sigma (m₀ ^ 2) * p * q :=
    two_prime_euler_ineq hp hq hpq hcop_p hcop_q h_qpn
  have hp_bound : (2 * m₀ ^ 2 - sigma (m₀ ^ 2)) * p < 4 * m₀ ^ 2 :=
    smaller_prime_bound_of_euler hp.two_le hpleq hD_lt h_euler
  exact ⟨⟨z, w, hz_norm, hw_norm, hw.symm, hz_rel⟩,
    hdvd_p, hdvd_q, hp_lt_q, hq_lt_p, hD_lt, hp_bound⟩

/-- **Sub-Critical Second-Prime Bound**:
    in a two-prime tail `N = m₀² * p^(2a) * q^(2b)`, whenever the first prime `p` leaves the
    prefix strictly deficient in the Euler limit (`sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1)`),
    the second prime `q` is explicitly bounded by
    `(2 * m₀² * (p - 1) - σ(m₀²) * p) * q < 2 * m₀² * (p - 1)`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_q_bound {m₀ p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop_p : Nat.Coprime m₀ p) (hcop_q : Nat.Coprime m₀ q)
    (hsub : sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1))
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    (2 * m₀ ^ 2 * (p - 1) - sigma (m₀ ^ 2) * p) * q < 2 * m₀ ^ 2 * (p - 1) := by
  have h_euler := two_prime_euler_ineq hp hq hpq hcop_p hcop_q h_qpn
  have hq1 : 1 ≤ q := hq.one_le
  zify [le_of_lt hsub, hq1]
  zify [hq1] at h_euler
  linarith

/-- **Two-Prime Tail Finiteness for Any Fixed First Prime Power**:
    for any fixed prefix `m₀` and first prime power `p^(2a)` (`p` prime, `Nat.Coprime m₀ p`),
    the set of second-prime tail extensions `(q, b)` (`b ≥ 1`, `q ≠ p`, `Nat.Coprime m₀ q`)
    making `m₀² * p^(2a) * q^(2b)` quasiperfect is finite. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_fixed_first_prime_finite (m₀ p a : ℕ) (hp : p.Prime) :
    Set.Finite { qb : ℕ × ℕ |
      qb.1.Prime ∧ qb.1 ≠ p ∧ 1 ≤ qb.2 ∧ Nat.Coprime m₀ qb.1 ∧
      IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * qb.1 ^ (2 * qb.2)) } := by
  refine (qpn_one_prime_tail_finite (m₀ * p ^ a)).subset ?_
  intro ⟨q, b⟩ ⟨hq, hqp, hb, hcop_q, h_qpn⟩
  refine ⟨hq, hb, ?_, ?_⟩
  · have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hqp)
    exact hcop_q.mul_left (hcop_pq.pow_left a)
  · have heq : (m₀ * p ^ a) ^ 2 * q ^ (2 * b) = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
      rw [mul_pow, ← pow_mul, mul_comm a 2]
    rwa [heq]

end UALBF.QPN.EllipticClosure
