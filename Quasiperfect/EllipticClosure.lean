import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import NumberTheory.Attributes
import NumberTheory.QuadFormNeg2
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.PeriodicValuation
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

/-! ### Part 3: Unconditional Joint Two-Prime Closure for Sub-Critical `(m₀, p)` Pairs -/

/-- Exact balance inequality for a two-prime tail `N = m₀² * p^(2a) * q^(2b)`:
    the positive Euler excess `Δ = σ(m₀²) p q - 2 m₀² (p - 1)(q - 1) ≥ 1` forces
    at least one of the two prime powers to be effectively bounded in terms of
    `σ(m₀²)`, `p`, and `q`: `p^(2a) < 3 * σ(m₀²) * q ∨ q^(2b) < 3 * σ(m₀²) * p`. -/
@[ualbf_core_theorem]
theorem two_prime_tail_min_pow_bound {m₀ p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop_p : Nat.Coprime m₀ p) (hcop_q : Nat.Coprime m₀ q)
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    p ^ (2 * a) < 3 * sigma (m₀ ^ 2) * q ∨ q ^ (2 * b) < 3 * sigma (m₀ ^ 2) * p := by
  set N := m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)
  set D := sigma (m₀ ^ 2)
  have hm0_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    have hN0 : N = 0 := by simp [N, hm0]
    have := h_qpn.1
    omega
  have hD_pos : 1 ≤ D := one_le_sigma (Nat.pow_pos hm0_pos)
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_m0_pq : Nat.Coprime (m₀ ^ 2) (p ^ (2 * a) * q ^ (2 * b)) :=
    ((hcop_p.pow_left 2).pow_right (2 * a)).mul_right ((hcop_q.pow_left 2).pow_right (2 * b))
  have hcop_pa_qb : Nat.Coprime (p ^ (2 * a)) (q ^ (2 * b)) :=
    (hcop_pq.pow_left (2 * a)).pow_right (2 * b)
  have hsigma_N : sigma N = D * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b))) := by
    have hN_assoc : N = m₀ ^ 2 * (p ^ (2 * a) * q ^ (2 * b)) := by simp [N, mul_assoc]
    rw [hN_assoc]
    change sigma (m₀ ^ 2 * (p ^ (2 * a) * q ^ (2 * b))) =
      sigma (m₀ ^ 2) * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b)))
    unfold sigma
    rw [Nat.Coprime.sum_divisors_mul hcop_m0_pq, Nat.Coprime.sum_divisors_mul hcop_pa_qb]
  have hgp : (p - 1) * sigma (p ^ (2 * a)) + 1 = p * p ^ (2 * a) := by
    have h := pred_mul_sigma_prime_pow_add_one hp (2 * a)
    rw [pow_succ, mul_comm (p ^ (2 * a)) p] at h
    exact h
  have hgq : (q - 1) * sigma (q ^ (2 * b)) + 1 = q * q ^ (2 * b) := by
    have h := pred_mul_sigma_prime_pow_add_one hq (2 * b)
    rw [pow_succ, mul_comm (q ^ (2 * b)) q] at h
    exact h
  have h_euler : 2 * m₀ ^ 2 * (p - 1) * (q - 1) < D * p * q :=
    two_prime_euler_ineq hp hq hpq hcop_p hcop_q h_qpn
  have hp1 : 1 ≤ p := hp.one_le
  have hq1 : 1 ≤ q := hq.one_le
  set P : ℤ := ((p ^ (2 * a) : ℕ) : ℤ)
  set Q : ℤ := ((q ^ (2 * b) : ℕ) : ℤ)
  set SP : ℤ := (sigma (p ^ (2 * a)) : ℤ)
  set SQ : ℤ := (sigma (q ^ (2 * b)) : ℤ)
  have hqpn_z : (2 : ℤ) * (m₀ : ℤ) ^ 2 * P * Q + 1 = (D : ℤ) * SP * SQ := by
    have h2 := h_qpn.2
    rw [hsigma_N] at h2
    have h2' : 2 * (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) + 1 =
        D * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b))) := h2.symm
    have hcast : ((2 * (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) + 1 : ℕ) : ℤ) =
        ((D * (sigma (p ^ (2 * a)) * sigma (q ^ (2 * b))) : ℕ) : ℤ) := by exact_mod_cast h2'
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hcast
    have hm0sq : ((m₀ ^ 2 : ℕ) : ℤ) = (m₀ : ℤ) ^ 2 := by push_cast; rfl
    rw [hm0sq] at hcast
    change 2 * ((m₀ : ℤ) ^ 2 * P * Q) + 1 = (D : ℤ) * (SP * SQ) at hcast
    linarith
  have hgp_z : ((p : ℤ) - 1) * SP = (p : ℤ) * P - 1 := by
    have hcast : (((p - 1) * sigma (p ^ (2 * a)) + 1 : ℕ) : ℤ) =
        ((p * p ^ (2 * a) : ℕ) : ℤ) := by exact_mod_cast hgp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub hp1] at hcast
    change ((p : ℤ) - 1) * SP + 1 = (p : ℤ) * P at hcast
    linarith
  have hgq_z : ((q : ℤ) - 1) * SQ = (q : ℤ) * Q - 1 := by
    have hcast : (((q - 1) * sigma (q ^ (2 * b)) + 1 : ℕ) : ℤ) =
        ((q * q ^ (2 * b) : ℕ) : ℤ) := by exact_mod_cast hgq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_sub hq1] at hcast
    change ((q : ℤ) - 1) * SQ + 1 = (q : ℤ) * Q at hcast
    linarith
  set Δ : ℤ := (D : ℤ) * (p : ℤ) * (q : ℤ) - 2 * (m₀ : ℤ) ^ 2 * ((p : ℤ) - 1) * ((q : ℤ) - 1)
  have h_id_z :
      Δ * P * Q + (D : ℤ) =
        (D : ℤ) * (p : ℤ) * P + (D : ℤ) * (q : ℤ) * Q + ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    have hmul : ((p : ℤ) - 1) * ((q : ℤ) - 1) * (2 * (m₀ : ℤ) ^ 2 * P * Q + 1) =
        (D : ℤ) * (((p : ℤ) - 1) * SP) * (((q : ℤ) - 1) * SQ) := by
      calc ((p : ℤ) - 1) * ((q : ℤ) - 1) * (2 * (m₀ : ℤ) ^ 2 * P * Q + 1)
          = ((p : ℤ) - 1) * ((q : ℤ) - 1) * ((D : ℤ) * SP * SQ) := by rw [hqpn_z]
        _ = (D : ℤ) * (((p : ℤ) - 1) * SP) * (((q : ℤ) - 1) * SQ) := by ring
    rw [hgp_z, hgq_z] at hmul
    dsimp only [Δ]
    linarith
  have hΔ_ge1 : (1 : ℤ) ≤ Δ := by
    dsimp only [Δ]
    zify [hp1, hq1] at h_euler
    linarith
  by_contra hboth
  push Not at hboth
  obtain ⟨hpa_ge, hqb_ge⟩ := hboth
  have hpa_z : (3 : ℤ) * (D : ℤ) * (q : ℤ) ≤ P := by
    have h := (Nat.cast_le (α := ℤ)).mpr hpa_ge
    simpa only [P, Nat.cast_mul, Nat.cast_ofNat] using h
  have hqb_z : (3 : ℤ) * (D : ℤ) * (p : ℤ) ≤ Q := by
    have h := (Nat.cast_le (α := ℤ)).mpr hqb_ge
    simpa only [Q, Nat.cast_mul, Nat.cast_ofNat] using h
  have hD_z : (1 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD_pos
  have hp_z : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hq_z : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
  have hpa_pos : (0 : ℤ) ≤ P := Nat.cast_nonneg _
  have hqb_pos : (0 : ℤ) ≤ Q := Nat.cast_nonneg _
  have hterm1 : (3 : ℤ) * ((D : ℤ) * (p : ℤ) * P) ≤ P * Q := by
    have := mul_le_mul_of_nonneg_left hqb_z hpa_pos
    linarith
  have hterm2 : (3 : ℤ) * ((D : ℤ) * (q : ℤ) * Q) ≤ P * Q := by
    have := mul_le_mul_of_nonneg_right hpa_z hqb_pos
    linarith
  have hterm3 : (3 : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1)) < P * Q := by
    have h1 : (3 : ℤ) * (q : ℤ) ≤ P := by
      have : (3 : ℤ) * (1 : ℤ) * (q : ℤ) ≤ (3 : ℤ) * (D : ℤ) * (q : ℤ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
      linarith
    have h2 : (3 : ℤ) * (p : ℤ) ≤ Q := by
      have : (3 : ℤ) * (1 : ℤ) * (p : ℤ) ≤ (3 : ℤ) * (D : ℤ) * (p : ℤ) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        linarith
      linarith
    have h3 : (9 : ℤ) * (p : ℤ) * (q : ℤ) ≤ P * Q := by
      have hm := mul_le_mul h1 h2 (by linarith) hpa_pos
      linarith
    have h4 : ((p : ℤ) - 1) * ((q : ℤ) - 1) < (p : ℤ) * (q : ℤ) := by
      have : (0 : ℤ) < (p : ℤ) + (q : ℤ) - 1 := by linarith
      linarith [show ((p : ℤ) - 1) * ((q : ℤ) - 1) = (p : ℤ) * (q : ℤ) - ((p : ℤ) + (q : ℤ) - 1) by ring]
    have h5 : (0 : ℤ) < (p : ℤ) * (q : ℤ) := mul_pos (by linarith) (by linarith)
    linarith
  have hΔ_mul : P * Q ≤ Δ * P * Q := by
    have hprod_nn : (0 : ℤ) ≤ P * Q := mul_nonneg hpa_pos hqb_pos
    have hm := mul_le_mul_of_nonneg_right hΔ_ge1 hprod_nn
    linarith
  linarith

/-- **Unconditional Sub-Critical Two-Prime Tail Closure Above `qMin`**:
    whenever `(m₀, p)` is Euler sub-critical (`σ(m₀²) * p < 2 * m₀² * (p - 1)`) and
    `2 * m₀² * (p - 1) ≤ (2 * m₀² * (p - 1) - σ(m₀²) * p) * qMin`, no quasiperfect
    number of the form `m₀² * p^(2a) * q^(2b)` (`q ≠ p`, `qMin ≤ q`, `gcd(m₀, q) = 1`)
    exists for any `a, b ≥ 1`. In particular, setting `qMin = p + 1` closes the entire
    ordered two-prime tail (`p < q`) in O(1). -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_closure_ge {m₀ p qMin : ℕ}
    (hp : p.Prime) (hcop_p : Nat.Coprime m₀ p)
    (hsub : sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1))
    (hqMin : 2 * m₀ ^ 2 * (p - 1) ≤ (2 * m₀ ^ 2 * (p - 1) - sigma (m₀ ^ 2) * p) * qMin) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → q ≠ p → qMin ≤ q → 1 ≤ b → Nat.Coprime m₀ q →
      ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro a q b _ hq hqp hq_ge _ hcop_q h_qpn
  have hbound := qpn_two_prime_tail_subcritical_q_bound hp hq (Ne.symm hqp) hcop_p hcop_q hsub h_qpn
  have hmul : (2 * m₀ ^ 2 * (p - 1) - sigma (m₀ ^ 2) * p) * qMin ≤
      (2 * m₀ ^ 2 * (p - 1) - sigma (m₀ ^ 2) * p) * q :=
    Nat.mul_le_mul_left _ hq_ge
  omega

/-- **Unconditional Joint Two-Prime Tail Finiteness for Sub-Critical `(m₀, p)` Pairs**:
    for any fixed exact prefix `m₀` and prime `p` (`Nat.Coprime m₀ p`) in the Euler
    sub-critical regime `σ(m₀²) * p < 2 * m₀² * (p - 1)`, the entire 3-parameter set of
    two-prime tail extensions `(a, q, b)` (`1 ≤ a`, `q` prime, `q ≠ p`, `1 ≤ b`,
    `Nat.Coprime m₀ q`) such that `m₀² * p^(2a) * q^(2b)` is quasiperfect is
    unconditionally finite. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_joint_finite (m₀ p : ℕ)
    (hp : p.Prime) (hcop_p : Nat.Coprime m₀ p)
    (hsub : sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1)) :
    Set.Finite { aqb : ℕ × ℕ × ℕ |
      1 ≤ aqb.1 ∧ aqb.2.1.Prime ∧ aqb.2.1 ≠ p ∧ 1 ≤ aqb.2.2 ∧ Nat.Coprime m₀ aqb.2.1 ∧
      IsQuasiperfect (m₀ ^ 2 * p ^ (2 * aqb.1) * aqb.2.1 ^ (2 * aqb.2.2)) } := by
  set D := sigma (m₀ ^ 2)
  set Qmax := 2 * m₀ ^ 2 * (p - 1)
  set A0 := 3 * D * Qmax
  set B0 := 3 * D * p
  set S_a := (Finset.range (A0 + 1) ×ˢ Finset.range (Qmax + 1)).biUnion fun aq =>
    (Finset.range (2 * sigma ((m₀ * p ^ aq.1) ^ 2) + 1)).map
      ⟨fun b => (aq.1, aq.2, b), fun _ _ h => by injection h with _ h'; injection h'⟩
  set S_b := (Finset.range (Qmax + 1) ×ˢ Finset.range (B0 + 1)).biUnion fun qb =>
    (Finset.range (2 * sigma ((m₀ * qb.1 ^ qb.2) ^ 2) + 1)).map
      ⟨fun a => (a, qb.1, qb.2), fun _ _ h => by injection h⟩
  refine ((S_a ∪ S_b).finite_toSet).subset ?_
  intro ⟨a, q, b⟩ ⟨ha, hq, hqp, hb, hcop_q, h_qpn⟩
  dsimp only at ha hq hqp hb hcop_q h_qpn
  have hq_bound : (Qmax - D * p) * q < Qmax :=
    qpn_two_prime_tail_subcritical_q_bound hp hq (Ne.symm hqp) hcop_p hcop_q hsub h_qpn
  have hgap_pos : 1 ≤ Qmax - D * p := by
    have : D * p < Qmax := hsub
    omega
  have hq_le : q ≤ Qmax := by
    have : q ≤ (Qmax - D * p) * q := Nat.le_mul_of_pos_left q hgap_pos
    omega
  have ha_lt_pow : a < p ^ (2 * a) := by
    calc a ≤ 2 * a := by omega
      _ < 2 ^ (2 * a) := Nat.lt_two_pow_self
      _ ≤ p ^ (2 * a) := Nat.pow_le_pow_left hp.two_le (2 * a)
  have hb_lt_pow : b < q ^ (2 * b) := by
    calc b ≤ 2 * b := by omega
      _ < 2 ^ (2 * b) := Nat.lt_two_pow_self
      _ ≤ q ^ (2 * b) := Nat.pow_le_pow_left hq.two_le (2 * b)
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr (Ne.symm hqp)
  have hmin : p ^ (2 * a) < 3 * D * q ∨ q ^ (2 * b) < 3 * D * p :=
    two_prime_tail_min_pow_bound hp hq (Ne.symm hqp) hcop_p hcop_q h_qpn
  rcases hmin with hpa_lt | hqb_lt
  · have ha_le : a ≤ A0 := by
      have : 3 * D * q ≤ A0 := Nat.mul_le_mul_left (3 * D) hq_le
      omega
    have hqpn_q : IsQuasiperfect ((m₀ * p ^ a) ^ 2 * q ^ (2 * b)) := by
      have heq : (m₀ * p ^ a) ^ 2 * q ^ (2 * b) = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
        rw [mul_pow, ← pow_mul, mul_comm a 2]
      rwa [heq]
    have hcop_mpa_q : Nat.Coprime (m₀ * p ^ a) q := hcop_q.mul_left (hcop_pq.pow_left a)
    obtain ⟨_, _, _, _, _, hqb_bound⟩ :=
      qpn_one_prime_tail_norm_split_cofactor hq hb hcop_mpa_q hqpn_q
    have hb_lt : b < 2 * sigma ((m₀ * p ^ a) ^ 2) + 1 := by omega
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    left
    simp only [S_a, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨(a, q), ⟨by omega, by omega⟩, b, hb_lt, rfl⟩
  · have hb_le : b ≤ B0 := by omega
    have hqpn_p : IsQuasiperfect ((m₀ * q ^ b) ^ 2 * p ^ (2 * a)) := by
      have heq : (m₀ * q ^ b) ^ 2 * p ^ (2 * a) = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
        rw [mul_pow, ← pow_mul, mul_comm b 2]; ring
      rwa [heq]
    have hcop_mqb_p : Nat.Coprime (m₀ * q ^ b) p := hcop_p.mul_left (hcop_pq.symm.pow_left b)
    obtain ⟨_, _, _, _, _, hpa_bound⟩ :=
      qpn_one_prime_tail_norm_split_cofactor hp ha hcop_mqb_p hqpn_p
    have ha_lt : a < 2 * sigma ((m₀ * q ^ b) ^ 2) + 1 := by omega
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
    right
    simp only [S_b, Finset.mem_biUnion, Finset.mem_product, Finset.mem_range, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨(q, b), ⟨by omega, by omega⟩, a, ha_lt, rfl⟩

/-- Explicit predicate isolating the remaining **super-critical `(m₀, p)` two-prime tail gap**,
    where the Euler limit of `m₀² * p^∞` already reaches or exceeds `2`
    (`2 * m₀² * (p - 1) ≤ σ(m₀²) * p`), so `q` is not bounded uniformly in `a` by the
    Euler abundancy limit alone. For every fixed `(m₀, p, a)` slice inside this regime,
    second-prime finiteness holds unconditionally via `qpn_two_prime_tail_fixed_first_prime_finite`. -/
def IsSuperCriticalTwoPrimePrefix (m₀ p : ℕ) : Prop :=
  2 * m₀ ^ 2 * (p - 1) ≤ sigma (m₀ ^ 2) * p

/-- Structural dichotomy for any two-prime tail prefix `(m₀, p)`: either `(m₀, p)` lies in the
    Euler sub-critical regime (where `(a, q, b)` is unconditionally jointly finite by
    `qpn_two_prime_tail_subcritical_joint_finite`), or it lies in the explicitly isolated
    super-critical gap `IsSuperCriticalTwoPrimePrefix m₀ p`. -/
theorem qpn_two_prime_tail_subcritical_or_supercritical (m₀ p : ℕ) (hp : p.Prime)
    (hcop_p : Nat.Coprime m₀ p) :
    Set.Finite { aqb : ℕ × ℕ × ℕ |
      1 ≤ aqb.1 ∧ aqb.2.1.Prime ∧ aqb.2.1 ≠ p ∧ 1 ≤ aqb.2.2 ∧ Nat.Coprime m₀ aqb.2.1 ∧
      IsQuasiperfect (m₀ ^ 2 * p ^ (2 * aqb.1) * aqb.2.1 ^ (2 * aqb.2.2)) } ∨
    IsSuperCriticalTwoPrimePrefix m₀ p := by
  by_cases hsub : sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1)
  · exact Or.inl (qpn_two_prime_tail_subcritical_joint_finite m₀ p hp hcop_p hsub)
  · exact Or.inr (Nat.le_of_not_lt hsub)

/-! ### Part 4: Super-Critical Valuation-Floor Overflow & Finite Pair Closure -/

/-- Prime-power abundancy monotonicity: for any prime `p` and exponents `e ≤ k`,
    `σ(p^e) / p^e ≤ σ(p^k) / p^k`, cleared of denominators as
    `σ(p^e) * p^k ≤ σ(p^k) * p^e`. -/
lemma sigma_prime_pow_mul_le_of_le {p e k : ℕ} (hp : p.Prime) (hek : e ≤ k) :
    sigma (p ^ e) * p ^ k ≤ sigma (p ^ k) * p ^ e := by
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have he := pred_mul_sigma_prime_pow_add_one hp e
  have hk := pred_mul_sigma_prime_pow_add_one hp k
  have hpow : p ^ e ≤ p ^ k := Nat.pow_le_pow_right hp.pos hek
  have hmul : (p - 1) * (sigma (p ^ e) * p ^ k) ≤ (p - 1) * (sigma (p ^ k) * p ^ e) := by
    have h1 : (p - 1) * (sigma (p ^ e) * p ^ k) = ((p - 1) * sigma (p ^ e)) * p ^ k := by ring
    have h2 : (p - 1) * (sigma (p ^ k) * p ^ e) = ((p - 1) * sigma (p ^ k)) * p ^ e := by ring
    rw [h1, h2]
    have he' : (p - 1) * sigma (p ^ e) = p ^ (e + 1) - 1 := by omega
    have hk' : (p - 1) * sigma (p ^ k) = p ^ (k + 1) - 1 := by omega
    rw [he', hk']
    have hpe1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp.pos
    have hpk1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ _ hp.pos
    zify [hpe1, hpk1]
    have hz : ((p : ℤ) ^ e) ≤ ((p : ℤ) ^ k) := by exact_mod_cast hpow
    rw [pow_succ, pow_succ]
    nlinarith
  exact Nat.le_of_mul_le_mul_left hmul hp1

/-- **Super-Critical Valuation-Floor Overflow Refutation**:
    for any two-prime tail `N = m₀² * p^(2a) * q^(2b)` (`p ≠ q` prime, `a, b ≥ 1`,
    `gcd(m₀, p) = gcd(m₀, q) = 1`), if a proven valuation floor `e ≤ v_p(N)` forces
    `2 * (m₀² * p^e) ≤ σ(m₀² * p^e)`, then `N` cannot be quasiperfect. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_supercritical_floor_overflow {m₀ p q a b e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hb : 1 ≤ b)
    (hcop_p : Nat.Coprime m₀ p) (hcop_q : Nat.Coprime m₀ q)
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)))
    (he : e ≤ (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)).factorization p)
    (hov : 2 * (m₀ ^ 2 * p ^ e) ≤ sigma (m₀ ^ 2 * p ^ e)) :
    False := by
  have hm0_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    have := h_qpn.1
    simp [hm0] at this
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_rp : Nat.Coprime (m₀ ^ 2 * q ^ (2 * b)) p :=
    (hcop_p.pow_left 2).mul_left (hcop_pq.symm.pow_left (2 * b))
  have hN_rp : m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) = (m₀ ^ 2 * q ^ (2 * b)) * p ^ (2 * a) := by
    ring
  have hfac_p : (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)).factorization p = 2 * a := by
    rw [hN_rp]
    exact prime_pow_factorization_eq hp
      (Nat.mul_pos (Nat.pow_pos hm0_pos) (Nat.pow_pos hq.pos)) hcop_rp
  have he_le : e ≤ 2 * a := by omega
  have hcop_mp_e : Nat.Coprime (m₀ ^ 2) (p ^ e) := (hcop_p.pow_left 2).pow_right e
  have hcop_mp_2a : Nat.Coprime (m₀ ^ 2) (p ^ (2 * a)) := (hcop_p.pow_left 2).pow_right (2 * a)
  have hsig_e : sigma (m₀ ^ 2 * p ^ e) = sigma (m₀ ^ 2) * sigma (p ^ e) := by
    unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop_mp_e
  have hsig_2a : sigma (m₀ ^ 2 * p ^ (2 * a)) = sigma (m₀ ^ 2) * sigma (p ^ (2 * a)) := by
    unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop_mp_2a
  have hmono := sigma_prime_pow_mul_le_of_le hp he_le
  have hpe_pos : 0 < p ^ e := Nat.pow_pos hp.pos
  have h2a_ge : 2 * (m₀ ^ 2 * p ^ (2 * a)) ≤ sigma (m₀ ^ 2 * p ^ (2 * a)) := by
    rw [hsig_e] at hov
    rw [hsig_2a]
    apply Nat.le_of_mul_le_mul_right _ hpe_pos
    calc 2 * (m₀ ^ 2 * p ^ (2 * a)) * p ^ e
        = 2 * (m₀ ^ 2 * p ^ e) * p ^ (2 * a) := by ring
      _ ≤ sigma (m₀ ^ 2) * sigma (p ^ e) * p ^ (2 * a) := Nat.mul_le_mul_right _ hov
      _ = sigma (m₀ ^ 2) * (sigma (p ^ e) * p ^ (2 * a)) := by ring
      _ ≤ sigma (m₀ ^ 2) * (sigma (p ^ (2 * a)) * p ^ e) := Nat.mul_le_mul_left _ hmono
      _ = sigma (m₀ ^ 2) * sigma (p ^ (2 * a)) * p ^ e := by ring
  have hcop_unit : Nat.Coprime (m₀ ^ 2 * p ^ (2 * a)) (q ^ (2 * b)) :=
    ((hcop_q.pow_left 2).mul_left (hcop_pq.pow_left (2 * a))).pow_right (2 * b)
  have hqb_gt1 : 1 < q ^ (2 * b) := by
    calc 1 < q := hq.one_lt
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (2 * b) := Nat.pow_le_pow_right hq.pos (by omega)
  have hlt := qpn_proper_unitary_sigma_lt_two_mul h_qpn
    (Nat.mul_pos (Nat.pow_pos hm0_pos) (Nat.pow_pos hp.pos)) hqb_gt1 rfl hcop_unit
  omega

/-- **Relational `33 ∣ N` Super-Critical Refutation**:
    whenever `3 ∣ m₀`, `¬ (3^6 ∣ m₀)` (so `v_3(m₀²) < 12`), and `gcd(m₀, 11) = gcd(m₀, q) = 1`,
    no two-prime tail `N = m₀² * 11^(2a) * q^(2b)` (`a ≥ 1`, `q ≠ 11`) can be quasiperfect,
    directly via `UALBF.QPN.PeriodicValuation.val_3_ge_12_of_div_33`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_supercritical_div33 {m₀ q a b : ℕ}
    (hq : q.Prime) (ha : 1 ≤ a)
    (h3 : 3 ∣ m₀) (h3_lt : ¬ (3 ^ 6 ∣ m₀))
    (hcop_q : Nat.Coprime m₀ q) :
    ¬ IsQuasiperfect (m₀ ^ 2 * 11 ^ (2 * a) * q ^ (2 * b)) := by
  intro h_qpn
  have h3_dvd_N : 3 ∣ m₀ ^ 2 * 11 ^ (2 * a) * q ^ (2 * b) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow h3 (by decide)) _) _
  have h11_dvd_N : 11 ∣ m₀ ^ 2 * 11 ^ (2 * a) * q ^ (2 * b) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 11 (by omega)) _) _
  have h33 : 33 ∣ m₀ ^ 2 * 11 ^ (2 * a) * q ^ (2 * b) :=
    (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3_dvd_N h11_dvd_N
  have hv3 := UALBF.QPN.PeriodicValuation.val_3_ge_12_of_div_33 h_qpn h33
  have hm0_ne : m₀ ≠ 0 := by
    intro h0; have := h_qpn.1; simp [h0] at this
  have h11_ne : (11 : ℕ) ^ (2 * a) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have hq_ne : q ^ (2 * b) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos hq.pos)
  have hq_ne3 : q ≠ 3 := by
    intro hq3; subst hq3
    have := Nat.dvd_gcd h3 dvd_rfl
    rw [hcop_q.gcd_eq_one] at this
    omega
  have hnot3_11 : ¬ (3 ∣ 11 ^ (2 * a)) := fun hd => by
    have := Nat.prime_three.dvd_of_dvd_pow hd; omega
  have hnot3_q : ¬ (3 ∣ q ^ (2 * b)) := fun hd => by
    have h3q := Nat.prime_three.dvd_of_dvd_pow hd
    exact hq_ne3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q).symm)
  rw [Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 hm0_ne) h11_ne) hq_ne,
    Finsupp.add_apply, Nat.factorization_mul (pow_ne_zero 2 hm0_ne) h11_ne,
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hnot3_11,
    Nat.factorization_eq_zero_of_not_dvd hnot3_q] at hv3
  have hm0_v3 : 6 ≤ m₀.factorization 3 := by omega
  exact h3_lt ((Nat.prime_three.pow_dvd_iff_le_factorization hm0_ne).mpr hm0_v3)

/-- **Layer 2 Finite-Check Closure for a Fixed Two-Prime Pair `(p, q)`**:
    using `two_prime_tail_min_pow_bound`, refuting `m₀² * p^(2a) * q^(2b)` for all `a, b ≥ 1`
    reduces unconditionally to checking only the finitely many `a ≥ 1` with
    `p^(2a) < 3 * σ(m₀²) * q` and `b ≥ 1` with `q^(2b) < 3 * σ(m₀²) * p`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_pair_closure_of_finite_check {m₀ p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop_p : Nat.Coprime m₀ p) (hcop_q : Nat.Coprime m₀ q)
    (hA : ∀ a : ℕ, 1 ≤ a → p ^ (2 * a) < 3 * sigma (m₀ ^ 2) * q →
      ∀ b : ℕ, 1 ≤ b → ¬ IsQuasiperfect ((m₀ * p ^ a) ^ 2 * q ^ (2 * b)))
    (hB : ∀ b : ℕ, 1 ≤ b → q ^ (2 * b) < 3 * sigma (m₀ ^ 2) * p →
      ∀ a : ℕ, 1 ≤ a → ¬ IsQuasiperfect ((m₀ * q ^ b) ^ 2 * p ^ (2 * a))) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro a b ha hb h_qpn
  rcases two_prime_tail_min_pow_bound hp hq hpq hcop_p hcop_q h_qpn with hpa_lt | hqb_lt
  · have heq : (m₀ * p ^ a) ^ 2 * q ^ (2 * b) = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
      rw [mul_pow, ← pow_mul, mul_comm a 2]
    exact hA a ha hpa_lt b hb (heq.symm ▸ h_qpn)
  · have heq : (m₀ * q ^ b) ^ 2 * p ^ (2 * a) = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
      rw [mul_pow, ← pow_mul, mul_comm b 2]; ring
    exact hB b hb hqb_lt a ha (heq.symm ▸ h_qpn)

/-- **Layer 2 Ordered Sub-Critical Two-Prime Closure**:
    for a sub-critical `(m₀, p)` with Euler cutoff `qMin`, refuting every ordered pair
    `(p, q)` with `p < q < qMin` closes the entire ordered two-prime tail `p < q`
    for all `a, b ≥ 1`. -/
@[ualbf_core_theorem]
theorem qpn_two_prime_tail_subcritical_ordered_closure {m₀ p qMin : ℕ}
    (hp : p.Prime) (hcop_p : Nat.Coprime m₀ p)
    (hsub : sigma (m₀ ^ 2) * p < 2 * m₀ ^ 2 * (p - 1))
    (hqMin : 2 * m₀ ^ 2 * (p - 1) ≤ (2 * m₀ ^ 2 * (p - 1) - sigma (m₀ ^ 2) * p) * qMin)
    (hfin : ∀ q : ℕ, q.Prime → p < q → q < qMin → Nat.Coprime m₀ q →
      ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    ∀ a q b : ℕ, 1 ≤ a → q.Prime → p < q → 1 ≤ b → Nat.Coprime m₀ q →
      ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro a q b ha hq hpq hb hcop_q h_qpn
  by_cases hlt : q < qMin
  · exact hfin q hq hpq hlt hcop_q a b ha hb h_qpn
  · exact qpn_two_prime_tail_subcritical_closure_ge hp hcop_p hsub hqMin
      a q b ha hq (Nat.ne_of_gt hpq) (Nat.le_of_not_lt hlt) hb hcop_q h_qpn

end UALBF.QPN.EllipticClosure
