import NumberTheory.Attributes
import NumberTheory.EulerProduct.LogBounds
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.FarkasLP.Core
import Quasiperfect.Kernel.FarkasLP.PadeBounds

/-!
# QPN Logarithmic Abundancy & Discharging Bridge (Layer 2)

Connects quasiperfect number (`IsQuasiperfect N`) properties to the Layer 1
logarithmic Euler-product bounds in `NumberTheory.EulerProduct.LogBounds` and
re-exports the pure bounds into `UALBF.Certificate.FarkasLP`.
-/

namespace UALBF.Certificate.FarkasLP
open UALBF
open NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties
open Finset

export NumberTheory.EulerProduct (log_one_add_le_cubic log_euler_factor_le_upper
  log_euler_factor_antitone qnum_log_two_lower)

/-! ### Part 4: QPN Logarithmic Abundancy Inequality -/

/-- Any quasiperfect number `N` satisfies `N > 1`. -/
private lemma qpn_gt_one {N : ℕ} (h_qpn : IsQuasiperfect N) : 1 < N := by
  by_contra hle
  have hN1 : N = 1 := by have := h_qpn.1; omega
  subst hN1
  have hsig := h_qpn.2
  have h1 : sigma 1 = 1 := by decide
  omega

/-- **Logarithmic QPN Abundancy Inequality**:
    For every quasiperfect number `N`,
    `Real.log 2 < ∑ p ∈ N.primeFactors, Real.log (p / (p - 1))`. -/
@[ualbf_core_theorem]
theorem qpn_log_abundancy_gt_log_two {N : ℕ} (h_qpn : IsQuasiperfect N) :
    Real.log 2 < ∑ p ∈ N.primeFactors, Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hN_gt1 : 1 < N := qpn_gt_one h_qpn
  have h_ab : (2 : ℚ) < abundancy_index N := by
    unfold abundancy_index
    rw [h_qpn.2]
    have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
    rw [lt_div_iff₀ hN_pos]
    push_cast
    linarith
  have h_ab_r : (2 : ℝ) < (abundancy_index N : ℝ) := by exact_mod_cast h_ab
  exact lt_of_lt_of_le (Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h_ab_r)
    (log_abundancy_le_sum_log_euler hN_gt1)

/-! ### Part 5: QPN Prime-Indicator Discharging System & Cyclotomic Constraints -/

/-- Prime-indicator vector `x : Nat → ℝ` for a finite prime basis `basis : List Nat`
    plus a tail-count variable at index `basis.length` counting prime factors `p ∉ basis`. -/
noncomputable abbrev qpnIndicator (N : ℕ) (basis : List ℕ) (j : ℕ) : ℝ :=
  primeIndicator N basis j

lemma qpnIndicator_nonneg (N : ℕ) (basis : List ℕ) (j : ℕ) :
    0 ≤ qpnIndicator N basis j :=
  primeIndicator_nonneg N basis j

lemma qpnIndicator_le_one (N : ℕ) (basis : List ℕ) {j p : ℕ} (h : basis[j]? = some p) :
    qpnIndicator N basis j ≤ 1 :=
  primeIndicator_le_one N basis h

/-- **Cyclotomic Exclusion Linear Constraint**:
    If `p^(2e) ‖ N` and prime `q ∣ σ(p^(2e))`, then `q ∤ N`, so `x_p + x_q ≤ 1`
    whenever `p` is constrained to exponent `2e` (or `x_q = 0` when `p^(2e) ‖ N`). -/
@[ualbf_core_theorem]
theorem qpn_cyclotomic_exclusion_linear {N p e q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (hq_prime : q.Prime)
    (h_exact : ExactValuation p (2 * e) N)
    (hq_dvd : q ∣ sigma (p ^ (2 * e)))
    (basis : List ℕ) {j : ℕ} (hj : basis[j]? = some q) :
    qpnIndicator N basis j ≤ 0 := by
  have h_not_dvd : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd
  have h_not_mem : q ∉ N.primeFactors := by
    intro hmem
    exact h_not_dvd (Nat.dvd_of_mem_primeFactors hmem)
  unfold qpnIndicator primeIndicator
  rw [hj]
  dsimp only
  rw [if_neg h_not_mem]

/-- **QPN Cardinality Linear Inequality**:
    If `N.primeFactors.card ≤ k` and `basis.Nodup`, then the sum of `qpnIndicator N basis j`
    over `j ∈ [0, basis.length]` (basis primes plus tail count) is `≤ k`. -/
lemma qpn_cardinality_linear_bound (N : ℕ) (basis : List ℕ) (hnodup : basis.Nodup)
    (k : ℕ) (hk : N.primeFactors.card ≤ k) :
    ∑ j ∈ Finset.range (basis.length + 1), qpnIndicator N basis j ≤ (k : ℝ) :=
  primeIndicator_cardinality_bound N basis hnodup k hk

/-- **QPN Logarithmic Abundancy Linear Inequality**:
    For any QPN `N`, nodup prime basis `basis` (all `≥ 2`), and tail prime lower bound
    `tailPrime ≥ 2` such that every `p ∈ N.primeFactors` outside `basis` satisfies `tailPrime ≤ p`:
    `logTwoLower ≤ ∑_{j < m} logEulerUpperPade(basis[j]) * x_j + logEulerUpperPade(tailPrime) * x_tail`. -/
@[ualbf_core_theorem]
theorem qpn_log_abundancy_linear_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (basis : List ℕ) (hnodup : basis.Nodup) (hge2 : ∀ p ∈ basis, 2 ≤ p)
    (tailPrime : ℕ) (htail_ge2 : 2 ≤ tailPrime)
    (htail : ∀ p ∈ N.primeFactors, p ∉ basis → tailPrime ≤ p) :
    QNum.logTwoLower.toReal ≤
      (∑ j ∈ Finset.range basis.length,
        (QNum.logEulerUpperPade (basis.getD j 0)).toReal * qpnIndicator N basis j) +
      (QNum.logEulerUpperPade tailPrime).toReal * qpnIndicator N basis basis.length := by
  have hlog2 := qpn_log_abundancy_gt_log_two h_qpn
  have hlow := qnum_log_two_lower
  have hsplit : ∑ p ∈ N.primeFactors, Real.log ((p : ℝ) / ((p : ℝ) - 1)) =
      (∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1))) +
      (∑ p ∈ N.primeFactors.filter (fun p => p ∉ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1))) :=
    (Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p => p ∈ basis) _).symm
  have h_in_le :
      ∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis),
        (QNum.logEulerUpperPade p).toReal := by
    apply Finset.sum_le_sum
    intro p hp
    exact log_euler_factor_le_pade (hge2 p (Finset.mem_filter.mp hp).2)
  have h_out_le :
      ∑ p ∈ N.primeFactors.filter (fun p => p ∉ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤
      (QNum.logEulerUpperPade tailPrime).toReal * qpnIndicator N basis basis.length := by
    have htail_val : qpnIndicator N basis basis.length =
        ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) := by
      unfold qpnIndicator primeIndicator
      rw [List.getElem?_eq_none (le_refl _), if_pos rfl]
    rw [htail_val, mul_comm]
    calc ∑ p ∈ N.primeFactors.filter (fun p => p ∉ basis),
          Real.log ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ _p ∈ N.primeFactors.filter (fun p => p ∉ basis),
          (QNum.logEulerUpperPade tailPrime).toReal := by
          apply Finset.sum_le_sum
          intro p hp
          have hpf := (Finset.mem_filter.mp hp).1
          have hnot := (Finset.mem_filter.mp hp).2
          exact le_trans (log_euler_factor_antitone htail_ge2 (htail p hpf hnot))
            (log_euler_factor_le_pade htail_ge2)
      _ = ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) *
            (QNum.logEulerUpperPade tailPrime).toReal := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h_basis_eq := sum_basis_primeIndicator N basis hnodup
    (fun p => (QNum.logEulerUpperPade p).toReal)
  rw [h_basis_eq]
  linarith

end UALBF.Certificate.FarkasLP
