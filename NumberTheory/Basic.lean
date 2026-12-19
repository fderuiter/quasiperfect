import Mathlib.Data.Nat.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import NumberTheory.Attributes

/-!
# Core Number Theory Definitions

Foundational definitions shared across all layers of the proof library:
`sigma`, `abundancy_index`, and `ExactValuation`. Zero `IsQuasiperfect`
hypotheses or search-engine structures live here.
-/

namespace NumberTheory

open Finset
open Nat

/-- The sum of divisors function σ(n). -/
noncomputable def sigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors, d

/--
  The Abundancy Index H(N) = sigma(N) / N.
  For quasiperfect numbers, this will be strictly > 2, approaching 2 from above.
-/
noncomputable def abundancy_index (n : ℕ) : ℚ :=
  (sigma n : ℚ) / (n : ℚ)

/--
  Multiplicativity of the Abundancy Index for coprime integers.
-/
theorem abundancy_index_mul {n m : ℕ} (h : n.Coprime m) :
    abundancy_index (n * m) = abundancy_index n * abundancy_index m := by
  unfold abundancy_index
  have h_sigma := Nat.Coprime.sum_divisors_mul h
  unfold sigma at *
  rw [h_sigma]
  push_cast
  ring

/--
  Definition of Exact Valuation (p^e || n).
  p^e divides n, but p^{e+1} does not.
-/
def ExactValuation (p e n : ℕ) : Prop :=
  p^e ∣ n ∧ ¬(p^(e+1) ∣ n)

/--
  Exact Divisibility implies Sigma Divisibility.
-/
lemma exact_val_sigma_dvd {n p e : ℕ}
    (hp_prime : p.Prime)
    (h_exact : ExactValuation p (2 * e) n) :
    sigma (p ^ (2 * e)) ∣ sigma n := by
  have h_dvd : p ^ (2 * e) ∣ n := h_exact.1
  rcases h_dvd with ⟨k, hk⟩
  have hk_not_dvd : ¬ (p ∣ k) := by
    intro h_p_dvd_k
    rcases h_p_dvd_k with ⟨m, hm⟩
    have h_contra : p ^ (2 * e + 1) ∣ n := by
      rw [hk, hm, pow_add, pow_one]
      exact ⟨m, by rw [Nat.mul_assoc]⟩
    exact h_exact.2 h_contra
  have h_coprime_p_k : Nat.Coprime p k := (Nat.Prime.coprime_iff_not_dvd hp_prime).mpr hk_not_dvd
  have h_coprime : Nat.Coprime (p ^ (2 * e)) k := Nat.Coprime.pow_left (2 * e) h_coprime_p_k
  have h_sigma_mul : sigma n = sigma (p ^ (2 * e)) * sigma k := by
    rw [hk]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul h_coprime
  rw [h_sigma_mul]
  exact dvd_mul_right (sigma (p ^ (2 * e))) (sigma k)

end NumberTheory
