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

end NumberTheory
