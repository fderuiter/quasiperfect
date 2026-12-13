import NumberTheory.Basic

/-!
# Quasiperfect Number Definition

Core domain predicate `IsQuasiperfect n : Prop := n > 0 ∧ sigma n = 2 * n + 1`.
-/

namespace UALBF

/-- A number is quasiperfect if σ(n) = 2n + 1. -/
def IsQuasiperfect (n : ℕ) : Prop :=
  n > 0 ∧ sigma n = 2 * n + 1

end UALBF
