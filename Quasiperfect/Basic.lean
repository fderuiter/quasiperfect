import NumberTheory.Basic

/-!
# Quasiperfect Number Definition

Core domain predicate `IsQuasiperfect n : Prop := n > 0 ∧ sigma n = 2 * n + 1`.
-/

namespace UALBF

export NumberTheory (sigma abundancy_index abundancy_index_mul ExactValuation exact_val_sigma_dvd)

/-- A number is quasiperfect if σ(n) = 2n + 1. -/
def IsQuasiperfect (n : ℕ) : Prop :=
  n > 0 ∧ sigma n = 2 * n + 1

/-- A wrapper to explicitly annotate and track axiomatic bounds originating from historical literature. -/
def AxiomaticBound (_ref : String) (P : Prop) : Prop := P

/-- Structure representing the Prefix-Suffix bipartition of the search space.
    Captures that N factors as N_L * N_R with coprime, positive components. -/
structure Bipartition where
  N : ℕ
  N_L : ℕ
  N_R : ℕ
  h_mul : N = N_L * N_R
  h_pos : N_L > 0 ∧ N_R > 0
  h_coprime : N_L.Coprime N_R

end UALBF
