import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Quasiperfect.Basic
import NumberTheory.Arithmetic
import NumberTheory.FactorCertSoundness
import NumberTheory.PrimalityCertSoundness
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.Core
import Quasiperfect.Kernel.WitnessCore
/-!
# UALBF Witness Checker Soundness Proofs

Proves soundness of the pure-Init executable witness checkers in `UALBF.Certificate.WitnessCore`:
- `checkPrimalityCert_sound`: `checkPrimalityCert cert = true → cert.target.Prime`
- `checkCompositenessWitness_sound`: `checkCompositenessWitness w = true → ¬ w.candidate.Prime`

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.WitnessSoundness

open UALBF NumberTheory.Arithmetic UALBF.Certificate
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite

/-! ## Soundness of `checkPrimalityCert` and `checkCompositenessWitness` (Re-exported from Layer 1) -/

/-- Global soundness theorem for the pure-Init Pocklington/BLS primality certificate checker. -/
@[ualbf_core_theorem]
theorem checkPrimalityCert_sound (cert : PrimalityCert)
    (h : checkPrimalityCert cert = true) : cert.target.Prime :=
  NumberTheory.PrimalityCert.checkPrimalityCert_sound cert h

/-- Global soundness theorem for the pure-Init arbitrary-precision compositeness witness checker. -/
@[ualbf_core_theorem]
theorem checkCompositenessWitness_sound (w : CompositenessWitness)
    (h : checkCompositenessWitness w = true) : ¬ w.candidate.Prime :=
  NumberTheory.PrimalityCert.checkCompositenessWitness_sound w h

/-! ## Witness-Checked Primality & Suffix Divisor-Sum Soundness -/

/-- Soundness of fast small-threshold trial division `isPrimeSmall`. -/
theorem isPrimeSmall_sound (n : Nat) (h : isPrimeSmall n = true) : n.Prime :=
  NumberTheory.ReflectivePrimitives.isPrimeSmall_sound n h

/-- Soundness of witness-checked primality verifier `isPrimeWithWitness`. -/
theorem isPrimeWithWitness_sound (n : Nat) (cert : Option PrimalityCert)
    (h : isPrimeWithWitness n cert = true) : n.Prime := by
  cases cert with
  | none =>
    exact isPrimeSmall_sound n h
  | some c =>
    unfold isPrimeWithWitness at h
    simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
    rw [← h.1]
    exact checkPrimalityCert_sound c h.2

/-- Soundness of `checkFactorCert` for square divisor sums: proves `w.n > 0` and
    `sigmaSqOfFactors w.factors = sigma (w.n ^ 2)`. -/
theorem checkFactorCert_sigma_sq_sound (w : FactorCert)
    (h : checkFactorCert w = true) :
    w.n > 0 ∧ sigmaSqOfFactors w.factors = sigma (w.n ^ 2) :=
  NumberTheory.PrimalityCert.checkFactorCert_sigma_sq w h

/-- Soundness of `sigmaSquareWithWitness`: whenever `sigmaSquareWithWitness z witness = some s`,
    `s = sigma (z * z)` (using `hsigmaNat` for the small-threshold `z < 1026` fallback). -/
theorem sigmaSquareWithWitness_sound (z : Nat) (witness : Option FactorCert) (s : Nat)
    (h : sigmaSquareWithWitness z witness = some s)
    (hsigmaNat : ∀ k, sigmaNat k = sigma k) :
    s = sigma (z * z) := by
  unfold sigmaSquareWithWitness at h
  rw [cond_eq_ite, nat_beq_eq_beq] at h
  split at h
  · rename_i hz1
    have hz1' : z = 1 := beq_iff_eq.mp hz1
    subst hz1'
    cases h
    simp [sigma]
  · cases witness with
    | some w =>
      dsimp only at h
      rw [cond_eq_ite] at h
      split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at hok
        have hsig := (checkFactorCert_sigma_sq_sound w hok.2).2
        rw [hsig, hok.1, sq]
      · simp at h
    | none =>
      dsimp only at h
      rw [cond_eq_ite] at h
      split at h
      · cases h
        exact hsigmaNat (z * z)
      · simp at h

/-! ## Pure-Kernel `decide` Sanity Checks (Zero `native_decide`) -/

private def samplePocklingtonCert101 : PrimalityCert :=
  .pocklington 101 2 20 5 [(2, 2), (5, 1)] [.smallPrime 2, .smallPrime 5]

theorem sample_pocklington_101_prime : Nat.Prime 101 :=
  checkPrimalityCert_sound samplePocklingtonCert101 (by decide)

private def sampleCompositenessWitness91 : CompositenessWitness :=
  { candidate := 91, kind := .millerRabin, witness := 2 }

theorem sample_mr_91_composite : ¬ Nat.Prime 91 :=
  checkCompositenessWitness_sound sampleCompositenessWitness91 (by decide)

end UALBF.Certificate.WitnessSoundness
