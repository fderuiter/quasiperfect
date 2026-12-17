import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Quasiperfect.Basic
import NumberTheory.Arithmetic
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

/-! ## Factorization & Divisor-Sum Soundness Helpers -/

private lemma sigmaPrimePow_eq_sigma_prime_pow (p k : Nat) (hp : p.Prime) :
    sigmaPrimePow p k = sigma (p ^ k) := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp [sigmaPrimePow]
  | succ k' ih =>
    simp only [sigmaPrimePow, nat_add_eq, nat_mul_eq]
    rw [ih, Finset.sum_range_succ' (fun x => p ^ x) (k' + 1), pow_zero, Finset.sum_mul]
    simp_rw [pow_succ]

private lemma factorsStrictlyIncreasing_spec (prev : Nat) (fs : List (Nat × Nat))
    (h : factorsStrictlyIncreasing prev fs = true) :
    ∀ pe ∈ fs, prev < pe.1 ∧ 1 ≤ pe.2 := by
  induction fs generalizing prev with
  | nil => intro _ hm; simp at hm
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    unfold factorsStrictlyIncreasing at h
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, decide_eq_true_eq] at h
    split at h
    · rename_i hprev
      split at h
      · rename_i he1
        have hrest_mem := ih p h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨hprev, he1⟩
        · have ⟨hp_lt, he'⟩ := hrest_mem x hmem
          exact ⟨lt_trans hprev hp_lt, he'⟩
      · simp at h
    · simp at h

private lemma checkPrimeFactorCerts_sound (fs : List (Nat × Nat)) (cs : List PrimalityCert)
    (h : checkPrimeFactorCerts fs cs = true) :
    ∀ pe ∈ fs, pe.1.Prime :=
  NumberTheory.PrimalityCert.checkPrimeFactorCerts_sound fs cs h

private lemma coprime_pow_prodPrimePows_sq (p : Nat) (hp : p.Prime) (a : Nat)
    (fs : List (Nat × Nat)) (hgt : ∀ pe ∈ fs, p < pe.1) (hprime : ∀ pe ∈ fs, pe.1.Prime) :
    Nat.Coprime (p ^ a) ((prodPrimePows fs) ^ 2) := by
  induction fs with
  | nil => simp [NumberTheory.ReflectivePrimitives.prodPrimePows]
  | cons pe rest ih =>
    rcases pe with ⟨q, e⟩
    simp only [NumberTheory.ReflectivePrimitives.prodPrimePows, nat_mul_eq, nat_pow_eq, mul_pow]
    have hq_prime : q.Prime := hprime (q, e) (by simp)
    have hpq_ne : p ≠ q := ne_of_lt (hgt (q, e) (by simp))
    have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr (fun hdvd =>
      hpq_ne ((hq_prime.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one))
    have hcop1 : Nat.Coprime (p ^ a) ((q ^ e) ^ 2) := by
      rw [← pow_mul]
      exact (hcop_pq.pow_left a).pow_right (e * 2)
    have hcop2 : Nat.Coprime (p ^ a) ((prodPrimePows rest) ^ 2) :=
      ih (fun x hx => hgt x (by simp [hx])) (fun x hx => hprime x (by simp [hx]))
    exact hcop1.mul_right hcop2

private lemma sigmaSquareFromFactors_eq_sigma (prev : Nat) (fs : List (Nat × Nat))
    (hinc : factorsStrictlyIncreasing prev fs = true)
    (hprime : ∀ pe ∈ fs, pe.1.Prime) :
    sigmaSquareFromFactors fs = sigma ((prodPrimePows fs) ^ 2) := by
  induction fs generalizing prev with
  | nil =>
    simp [sigmaSquareFromFactors, NumberTheory.ReflectivePrimitives.prodPrimePows, sigma]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    unfold factorsStrictlyIncreasing at hinc
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, decide_eq_true_eq] at hinc
    split at hinc
    · split at hinc
      · have hp : p.Prime := hprime (p, e) (by simp)
        have hrest_primes : ∀ x ∈ rest, x.1.Prime := fun x hx => hprime x (by simp [hx])
        have hrest_gt : ∀ x ∈ rest, p < x.1 := fun x hx =>
          (factorsStrictlyIncreasing_spec p rest hinc x hx).1
        have hcop : Nat.Coprime (p ^ (2 * e)) ((prodPrimePows rest) ^ 2) :=
          coprime_pow_prodPrimePows_sq p hp (2 * e) rest hrest_gt hrest_primes
        simp only [sigmaSquareFromFactors, NumberTheory.ReflectivePrimitives.prodPrimePows, nat_mul_eq, nat_pow_eq, mul_pow]
        have hpow_eq : (p ^ e) ^ 2 = p ^ (2 * e) := by rw [← pow_mul, mul_comm]
        rw [hpow_eq, sigmaPrimePow_eq_sigma_prime_pow p (2 * e) hp, ih p hinc hrest_primes]
        unfold sigma
        exact (Nat.Coprime.sum_divisors_mul hcop).symm
      · simp at hinc
    · simp at hinc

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

/-- Soundness of `checkFactorizationWitness`: proves `w.z > 0` and
    `sigmaSquareFromFactors w.factors = sigma (w.z ^ 2)`. -/
theorem checkFactorizationWitness_sound (w : FactorizationWitness)
    (h : checkFactorizationWitness w = true) :
    w.z > 0 ∧ sigmaSquareFromFactors w.factors = sigma (w.z ^ 2) := by
  unfold checkFactorizationWitness at h
  simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · rename_i hz_pos
    split at h
    · rename_i hinc
      split at h
      · rename_i hprod
        have hprimes := checkPrimeFactorCerts_sound w.factors w.primeCerts h
        refine ⟨hz_pos, ?_⟩
        rw [← hprod]
        exact sigmaSquareFromFactors_eq_sigma 0 w.factors hinc hprimes
      · simp at h
    · simp at h
  · simp at h

/-- Soundness of `sigmaSquareWithWitness`: whenever `sigmaSquareWithWitness z witness = some s`,
    `s = sigma (z * z)` (using `hsigmaNat` for the small-threshold `z < 1026` fallback). -/
theorem sigmaSquareWithWitness_sound (z : Nat) (witness : Option FactorizationWitness) (s : Nat)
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
        have hsig := (checkFactorizationWitness_sound w hok.2).2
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
