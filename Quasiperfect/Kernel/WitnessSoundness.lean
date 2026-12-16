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
- `checkSidecarResolution_sound`: `checkSidecarResolution entry = true → SidecarResolutionValid entry`
- `checkSidecarResolutionBundle_sound`: lifts entry soundness to bundles.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.WitnessSoundness

open UALBF UALBF.Pure.Arithmetic UALBF.Certificate
open UALBF.Pure.ReflectivePrimitives hiding cond_eq_ite

/-! ## Soundness of `checkPrimalityCert` and `checkCompositenessWitness` (Re-exported from Layer 1) -/

/-- Global soundness theorem for the pure-Init Pocklington/BLS primality certificate checker. -/
@[ualbf_core_theorem]
theorem checkPrimalityCert_sound (cert : PrimalityCert)
    (h : checkPrimalityCert cert = true) : cert.target.Prime :=
  UALBF.Pure.PrimalityCert.checkPrimalityCert_sound cert h

/-- Global soundness theorem for the pure-Init arbitrary-precision compositeness witness checker. -/
@[ualbf_core_theorem]
theorem checkCompositenessWitness_sound (w : CompositenessWitness)
    (h : checkCompositenessWitness w = true) : ¬ w.candidate.Prime :=
  UALBF.Pure.PrimalityCert.checkCompositenessWitness_sound w h

/-! ## Soundness of `checkSidecarResolution` -/

/-- Mathematical validity predicate for a sidecar resolution witness entry against `targetBound`. -/
def SidecarResolutionValid (targetBound : Nat) : SidecarResolutionEntry → Prop
  | .unresolved w => w.z > 0 ∧ sigma (w.z ^ 2) ≠ w.requiredSR
  | .overflow w =>
    1 < w.p ∧ 1 ≤ w.pow ∧ w.pPow = w.p ^ w.pow ∧ w.sigmaPPow = sigmaPrimePow w.p w.pow ∧
    targetBound ≤ w.thresholdBound ∧
    (2 ^ 511 ≤ w.pPow ∨ 2 ^ 511 ≤ w.sigmaPPow ∨ targetBound < w.pPow)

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
  UALBF.Pure.PrimalityCert.checkPrimeFactorCerts_sound fs cs h

private lemma coprime_pow_prodPrimePows_sq (p : Nat) (hp : p.Prime) (a : Nat)
    (fs : List (Nat × Nat)) (hgt : ∀ pe ∈ fs, p < pe.1) (hprime : ∀ pe ∈ fs, pe.1.Prime) :
    Nat.Coprime (p ^ a) ((prodPrimePows fs) ^ 2) := by
  induction fs with
  | nil => simp [Pure.ReflectivePrimitives.prodPrimePows]
  | cons pe rest ih =>
    rcases pe with ⟨q, e⟩
    simp only [Pure.ReflectivePrimitives.prodPrimePows, nat_mul_eq, nat_pow_eq, mul_pow]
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
    simp [sigmaSquareFromFactors, Pure.ReflectivePrimitives.prodPrimePows, sigma]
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
        simp only [sigmaSquareFromFactors, Pure.ReflectivePrimitives.prodPrimePows, nat_mul_eq, nat_pow_eq, mul_pow]
        have hpow_eq : (p ^ e) ^ 2 = p ^ (2 * e) := by rw [← pow_mul, mul_comm]
        rw [hpow_eq, sigmaPrimePow_eq_sigma_prime_pow p (2 * e) hp, ih p hinc hrest_primes]
        unfold sigma
        exact (Nat.Coprime.sum_divisors_mul hcop).symm
      · simp at hinc
    · simp at hinc

private lemma shiftLeft_one_eq_pow (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k
  rw [Nat.shiftLeft_eq, one_mul]

/-- Global soundness theorem for a single sidecar resolution witness entry against `targetBound`. -/
@[ualbf_core_theorem]
theorem checkSidecarResolution_sound (targetBound : Nat) (entry : SidecarResolutionEntry)
    (h : checkSidecarResolution targetBound entry = true) :
    SidecarResolutionValid targetBound entry := by
  cases entry with
  | unresolved w =>
    unfold checkSidecarResolution checkUnresolvedResolution at h
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, decide_eq_true_eq, beq_iff_eq] at h
    split at h
    · rename_i hz_pos
      split at h
      · rename_i hinc
        split at h
        · rename_i hprod
          split at h
          · rename_i hcerts
            split at h
            · rename_i hsig
              simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h
              have hprimes := checkPrimeFactorCerts_sound w.factors w.primeCerts hcerts
              have hsig_eq : sigmaSquareFromFactors w.factors = sigma (w.z ^ 2) := by
                rw [← hprod]
                exact sigmaSquareFromFactors_eq_sigma 0 w.factors hinc hprimes
              refine ⟨hz_pos, ?_⟩
              rw [← hsig_eq, hsig]
              exact h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  | overflow w =>
    unfold checkSidecarResolution checkOverflowWitness at h
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_beq_eq_beq, nat_pow_eq,
      decide_eq_true_eq, beq_iff_eq] at h
    have hthresh : overflowBitThreshold = 2 ^ 511 := shiftLeft_one_eq_pow 511
    split at h
    · rename_i hp1
      split at h
      · rename_i hpow1
        split at h
        · rename_i hppow
          split at h
          · rename_i hsig
            split at h
            · rename_i hbound_le
              refine ⟨hp1, hpow1, hppow, hsig, hbound_le, ?_⟩
              split at h
              · rename_i h1; rw [hthresh] at h1; exact Or.inl h1
              · split at h
                · rename_i h2; rw [hthresh] at h2; exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr (of_decide_eq_true h))
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h

/-- Soundness theorem for a complete sidecar resolution witness bundle against `targetBound`. -/
@[ualbf_core_theorem]
theorem checkSidecarResolutionBundle_sound (targetBound : Nat)
    (entries : List SidecarResolutionEntry)
    (h : checkSidecarResolutionBundle targetBound entries = true) :
    ∀ e ∈ entries, SidecarResolutionValid targetBound e := by
  induction entries with
  | nil => intro _ hm; simp at hm
  | cons e rest ih =>
    unfold checkSidecarResolutionBundle at h
    rw [cond_eq_ite] at h
    split at h
    · rename_i he
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact checkSidecarResolution_sound targetBound x he
      · exact ih h x hrest
    · simp at h

/-! ## Witness-Checked Primality & Suffix Divisor-Sum Soundness -/

/-- Soundness of fast small-threshold trial division `isPrimeSmall`. -/
theorem isPrimeSmall_sound (n : Nat) (h : isPrimeSmall n = true) : n.Prime :=
  UALBF.Pure.ReflectivePrimitives.isPrimeSmall_sound n h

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

private def forgedOverflowWitnessZeroThreshold : OverflowWitness :=
  { p := 3, pow := 2, pPow := 9, sigmaPPow := 13, thresholdBound := 0 }

private def forgedOverflowWitnessLowThreshold : OverflowWitness :=
  { p := 3, pow := 5, pPow := 243, sigmaPPow := 364, thresholdBound := 50 }

private def validOverflowWitnessAboveTarget : OverflowWitness :=
  { p := 3, pow := 5, pPow := 243, sigmaPPow := 364, thresholdBound := 100 }

theorem sample_forged_overflow_zero_threshold_rejected :
    checkOverflowWitness 100 forgedOverflowWitnessZeroThreshold = false := by
  decide

theorem sample_forged_overflow_low_threshold_rejected :
    checkOverflowWitness 100 forgedOverflowWitnessLowThreshold = false := by
  decide

theorem sample_valid_overflow_above_target_accepted :
    checkOverflowWitness 100 validOverflowWitnessAboveTarget = true := by
  decide

theorem sample_valid_overflow_above_target_sound :
    SidecarResolutionValid 100 (.overflow validOverflowWitnessAboveTarget) :=
  checkSidecarResolution_sound 100 (.overflow validOverflowWitnessAboveTarget) (by decide)

end UALBF.Certificate.WitnessSoundness
