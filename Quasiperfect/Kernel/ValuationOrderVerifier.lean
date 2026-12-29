import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Quasiperfect.Basic
import NumberTheory.Arithmetic
import NumberTheory.MultiplicativeOrder
import NumberTheory.PrimalityCertSoundness
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.Valuation
import Quasiperfect.Kernel.ValuationOrderCore
import Quasiperfect.Kernel.ReflectiveCertSoundness
/-!
# Valuation Order Floor Verifier Soundness

Proves soundness of the zero-Mathlib reflective witness checker in
`UALBF.QPN.ValuationOrderCore` (`checkPrimeFloor_sound`, `checkFloorTable_sound`,
`hasFloor_mem`), providing Layer 2 parameterized floor-table soundness bridges
consumed by domain proofs and `RefutationTree` leaf verifiers without importing
the Layer 3 `improvedPrimeFloorTable_valid` kernel sweep in
`QuasiperfectCerts/ValuationOrderCert.lean`.
-/

namespace UALBF.QPN.ValuationOrderCert

open UALBF
open NumberTheory.Arithmetic
open NumberTheory.MultiplicativeOrder
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder

/-! ### Soundness of `checkPrimeFloor`, `checkFloorTable`, and `hasFloor` -/

private lemma checkWitnessesLoop_sound {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ∀ (steps v : Nat) (ws : List (Nat × ExpWitness)),
      checkWitnessesLoop p steps v ws = true →
      v % 2 = 0 →
      v ≤ N.factorization p →
      v + 2 * steps ≤ N.factorization p
  | 0, v, _, _, _, hle => by omega
  | steps + 1, v, ws, h, hveven, hle => by
    unfold checkWitnessesLoop at h
    rw [cond_eq_ite] at h
    have hstep_le : v + 2 ≤ N.factorization p := by
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
      by_cases heq : N.factorization p = v
      · exfalso
        have hallow : allowedMod8 p v = true := by
          rw [← heq]; exact UALBF.QPN.ReflectiveCertSoundness.allowedMod8_of_qpn h_qpn hp
        rw [if_pos hallow] at h
        cases ws with
        | nil => simp at h
        | cons pair rest =>
          rcases pair with ⟨wv, w⟩
          simp only [cond_eq_ite, nat_beq_eq_beq, beq_iff_eq] at h
          split at h
          · rename_i hwv
            split at h
            · rename_i hchk
              have hne := UALBF.QPN.ReflectiveCertSoundness.checkExpWitness_sound
                h_qpn (fun hf => by cases hf) (fun _ hf => by cases hf)
                hp (Nat.dvd_of_mod_eq_zero hveven) hchk
              exact hne heq
            · simp at h
          · simp at h
      · omega
    split at h
    · cases ws with
      | nil => simp at h
      | cons w rest =>
        simp only [cond_eq_ite, nat_beq_eq_beq, beq_iff_eq] at h
        split at h
        · split at h
          · have hih := checkWitnessesLoop_sound h_qpn hp steps (v + 2) rest h (by omega) hstep_le
            omega
          · simp at h
        · simp at h
    · have hih := checkWitnessesLoop_sound h_qpn hp steps (v + 2) ws h (by omega) hstep_le
      omega

/-- Soundness of `checkPrimeFloor`: every certified entry proves `e.floor ≤ N.factorization e.p`
    for every quasiperfect number `N` divisible by `e.p`. -/
@[ualbf_core_theorem]
theorem checkPrimeFloor_sound (e : PrimeFloorEntry) (h : checkPrimeFloor e = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : e.p ∈ N.primeFactors) :
    e.floor ≤ N.factorization e.p := by
  unfold checkPrimeFloor at h
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_ble_eq_decide, nat_mod_eq, nat_div_eq, nat_sub_eq,
    decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · split at h
    · split at h
      · rename_i hge2
        split at h
        · rename_i heven
          have hge2_N := qpn_factorization_ge_two h_qpn hp
          have hloop :=
            checkWitnessesLoop_sound h_qpn hp ((e.floor - 2) / 2) 2 e.witnesses h (by decide) hge2_N
          omega
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-- Soundness of `checkFloorTable`: every entry in a certified floor table yields an
    unconditional valuation lower bound `e.floor ≤ N.factorization e.p`. -/
@[ualbf_core_theorem]
theorem checkFloorTable_sound (table : List PrimeFloorEntry) (h : checkFloorTable table = true) :
    ∀ e ∈ table, ∀ {N : ℕ}, IsQuasiperfect N → e.p ∈ N.primeFactors →
      e.floor ≤ N.factorization e.p := by
  induction table with
  | nil =>
    intro e hmem
    simp at hmem
  | cons hd tl ih =>
    unfold checkFloorTable at h
    rw [cond_eq_ite] at h
    split at h
    · rename_i hhd
      intro e hmem N h_qpn hp
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact checkPrimeFloor_sound e hhd h_qpn hp
      · exact ih h e htail h_qpn hp
    · simp at h

/-- Membership specification for `hasFloor`: if `hasFloor p floor table = true`, then
    some entry `e ∈ table` has `e.p = p` and `e.floor = floor`. -/
lemma hasFloor_mem (p floor : Nat) :
    ∀ table : List PrimeFloorEntry, hasFloor p floor table = true →
      ∃ e ∈ table, e.p = p ∧ e.floor = floor
  | [], h => by simp [hasFloor] at h
  | hd :: tl, h => by
    unfold hasFloor at h
    simp only [cond_eq_ite, Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
    split at h
    · rename_i hmatch
      exact ⟨hd, by simp, hmatch.1, hmatch.2⟩
    · obtain ⟨e, hmem, hp, hf⟩ := hasFloor_mem p floor tl h
      exact ⟨e, by simp [hmem], hp, hf⟩

/-- Parameterized lookup soundness for any `(p, floor)` certified in `improvedPrimeFloorTable`,
    given a validity proof `h_valid : checkFloorTable improvedPrimeFloorTable = true`. -/
theorem hasFloor_improvedPrimeFloorTable_sound_of_valid
    (h_valid : checkFloorTable improvedPrimeFloorTable = true)
    {p floor : ℕ} (h : hasFloor p floor improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    floor ≤ N.factorization p := by
  obtain ⟨e, hmem, hep, hef⟩ := hasFloor_mem p floor improvedPrimeFloorTable h
  rw [← hef, ← hep]
  exact checkFloorTable_sound improvedPrimeFloorTable h_valid e hmem h_qpn (hep.symm ▸ hp)

end UALBF.QPN.ValuationOrderCert
