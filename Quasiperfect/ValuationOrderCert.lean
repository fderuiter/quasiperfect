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
# Pure-Kernel Certified 70-Prime Valuation Floor Table

Proves soundness of the zero-Mathlib reflective witness checker in
`UALBF.QPN.ValuationOrderCore` (`checkFloorTable_sound`), certifies all 70
improved prime valuation floors in `bounds_manifest.json` via pure kernel
`decide` (zero `native_decide`, zero `sorry`, zero custom axioms), and exports
the flagship unconditional prime floors (`val_11_ge_16`, `val_19_ge_16`,
`val_23_ge_4`, `val_29_ge_22`, `val_37_ge_30`).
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

/-! ### Part 3: Soundness of `checkPrimeFloor` and `checkFloorTable` -/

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

private lemma hasFloor_mem (p floor : Nat) :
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

/-! ### Part 4: Pure-Kernel Certification of All 70 Improved Manifest Primes -/

/-- Pure-kernel verification of all 70 improved prime floors in `bounds_manifest.json`
    (zero `native_decide`, zero `sorry`, zero custom axioms). -/
@[ualbf_core_theorem]
theorem improvedPrimeFloorTable_valid :
    checkFloorTable improvedPrimeFloorTable = true := by
  decide

/-- The certified improved floor table covers exactly 70 primes from `bounds_manifest.json`. -/
theorem improvedPrimeFloorTable_length :
    improvedPrimeFloorTable.length = 70 := by
  decide

/-- Master soundness theorem for the 70-prime improved valuation floor table. -/
@[ualbf_core_theorem]
theorem improvedPrimeFloorTable_sound :
    ∀ e ∈ improvedPrimeFloorTable, ∀ {N : ℕ}, IsQuasiperfect N → e.p ∈ N.primeFactors →
      e.floor ≤ N.factorization e.p :=
  checkFloorTable_sound improvedPrimeFloorTable improvedPrimeFloorTable_valid

/-- Lookup soundness for any `(p, floor)` certified in `improvedPrimeFloorTable`. -/
@[ualbf_core_theorem]
theorem hasFloor_improvedPrimeFloorTable_sound {p floor : ℕ}
    (h : hasFloor p floor improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    floor ≤ N.factorization p := by
  obtain ⟨e, hmem, hep, hef⟩ := hasFloor_mem p floor improvedPrimeFloorTable h
  rw [← hef, ← hep]
  exact improvedPrimeFloorTable_sound e hmem h_qpn (hep.symm ▸ hp)

/-! ### Part 5: Highlighted Exported Prime Valuation Floors -/

/-- Pure-kernel certified floor for `p = 11`: `11 ∣ N → v_11(N) ≥ 16`. -/
@[ualbf_core_theorem]
theorem val_11_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_11 : 11 ∈ N.primeFactors) :
    N.factorization 11 ≥ 16 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_11

/-- Pure-kernel certified floor for `p = 19`: `19 ∣ N → v_19(N) ≥ 16`. -/
@[ualbf_core_theorem]
theorem val_19_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_19 : 19 ∈ N.primeFactors) :
    N.factorization 19 ≥ 16 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_19

/-- Pure-kernel certified floor for `p = 23`: `23 ∣ N → v_23(N) ≥ 4`. -/
@[ualbf_core_theorem]
theorem val_23_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_23 : 23 ∈ N.primeFactors) :
    N.factorization 23 ≥ 4 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_23

/-- Pure-kernel certified floor for `p = 29`: `29 ∣ N → v_29(N) ≥ 22`. -/
@[ualbf_core_theorem]
theorem val_29_ge_22 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_29 : 29 ∈ N.primeFactors) :
    N.factorization 29 ≥ 22 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_29

/-- Pure-kernel certified floor for `p = 37`: `37 ∣ N → v_37(N) ≥ 30`. -/
@[ualbf_core_theorem]
theorem val_37_ge_30 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_37 : 37 ∈ N.primeFactors) :
    N.factorization 37 ≥ 30 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_37

/-- Pure-kernel certified floor for `p = 47`: `47 ∣ N → v_47(N) ≥ 6`. -/
@[ualbf_core_theorem]
theorem val_47_ge_6 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_47 : 47 ∈ N.primeFactors) :
    N.factorization 47 ≥ 6 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_47

end UALBF.QPN.ValuationOrderCert
