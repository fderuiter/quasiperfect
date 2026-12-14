import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
import Quasiperfect.Basic
import NumberTheory.Arithmetic
import NumberTheory.MultiplicativeOrder
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.Valuation
import Quasiperfect.Kernel.ValuationOrderCore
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
open UALBF.Pure.Arithmetic
open UALBF.Pure.MultiplicativeOrder
open UALBF.Pure.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder

/-! ### Part 1: Soundness of `checkPrimalityCert` -/

mutual
  /-- Soundness of the pure-Init Pocklington / trial-division primality certificate checker. -/
  @[ualbf_core_theorem]
  theorem checkPrimalityCert_sound :
      ∀ cert : PrimalityCert, checkPrimalityCert cert = true → cert.target.Prime
    | .smallPrime n, h => isPrimeSmall_sound n h
    | .pocklington n a f r factors subCerts, h => by
      unfold checkPrimalityCert at h
      simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq, nat_sub_eq,
        decide_eq_true_eq, beq_iff_eq] at h
      split at h
      · rename_i hn
        split at h
        · rename_i hfr
          split at h
          · rename_i hrf
            split at h
            · rename_i hprod
              split at h
              · rename_i hpow
                have hfacs := checkPocklingtonFactors_sound n a factors subCerts hn h
                have hpow' : a ^ (n - 1) % n = 1 := by
                  rw [← modPow_sound a (n - 1) n hn]; exact hpow
                refine lemma_pocklington_certificate n a f r hn hfr.symm hrf hpow' ?_
                intro q ⟨hq_prime, hq_dvd⟩
                rw [← hprod] at hq_dvd
                obtain ⟨pe, hmem, hpeq⟩ :=
                  prodPrimePows_mem_dvd factors q hq_prime hq_dvd (fun x hx => (hfacs x hx).1)
                have hspec := hfacs pe hmem
                rw [hpeq] at hspec
                exact hspec.2
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h

  private theorem checkPocklingtonFactors_sound (n a : Nat) :
      ∀ (factors : List (Nat × Nat)) (subCerts : List PrimalityCert),
        1 < n →
        checkPocklingtonFactors n a factors subCerts = true →
        ∀ pe ∈ factors, pe.1.Prime ∧
          (a ^ ((n - 1) / pe.1) % n ≠ 1 ∧ Nat.gcd (a ^ ((n - 1) / pe.1) % n - 1) n = 1)
    | [], [], _, _, _, hmem => by simp at hmem
    | (q, e) :: fs, c :: cs, hn, h, pe, hmem => by
      unfold checkPocklingtonFactors at h
      simp only [cond_eq_ite, nat_ble_eq_decide, nat_beq_eq_beq, nat_div_eq, nat_sub_eq,
        decide_eq_true_eq, beq_iff_eq] at h
      split at h
      · rename_i _he1
        split at h
        · rename_i htarget
          split at h
          · rename_i hc
            have hq_prime : q.Prime := by
              rw [← htarget]; exact checkPrimalityCert_sound c hc
            split at h
            · rename_i hne1
              split at h
              · rename_i hgcd
                simp only [List.mem_cons] at hmem
                rcases hmem with rfl | htail
                · refine ⟨hq_prime, ?_, ?_⟩
                  · rw [← modPow_sound a ((n - 1) / q) n hn]
                    simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hne1
                    exact hne1
                  · rw [← modPow_sound a ((n - 1) / q) n hn]
                    exact hgcd
                · exact checkPocklingtonFactors_sound n a fs cs hn h pe htail
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    | [], _ :: _, _, h, _, _ => by simp [checkPocklingtonFactors] at h
    | _ :: _, [], _, h, _, _ => by simp [checkPocklingtonFactors] at h
end

/-! ### Part 3: Soundness of `checkExpWitness`, `checkPrimeFloor`, and `checkFloorTable` -/

private lemma checkExpWitness_sound {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (w : ExpWitness) (h : checkExpWitness p w = true) :
    N.factorization p ≠ w.v := by
  unfold checkExpWitness at h
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_sub_eq, nat_add_eq,
    Bool.or_eq_true, beq_iff_eq] at h
  split at h
  · rename_i htarget
    split at h
    · rename_i hcert
      have hq_prime : w.q.Prime := by
        rw [← htarget]; exact checkPrimalityCert_sound w.qCert hcert
      split at h
      · rename_i hq_bad
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hq_dvd_sigma : w.q ∣ sigma (p ^ w.v) := by
          split at h
          · rename_i hsub
            have hdvd_sub : w.q ∣ p - 1 := Nat.dvd_of_mod_eq_zero hsub
            have hdvd_v : w.q ∣ w.v + 1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
            exact (prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one hp_prime hq_prime hdvd_sub).mpr
              hdvd_v
          · rename_i hnsub
            have hndvd_sub : ¬ (w.q ∣ p - 1) := fun hd => hnsub (Nat.mod_eq_zero_of_dvd hd)
            have hpow : p ^ (w.v + 1) % w.q = 1 := by
              rw [← modPow_sound p (w.v + 1) w.q hq_prime.one_lt]
              exact beq_iff_eq.mp h
            exact prime_dvd_sigma_prime_pow_of_mod_pow_eq_one hp_prime hq_prime hndvd_sub hpow
        intro hval
        obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
        have hwv_eq : w.v = 2 * k := by omega
        rw [hwv_eq] at hq_dvd_sigma
        have hne := qpn_not_exact_val_of_prime_dvd_sigma h_qpn hp hq_prime hq_bad hq_dvd_sigma
        exact hne hk
      · simp at h
    · simp at h
  · simp at h

private lemma allowedMod8_of_qpn {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    allowedMod8 p (N.factorization p) = true := by
  unfold allowedMod8
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq]
  split
  · rename_i h1
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact qpn_exp_mod8_1 h_qpn hp (beq_iff_eq.mp h1)
  · split
    · rename_i h3
      simp only [beq_iff_eq]
      exact qpn_exp_mod8_3 h_qpn hp (beq_iff_eq.mp h3)
    · split
      · rename_i h5
        simp only [Bool.or_eq_true, beq_iff_eq]
        exact qpn_exp_mod8_5 h_qpn hp (beq_iff_eq.mp h5)
      · rfl

private lemma checkWitnessesLoop_sound {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ∀ (steps v : Nat) (ws : List ExpWitness),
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
          rw [← heq]; exact allowedMod8_of_qpn h_qpn hp
        rw [if_pos hallow] at h
        cases ws with
        | nil => simp at h
        | cons w rest =>
          simp only [cond_eq_ite, nat_beq_eq_beq, beq_iff_eq] at h
          split at h
          · rename_i hwv
            split at h
            · rename_i hchk
              exact checkExpWitness_sound h_qpn hp w hchk (heq.trans hwv.symm)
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
