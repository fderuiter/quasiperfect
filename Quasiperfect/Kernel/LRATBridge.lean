import Quasiperfect.Kernel.LRATBridge.Soundness
import Quasiperfect.Kernel.LRATBridge.QPNRules

/-!
# Pure-Kernel Verified LRAT (RUP + RAT) & Reflective QPN Semantic Bridge

Root aggregator for `UALBF.Certificate.LRATBridge`, re-exporting:
- `Quasiperfect.Kernel.LRATCore`: zero-Mathlib CNF, `LRATStep` (`addRUP`,
  `addRAT`, `delClauses`), `checkRUP`, `checkRAT`, `checkLRAT`, `QPNAtom`,
  `QPNClauseRule`, and `checkQPNClauseRules`.
- `Quasiperfect.Kernel.LRATBridge.Soundness`: pure-kernel `checkRUP_sound`,
  `checkRAT_sound`, and `checkLRAT_sound`.
- `Quasiperfect.Kernel.LRATBridge.QPNLemmas` & `QPNRules`: clause soundness
  lemmas for all five `QPNAtom` variants (`primeDiv`, `exactVal`, `valGe`,
  `sigmaMod`, `nMod`), `checkQPNClauseRules_sound`, and
  `lrat_qpn_reflective_sound`.

Also provides the refactored reflective coupled modular + LTE + mod-8 refutation
(`lrat_coupled_modular_lte_mod8_refutation`, zero manual `rcases` dispatch, zero
unused clauses) and a pure-kernel `addRAT` refutation demonstration.
-/

namespace UALBF.Certificate.LRATBridge

open UALBF
open UALBF.QPN.BasicProperties

/-! ### Part 1: Reflective Coupled Modular + LTE + Mod-8 Refutation (Zero Manual Dispatch) -/

theorem coupledDemoRules_valid :
    checkQPNClauseRules coupledDemoAtoms coupledDemoAssumptions
      coupledDemoCNF coupledDemoRules = true := by
  decide

theorem coupledDemoProof_valid :
    checkLRAT coupledDemoCNF coupledDemoProof = true := by
  decide

/-- **End-to-End Pure-Kernel Reflective LRAT Refutation of a Coupled Modular + LTE + Mod-8 Branch**:
    No quasiperfect number `N` can satisfy `3 ∣ N`, `11 ∣ N`, and
    `ExactValuation 3 4 N ∨ ExactValuation 5 2 N ∨ ExactValuation 7 2 N`.
    Discharged via `lrat_qpn_reflective_sound` with pure-kernel `decide`, zero
    manual per-clause `rcases` dispatch, and zero unused clauses. -/
@[ualbf_core_theorem]
theorem lrat_coupled_modular_lte_mod8_refutation {N : ℕ}
    (h3 : 3 ∣ N)
    (h11 : 11 ∣ N)
    (hdisj : ExactValuation 3 4 N ∨ ExactValuation 5 2 N ∨ ExactValuation 7 2 N) :
    ¬ IsQuasiperfect N :=
  lrat_qpn_reflective_sound
    coupledDemoAtoms coupledDemoAssumptions coupledDemoCNF coupledDemoRules coupledDemoProof
    coupledDemoRules_valid coupledDemoProof_valid
    (forall_mem_cons_of
      (unit_pos_clause_holds (v := 0) (a := .primeDiv 3) rfl h3)
      (forall_mem_cons_of
        (unit_pos_clause_holds (v := 1) (a := .primeDiv 11) rfl h11)
        (forall_mem_cons_of
          (disj3_pos_clause_holds
            (v1 := 2) (v2 := 3) (v3 := 4)
            (a1 := .exactVal 3 2) (a2 := .exactVal 5 1) (a3 := .exactVal 7 1)
            rfl rfl rfl hdisj)
          forall_mem_nil)))

/-! ### Part 2: Pure-Kernel `addRAT` Verification Demonstration -/

/-- Symmetric 2-variable CNF `(x₀ ∨ x₁) ∧ (¬x₀ ∨ x₁) ∧ (x₀ ∨ ¬x₁) ∧ (¬x₀ ∨ ¬x₁)`
    extended with a blocked symmetry-breaking RAT clause `[⟨2, true⟩, ⟨0, true⟩]`
    on fresh pivot `⟨2, true⟩` before RUP closure. -/
def ratDemoCNF : CNF :=
  [ (1, [⟨0, true⟩, ⟨1, true⟩]),
    (2, [⟨0, false⟩, ⟨1, true⟩]),
    (3, [⟨0, true⟩, ⟨1, false⟩]),
    (4, [⟨0, false⟩, ⟨1, false⟩]) ]

/-- LRAT proof exercising `addRAT` (blocked clause on pivot `⟨2, true⟩`),
    `addRUP`, and `delClauses`. -/
def ratDemoProof : LRATProof :=
  [ .addRAT 5 ⟨2, true⟩ [⟨2, true⟩, ⟨0, true⟩] [] [],
    .delClauses [5],
    .addRUP 6 [⟨1, true⟩] [1, 2],
    .addRUP 7 [] [6, 3, 4] ]

theorem ratDemoProof_valid : checkLRAT ratDemoCNF ratDemoProof = true := by
  decide

/-- Pure-kernel soundness of `ratDemoProof` (combining `addRAT`, `delClauses`, and `addRUP`). -/
@[ualbf_core_theorem]
theorem ratDemo_unsat (val : Nat → Bool) : CNF.eval val ratDemoCNF = false :=
  checkLRAT_sound ratDemoProof_valid val

end UALBF.Certificate.LRATBridge
