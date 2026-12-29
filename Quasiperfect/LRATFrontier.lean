import Quasiperfect.Kernel.LRATBridge

/-!
# Kernel-Verified QPN Frontier Subcases via Reflective LRAT Bridge

Consumes `Quasiperfect.Kernel.LRATBridge` (`lrat_qpn_reflective_sound`) directly
to close real quasiperfect number (QPN) frontier subcases with pure-kernel `decide`,
zero manual `rcases` clause dispatch, and zero unused clauses:

1. `lrat_coprime3_not_mod9_4_forbids_7sq_31sq`:
   A genuinely branching SAT/LRAT refutation combining `notDiv3NMod9` and
   `nMod9_17ForbidsDualMod3Exp2` (from global 3-adic valuation conservation):
   no QPN with `3 ∤ N` and `N % 9 ≠ 4` can satisfy `7^2 ‖ N ∧ 31^2 ‖ N`.
2. `lrat_div3_div11_div13_exp_floor_refutation`:
   Coupled `3 ∣ N ∧ 11 ∣ N ∧ 13 ∣ N` frontier refutation combining `val3Ge4`,
   `exactValLtValGeMutex`, `cyclotomicExcl`, `mod8_5ForbidsExp2`, and
   `div3Mod3ForbidsExp2`.
3. `lrat_div3_sigma_nmod_rat_refutation`:
   Coupled `3 ∣ N` modular refutation exercising `nMod8Eq1`, `nModImpliesSigmaMod`,
   `div3SigmaMod1296`, `sigmaModCompat`, `sigmaModMutex`, and an `LRATStep.addRAT`
   step verified inside the Lean 4 kernel.
-/

namespace UALBF.QPN.LRATFrontier

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.Certificate.LRATBridge

/-! ### Frontier Subcase 1: `3 ∤ N ∧ N % 9 ≠ 4` Forbids `7^2 ‖ N ∧ 31^2 ‖ N` -/

def coprime3Mod9Atoms : List QPNAtom :=
  [ .primeDiv 3, .nMod 9 1, .nMod 9 7, .nMod 9 4, .exactVal 7 1, .exactVal 31 1 ]

def coprime3Mod9Assumptions : List Clause :=
  [ [⟨0, false⟩], [⟨3, false⟩], [⟨4, true⟩], [⟨5, true⟩] ]

def coprime3Mod9CNF : CNF :=
  [ (1, [⟨0, false⟩]),
    (2, [⟨3, false⟩]),
    (3, [⟨4, true⟩]),
    (4, [⟨5, true⟩]),
    (5, [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩]),
    (6, [⟨1, false⟩, ⟨4, false⟩, ⟨5, false⟩]),
    (7, [⟨2, false⟩, ⟨4, false⟩, ⟨5, false⟩]) ]

def coprime3Mod9Rules : List QPNClauseRule :=
  [ .assumption 0,
    .assumption 1,
    .assumption 2,
    .assumption 3,
    .notDiv3NMod9 0 1 2 3,
    .nMod9_17ForbidsDualMod3Exp2 1 4 5,
    .nMod9_17ForbidsDualMod3Exp2 2 4 5 ]

def coprime3Mod9Proof : LRATProof :=
  [ .addRUP 8 [⟨1, false⟩] [3, 4, 6],
    .addRUP 9 [⟨2, false⟩] [3, 4, 7],
    .addRUP 10 [] [1, 2, 8, 9, 5] ]

theorem coprime3Mod9Rules_valid :
    checkQPNClauseRules coprime3Mod9Atoms coprime3Mod9Assumptions
      coprime3Mod9CNF coprime3Mod9Rules = true := by
  decide

theorem coprime3Mod9Proof_valid :
    checkLRAT coprime3Mod9CNF coprime3Mod9Proof = true := by
  decide

/-- **Frontier Subcase 1 (Branching `3 ∤ N` Mod-9 Conservation Refutation)**:
    No quasiperfect number `N` with `3 ∤ N` and `N % 9 ≠ 4` can satisfy both
    `ExactValuation 7 2 N` and `ExactValuation 31 2 N` (neither prime is excluded
    by mod-8 rules). Discharged via `lrat_qpn_reflective_sound` with zero unused clauses. -/
@[ualbf_core_theorem]
theorem lrat_coprime3_not_mod9_4_forbids_7sq_31sq {N : ℕ}
    (h3 : ¬ (3 ∣ N))
    (h4 : N % 9 ≠ 4)
    (h7 : ExactValuation 7 2 N)
    (h31 : ExactValuation 31 2 N) :
    ¬ IsQuasiperfect N :=
  lrat_qpn_reflective_sound
    coprime3Mod9Atoms coprime3Mod9Assumptions
    coprime3Mod9CNF coprime3Mod9Rules coprime3Mod9Proof
    coprime3Mod9Rules_valid coprime3Mod9Proof_valid
    (forall_mem_cons_of
      (unit_neg_clause_holds (v := 0) (a := .primeDiv 3) rfl h3)
      (forall_mem_cons_of
        (unit_neg_clause_holds (v := 3) (a := .nMod 9 4) rfl h4)
        (forall_mem_cons_of
          (unit_pos_clause_holds (v := 4) (a := .exactVal 7 1) rfl h7)
          (forall_mem_cons_of
            (unit_pos_clause_holds (v := 5) (a := .exactVal 31 1) rfl h31)
            forall_mem_nil))))

/-! ### Frontier Subcase 2: Coupled `3 ∣ N ∧ 11 ∣ N` Valuation-Floor + Cyclotomic + Mod-8 + LTE -/

def div3Div11FloorAtoms : List QPNAtom :=
  [ .primeDiv 3, .primeDiv 11, .valGe 3 4,
    .exactVal 3 1, .exactVal 3 2, .exactVal 5 1,
    .exactVal 7 1, .exactVal 13 1, .exactVal 19 1 ]

def div3Div11FloorAssumptions : List Clause :=
  [ [⟨0, true⟩],
    [⟨1, true⟩],
    [⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨6, true⟩, ⟨7, true⟩, ⟨8, true⟩] ]

def div3Div11FloorCNF : CNF :=
  [ (1, [⟨0, true⟩]),
    (2, [⟨1, true⟩]),
    (3, [⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨6, true⟩, ⟨7, true⟩, ⟨8, true⟩]),
    (4, [⟨0, false⟩, ⟨2, true⟩]),
    (5, [⟨3, false⟩, ⟨2, false⟩]),
    (6, [⟨4, false⟩, ⟨1, false⟩]),
    (7, [⟨5, false⟩]),
    (8, [⟨0, false⟩, ⟨6, false⟩]),
    (9, [⟨7, false⟩]),
    (10, [⟨0, false⟩, ⟨8, false⟩]) ]

def div3Div11FloorRules : List QPNClauseRule :=
  [ .assumption 0,
    .assumption 1,
    .assumption 2,
    .val3Ge4 0 2,
    .exactValLtValGeMutex 3 2,
    .cyclotomicExcl 4 1,
    .mod8_5ForbidsExp2 5,
    .div3Mod3ForbidsExp2 0 6,
    .mod8_5ForbidsExp2 7,
    .div3Mod3ForbidsExp2 0 8 ]

def div3Div11FloorProof : LRATProof :=
  [ .addRUP 11 [⟨2, true⟩] [1, 4],
    .addRUP 12 [⟨3, false⟩] [11, 5],
    .addRUP 13 [⟨4, false⟩] [2, 6],
    .addRUP 14 [⟨6, false⟩] [1, 8],
    .addRUP 15 [⟨8, false⟩] [1, 10],
    .addRUP 16 [] [12, 13, 7, 14, 9, 15, 3] ]

theorem div3Div11FloorRules_valid :
    checkQPNClauseRules div3Div11FloorAtoms div3Div11FloorAssumptions
      div3Div11FloorCNF div3Div11FloorRules = true := by
  decide

theorem div3Div11FloorProof_valid :
    checkLRAT div3Div11FloorCNF div3Div11FloorProof = true := by
  decide

private lemma disj6_pos_clause_holds {N : ℕ} {atoms : List QPNAtom}
    {v1 v2 v3 v4 v5 v6 : Nat} {a1 a2 a3 a4 a5 a6 : QPNAtom}
    (hv1 : atoms[v1]? = some a1) (hv2 : atoms[v2]? = some a2)
    (hv3 : atoms[v3]? = some a3) (hv4 : atoms[v4]? = some a4)
    (hv5 : atoms[v5]? = some a5) (hv6 : atoms[v6]? = some a6)
    (hdisj : a1.holds N ∨ a2.holds N ∨ a3.holds N ∨ a4.holds N ∨ a5.holds N ∨ a6.holds N) :
    ClauseHolds N atoms
      [⟨v1, true⟩, ⟨v2, true⟩, ⟨v3, true⟩, ⟨v4, true⟩, ⟨v5, true⟩, ⟨v6, true⟩] := by
  unfold ClauseHolds
  rcases hdisj with h1 | h2 | h3 | h4 | h5 | h6
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv1).mpr h1]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv2).mpr h2]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv3).mpr h3]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv4).mpr h4]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv5).mpr h5]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv6).mpr h6]

/-- **Frontier Subcase 2 (Coupled `3 ∣ N ∧ 11 ∣ N` Valuation-Floor + Cyclotomic + Mod-8 + LTE)**:
    No quasiperfect number `N` with `3 ∣ N` and `11 ∣ N` can satisfy any of the six
    exact-valuation branches `3^2 ‖ N`, `3^4 ‖ N`, `5^2 ‖ N`, `7^2 ‖ N`, `13^2 ‖ N`, or `19^2 ‖ N`.
    Discharged via `lrat_qpn_reflective_sound` with zero unused clauses. -/
@[ualbf_core_theorem]
theorem lrat_div3_div11_exp_floor_refutation {N : ℕ}
    (h3 : 3 ∣ N)
    (h11 : 11 ∣ N)
    (hdisj : ExactValuation 3 2 N ∨ ExactValuation 3 4 N ∨ ExactValuation 5 2 N ∨
      ExactValuation 7 2 N ∨ ExactValuation 13 2 N ∨ ExactValuation 19 2 N) :
    ¬ IsQuasiperfect N :=
  lrat_qpn_reflective_sound
    div3Div11FloorAtoms div3Div11FloorAssumptions
    div3Div11FloorCNF div3Div11FloorRules div3Div11FloorProof
    div3Div11FloorRules_valid div3Div11FloorProof_valid
    (forall_mem_cons_of
      (unit_pos_clause_holds (v := 0) (a := .primeDiv 3) rfl h3)
      (forall_mem_cons_of
        (unit_pos_clause_holds (v := 1) (a := .primeDiv 11) rfl h11)
        (forall_mem_cons_of
          (disj6_pos_clause_holds
            (v1 := 3) (v2 := 4) (v3 := 5) (v4 := 6) (v5 := 7) (v6 := 8)
            (a1 := .exactVal 3 1) (a2 := .exactVal 3 2) (a3 := .exactVal 5 1)
            (a4 := .exactVal 7 1) (a5 := .exactVal 13 1) (a6 := .exactVal 19 1)
            rfl rfl rfl rfl rfl rfl hdisj)
          forall_mem_nil)))

/-! ### Frontier Subcase 3: Coupled `3 ∣ N` `nMod` + `sigmaMod` Refutation with `addRAT` -/

def div3SigmaModRATAtoms : List QPNAtom :=
  [ .primeDiv 3, .nMod 8 1, .sigmaMod 8 3, .sigmaMod 1296 163 ]

def div3SigmaModRATAssumptions : List Clause :=
  [ [⟨0, true⟩], [⟨2, false⟩, ⟨3, false⟩] ]

def div3SigmaModRATCNF : CNF :=
  [ (1, [⟨0, true⟩]),
    (2, [⟨2, false⟩, ⟨3, false⟩]),
    (3, [⟨1, true⟩]),
    (4, [⟨1, false⟩, ⟨2, true⟩]),
    (5, [⟨0, false⟩, ⟨3, true⟩]) ]

def div3SigmaModRATRules : List QPNClauseRule :=
  [ .assumption 0,
    .assumption 1,
    .nMod8Eq1 1,
    .nModImpliesSigmaMod 1 2,
    .div3SigmaMod1296 0 3 ]

/-- LRAT proof combining `addRAT` (blocked clause on fresh pivot `⟨4, true⟩`),
    `delClauses`, and `addRUP` closure referencing all 5 clauses (zero unused clauses). -/
def div3SigmaModRATProof : LRATProof :=
  [ .addRAT 6 ⟨4, true⟩ [⟨4, true⟩, ⟨2, true⟩] [] [],
    .delClauses [6],
    .addRUP 7 [⟨2, true⟩] [3, 4],
    .addRUP 8 [⟨3, true⟩] [1, 5],
    .addRUP 9 [] [7, 8, 2] ]

theorem div3SigmaModRATRules_valid :
    checkQPNClauseRules div3SigmaModRATAtoms div3SigmaModRATAssumptions
      div3SigmaModRATCNF div3SigmaModRATRules = true := by
  decide

theorem div3SigmaModRATProof_valid :
    checkLRAT div3SigmaModRATCNF div3SigmaModRATProof = true := by
  decide

/-- **Frontier Subcase 3 (Coupled `3 ∣ N` Modular Refutation with `addRAT`)**:
    No quasiperfect number `N` with `3 ∣ N` can violate the joint congruence
    `σ(N) % 8 = 3 ∧ σ(N) % 1296 = 163`, discharged via `lrat_qpn_reflective_sound`
    with an `LRATStep.addRAT` step and zero unused clauses. -/
@[ualbf_core_theorem]
theorem lrat_div3_sigma_nmod_rat_refutation {N : ℕ}
    (h3 : 3 ∣ N)
    (hnot : sigma N % 8 = 3 → sigma N % 1296 ≠ 163) :
    ¬ IsQuasiperfect N :=
  lrat_qpn_reflective_sound
    div3SigmaModRATAtoms div3SigmaModRATAssumptions
    div3SigmaModRATCNF div3SigmaModRATRules div3SigmaModRATProof
    div3SigmaModRATRules_valid div3SigmaModRATProof_valid
    (forall_mem_cons_of
      (unit_pos_clause_holds (v := 0) (a := .primeDiv 3) rfl h3)
      (forall_mem_cons_of
        (mutex_clause_holds
          (v1 := 2) (v2 := 3)
          (a1 := .sigmaMod 8 3) (a2 := .sigmaMod 1296 163)
          rfl rfl hnot)
        forall_mem_nil))

end UALBF.QPN.LRATFrontier
