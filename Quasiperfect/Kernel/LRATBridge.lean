import NumberTheory.Attributes
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.Valuation
import Quasiperfect.ValuationObstruction
import Quasiperfect.ValuationConservation
import Quasiperfect.Kernel.CompressionCore
import Mathlib.Tactic

/-!
# Pure-Kernel Verified LRAT / RUP Refutation Checker & QPN Semantic Bridge

Provides a pure-kernel verified SAT / LRAT (Linear Resolution Asymmetric Tautology,
RUP fragment) refutation checker with ZERO `Lean.ofReduceBool`, ZERO `native_decide`,
ZERO `sorry`, and ZERO custom axioms, together with a formal soundness bridge
connecting SAT/LRAT refutations to quasiperfect number (QPN) modular, LTE
(`q`-adic valuation conservation), mod-8 (Legendre–Cattaneo), and cyclotomic
exclusion impossibility.

## Architecture
1. **CNF & LRAT Proof AST**: pure `Init` inductive types (`Lit`, `Clause`, `CNF`,
   `LRATStep`, `LRATProof`) shared directly with `Search/CertEmitter.lean`.
2. **Pure-Kernel RUP / LRAT Checker (`checkRUP`, `checkLRAT`)**: verifies ordered
   unit-propagation hint chains directly in the Lean kernel (`decide` / `rfl`).
3. **Soundness (`checkRUP_sound`, `checkLRAT_sound`)**: proves that any CNF
   refuted by `checkLRAT` is unsatisfiable under all boolean assignments.
4. **QPN Semantic Bridge (`QPNAtom`, `lrat_qpn_refutation_sound`)**: maps SAT
   variables to QPN predicates (`p ∣ N`, `p^(2e) ‖ N`, `k ≤ v_p(N)`, `σ(N) % m = r`,
   `N % m = r`) backed by proven QPN modular, LTE, mod-8, and cyclotomic lemmas.
-/

namespace UALBF.Certificate.LRATBridge

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationObstruction
open UALBF.QPN.ValuationConservation

/-! ### Part 1: Pure-Kernel CNF & LRAT Data Types -/

namespace Lit

lemma neg_neg (l : Lit) : l.neg.neg = l := by
  cases l with
  | mk v p => cases p <;> rfl

lemma eval_neg (val : Nat → Bool) (l : Lit) :
    l.neg.eval val = !(l.eval val) := by
  cases l with
  | mk v p => cases p <;> cases val v <;> simp [Lit.neg, Lit.eval]

lemma beq_eq_true_iff (a b : Lit) : (a == b) = true ↔ a = b := by
  cases a with
  | mk v1 p1 =>
    cases b with
    | mk v2 p2 =>
      constructor
      · intro h
        have h' : (v1 == v2 && p1 == p2) = true := h
        simp only [Bool.and_eq_true, beq_iff_eq] at h'
        rw [h'.1, h'.2]
      · intro h
        cases h
        change (v1 == v1 && p1 == p1) = true
        simp

end Lit

/-! ### Part 2: Pure-Kernel Soundness of `checkRUP` and `checkLRAT` -/

private lemma lookupClause_sound {db : CNF} {id : Nat} {c : Clause}
    {val : Nat → Bool}
    (hdb : CNF.eval val db = true)
    (hlook : lookupClause db id = some c) :
    Clause.eval val c = true := by
  induction db with
  | nil => simp [lookupClause] at hlook
  | cons entry rest ih =>
    rcases entry with ⟨cid, c0⟩
    unfold CNF.eval at hdb
    simp only [Bool.and_eq_true] at hdb
    unfold lookupClause at hlook
    cases hbeq : Nat.beq cid id with
    | true =>
      rw [hbeq] at hlook
      simp only [Bool.cond_true, Option.some.injEq] at hlook
      rw [← hlook]
      exact hdb.1
    | false =>
      rw [hbeq] at hlook
      simp only [Bool.cond_false] at hlook
      exact ih hdb.2 hlook

private lemma litIn_sound {l : Lit} {pa : List Lit} {val : Nat → Bool}
    (hpa : ∀ x ∈ pa, x.eval val = true)
    (hin : litIn l pa = true) :
    l.eval val = true := by
  induction pa with
  | nil => simp [litIn] at hin
  | cons x xs ih =>
    unfold litIn at hin
    cases heq : (x == l) with
    | true =>
      have hxl : x = l := (Lit.beq_eq_true_iff x l).mp heq
      rw [← hxl]
      exact hpa x (List.mem_cons_self ..)
    | false =>
      rw [heq] at hin
      simp only [Bool.cond_false] at hin
      exact ih (fun y hy => hpa y (List.mem_cons_of_mem x hy)) hin

private lemma reduceClause_sound {pa : List Lit} {c rem : Clause} {val : Nat → Bool}
    (hpa : ∀ x ∈ pa, x.eval val = true)
    (hred : reduceClause pa c = some rem)
    (hc : Clause.eval val c = true) :
    Clause.eval val rem = true := by
  induction c generalizing rem with
  | nil =>
    simp [Clause.eval] at hc
  | cons l ls ih =>
    unfold reduceClause at hred
    cases hin : litIn l pa with
    | true =>
      rw [hin] at hred
      simp at hred
    | false =>
      rw [hin] at hred
      simp only [Bool.cond_false] at hred
      cases hsub : reduceClause pa ls with
      | none =>
        rw [hsub] at hred
        simp at hred
      | some rem' =>
        rw [hsub] at hred
        unfold Clause.eval at hc
        simp only [Bool.or_eq_true] at hc
        cases hneg : litIn l.neg pa with
        | true =>
          rw [hneg] at hred
          simp only [Bool.cond_true, Option.some.injEq] at hred
          subst hred
          have hln : l.neg.eval val = true := litIn_sound hpa hneg
          rw [Lit.eval_neg] at hln
          have hl_false : l.eval val = false := by cases h : l.eval val <;> simp_all
          rcases hc with hl | hls
          · rw [hl_false] at hl; simp at hl
          · exact ih hsub hls
        | false =>
          rw [hneg] at hred
          simp only [Bool.cond_false, Option.some.injEq] at hred
          subst hred
          unfold Clause.eval
          rcases hc with hl | hls
          · simp [hl]
          · simp [ih hsub hls]

private lemma checkRUPAux_sound {db : CNF} {pa : List Lit} {hints : List Nat}
    {val : Nat → Bool}
    (hdb : CNF.eval val db = true)
    (hpa : ∀ x ∈ pa, x.eval val = true)
    (hrup : checkRUPAux db pa hints = true) :
    False := by
  induction hints generalizing pa with
  | nil => simp [checkRUPAux] at hrup
  | cons hid rest ih =>
    unfold checkRUPAux at hrup
    cases hlook : lookupClause db hid with
    | none =>
      rw [hlook] at hrup
      simp at hrup
    | some c =>
      rw [hlook] at hrup
      dsimp only at hrup
      have hc_sat : Clause.eval val c = true := lookupClause_sound hdb hlook
      cases hred : reduceClause pa c with
      | none =>
        rw [hred] at hrup
        simp at hrup
      | some rem =>
        rw [hred] at hrup
        have hrem_sat : Clause.eval val rem = true := reduceClause_sound hpa hred hc_sat
        cases rem with
        | nil =>
          simp [Clause.eval] at hrem_sat
        | cons u us =>
          cases us with
          | nil =>
            have hu_sat : u.eval val = true := by
              simp [Clause.eval] at hrem_sat
              exact hrem_sat
            have hpa' : ∀ x ∈ u :: pa, x.eval val = true := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hu_sat
              · exact hpa x hx'
            exact ih hpa' hrup
          | cons _ _ =>
            simp at hrup

private lemma clause_eval_false_mem {c : Clause} {val : Nat → Bool}
    (hc : Clause.eval val c = false) {l : Lit} (hl_mem : l ∈ c) :
    l.eval val = false := by
  induction c with
  | nil => simp at hl_mem
  | cons l0 ls ih =>
    unfold Clause.eval at hc
    simp only [Bool.or_eq_false_iff] at hc
    rcases List.mem_cons.mp hl_mem with rfl | hmem'
    · exact hc.1
    · exact ih hc.2 hmem'

private lemma clause_eval_false_implies_neg_true {c : Clause} {val : Nat → Bool}
    (hc : Clause.eval val c = false) :
    ∀ x ∈ c.map Lit.neg, x.eval val = true := by
  intro x hx
  obtain ⟨l, hl_mem, rfl⟩ := List.mem_map.mp hx
  rw [Lit.eval_neg, clause_eval_false_mem hc hl_mem]
  rfl

/-- **Pure-Kernel Soundness of RUP Clause Derivation**:
    If `checkRUP db clause hints = true`, then every assignment satisfying `db`
    must also satisfy `clause`. -/
@[ualbf_core_theorem]
theorem checkRUP_sound {db : CNF} {clause : Clause} {hints : List Nat}
    {val : Nat → Bool}
    (hrup : checkRUP db clause hints = true)
    (hdb : CNF.eval val db = true) :
    Clause.eval val clause = true := by
  cases hc : Clause.eval val clause with
  | true => rfl
  | false =>
    exfalso
    exact checkRUPAux_sound hdb (clause_eval_false_implies_neg_true hc) hrup

private lemma deleteClauses_eval {db : CNF} {ids : List Nat} {val : Nat → Bool}
    (hdb : CNF.eval val db = true) :
    CNF.eval val (deleteClauses db ids) = true := by
  induction db with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨cid, c⟩
    unfold CNF.eval at hdb
    simp only [Bool.and_eq_true] at hdb
    unfold deleteClauses
    simp only [List.filter_cons]
    split_ifs
    · unfold CNF.eval
      simp only [Bool.and_eq_true]
      exact ⟨hdb.1, ih hdb.2⟩
    · exact ih hdb.2

/-- **Pure-Kernel Soundness of LRAT Refutation**:
    If `checkLRAT db proof = true`, then `db` is unsatisfiable under every boolean
    assignment `val : Nat → Bool`. -/
@[ualbf_core_theorem]
theorem checkLRAT_sound {db : CNF} {proof : LRATProof}
    (hcheck : checkLRAT db proof = true)
    (val : Nat → Bool) :
    CNF.eval val db = false := by
  cases hdb : CNF.eval val db with
  | false => rfl
  | true =>
    exfalso
    induction proof generalizing db with
    | nil => simp [checkLRAT] at hcheck
    | cons step rest ih =>
      cases step with
      | addRUP id clause hints =>
        unfold checkLRAT at hcheck
        cases hrup : checkRUP db clause hints with
        | false =>
          rw [hrup] at hcheck
          simp at hcheck
        | true =>
          rw [hrup] at hcheck
          simp only [Bool.cond_true] at hcheck
          have hc_sat : Clause.eval val clause = true := checkRUP_sound hrup hdb
          cases clause with
          | nil =>
            simp [Clause.eval] at hc_sat
          | cons l ls =>
            simp only [List.isEmpty_cons, Bool.cond_false] at hcheck
            have hdb' : CNF.eval val ((id, l :: ls) :: db) = true := by
              unfold CNF.eval
              simp only [Bool.and_eq_true]
              exact ⟨hc_sat, hdb⟩
            exact ih hcheck hdb'
      | delClauses ids =>
        unfold checkLRAT at hcheck
        exact ih hcheck (deleteClauses_eval hdb)

/-! ### Part 3: QPN Modular + LTE + Mod-8 Semantic Bridge -/

/-- Mathematical semantics of a `QPNAtom` for a candidate natural number `N`. -/
def QPNAtom.holds (N : ℕ) : QPNAtom → Prop
  | .primeDiv p => p ∣ N
  | .exactVal p e => ExactValuation p (2 * e) N
  | .valGe p k => k ≤ N.factorization p
  | .sigmaMod m r => sigma N % m = r
  | .nMod m r => N % m = r

/-- Classical truth assignment induced by `N` on an atom table `atoms`. -/
noncomputable def qpnVal (N : ℕ) (atoms : List QPNAtom) (v : Nat) : Bool :=
  match atoms[v]? with
  | some a => @decide (a.holds N) (Classical.propDecidable _)
  | none => false

lemma qpnVal_eq_true_iff (N : ℕ) (atoms : List QPNAtom) {v : Nat} {a : QPNAtom}
    (hv : atoms[v]? = some a) :
    qpnVal N atoms v = true ↔ a.holds N := by
  unfold qpnVal
  rw [hv]
  simp

lemma qpnVal_eq_false_iff (N : ℕ) (atoms : List QPNAtom) {v : Nat} {a : QPNAtom}
    (hv : atoms[v]? = some a) :
    qpnVal N atoms v = false ↔ ¬ a.holds N := by
  unfold qpnVal
  rw [hv]
  simp

/-- A clause is semantically valid for `N` under `atoms` iff it evaluates to `true`. -/
def ClauseHolds (N : ℕ) (atoms : List QPNAtom) (c : Clause) : Prop :=
  Clause.eval (qpnVal N atoms) c = true

private lemma cnf_eval_true_of_forall {db : CNF} {val : Nat → Bool}
    (h : ∀ entry ∈ db, Clause.eval val entry.2 = true) :
    CNF.eval val db = true := by
  induction db with
  | nil => rfl
  | cons entry rest ih =>
    unfold CNF.eval
    simp only [Bool.and_eq_true]
    exact ⟨h entry (List.mem_cons_self ..),
      ih (fun e he => h e (List.mem_cons_of_mem entry he))⟩

/-- **QPN LRAT Refutation Bridge Soundness**:
    Given an atom table `atoms`, a CNF database `db` whose every clause is implied by
    `IsQuasiperfect N`, and an LRAT refutation `proof` passing `checkLRAT db proof = true`,
    conclude `¬ IsQuasiperfect N`. -/
@[ualbf_core_theorem]
theorem lrat_qpn_refutation_sound {N : ℕ} (atoms : List QPNAtom) (db : CNF) (proof : LRATProof)
    (hcheck : checkLRAT db proof = true)
    (hsound : IsQuasiperfect N → ∀ entry ∈ db, ClauseHolds N atoms entry.2) :
    ¬ IsQuasiperfect N := by
  intro h_qpn
  have hdb_true : CNF.eval (qpnVal N atoms) db = true :=
    cnf_eval_true_of_forall (hsound h_qpn)
  have hdb_false := checkLRAT_sound hcheck (qpnVal N atoms)
  rw [hdb_true] at hdb_false
  simp at hdb_false

/-! ### Part 5: Proven QPN Clause-Generation Rules (Modular + LTE + Mod-8 + Cyclotomic) -/

/-- Helper: positive unit clause `[⟨v, true⟩]` holds whenever `a.holds N`. -/
lemma unit_pos_clause_holds {N : ℕ} {atoms : List QPNAtom} {v : Nat} {a : QPNAtom}
    (hv : atoms[v]? = some a) (ha : a.holds N) :
    ClauseHolds N atoms [⟨v, true⟩] := by
  unfold ClauseHolds Clause.eval Lit.eval
  simp [(qpnVal_eq_true_iff N atoms hv).mpr ha]

/-- Helper: negative unit clause `[⟨v, false⟩]` holds whenever `¬ a.holds N`. -/
lemma unit_neg_clause_holds {N : ℕ} {atoms : List QPNAtom} {v : Nat} {a : QPNAtom}
    (hv : atoms[v]? = some a) (ha : ¬ a.holds N) :
    ClauseHolds N atoms [⟨v, false⟩] := by
  unfold ClauseHolds Clause.eval Lit.eval
  simp [(qpnVal_eq_false_iff N atoms hv).mpr ha]

/-- Helper: binary implication clause `[⟨v1, false⟩, ⟨v2, true⟩]` holds whenever
    `a1.holds N → a2.holds N`. -/
lemma impl_clause_holds {N : ℕ} {atoms : List QPNAtom} {v1 v2 : Nat} {a1 a2 : QPNAtom}
    (hv1 : atoms[v1]? = some a1) (hv2 : atoms[v2]? = some a2)
    (himp : a1.holds N → a2.holds N) :
    ClauseHolds N atoms [⟨v1, false⟩, ⟨v2, true⟩] := by
  unfold ClauseHolds
  by_cases h1 : a1.holds N
  · have h2 : a2.holds N := himp h1
    simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv2).mpr h2]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv1).mpr h1]

/-- Helper: binary mutual-exclusion clause `[⟨v1, false⟩, ⟨v2, false⟩]` holds whenever
    `¬ (a1.holds N ∧ a2.holds N)`. -/
lemma mutex_clause_holds {N : ℕ} {atoms : List QPNAtom} {v1 v2 : Nat} {a1 a2 : QPNAtom}
    (hv1 : atoms[v1]? = some a1) (hv2 : atoms[v2]? = some a2)
    (hmutex : a1.holds N → ¬ a2.holds N) :
    ClauseHolds N atoms [⟨v1, false⟩, ⟨v2, false⟩] := by
  unfold ClauseHolds
  by_cases h1 : a1.holds N
  · have h2 : ¬ a2.holds N := hmutex h1
    simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv2).mpr h2]
  · simp [Clause.eval, Lit.eval, (qpnVal_eq_false_iff N atoms hv1).mpr h1]

/-- **Mod-8 Valuation Clause**: if `p` is prime with `p ≡ 5 (mod 8)`, then `p^2 ‖ N` is impossible. -/
@[ualbf_core_theorem]
theorem qpn_mod8_5_forbids_exp2 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p.Prime) (hmod : p % 8 = 5) :
    ¬ ExactValuation p 2 N := by
  intro hex
  have hp_dvd : p ∣ N := dvd_trans (dvd_pow_self p (by decide)) hex.1
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, h_qpn.1.ne'⟩
  have hge6 : 6 ≤ N.factorization p := val_ge_6_of_mod8_5 h_qpn hp_mem hmod
  have hpow : p ^ 3 ∣ N :=
    (hp.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr (by omega)
  exact hex.2 hpow

/-- **Mod-8 Valuation Clause**: if `p` is prime with `p ≡ 3 (mod 8)`, then `p^2 ‖ N` is impossible. -/
@[ualbf_core_theorem]
theorem qpn_mod8_3_forbids_exp2 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p.Prime) (hmod : p % 8 = 3) :
    ¬ ExactValuation p 2 N := by
  intro hex
  have hp_dvd : p ∣ N := dvd_trans (dvd_pow_self p (by decide)) hex.1
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, h_qpn.1.ne'⟩
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_mem
  have hmod4 : N.factorization p % 4 = 0 := qpn_exp_mod8_3 h_qpn hp_mem hmod
  have hpow : p ^ 3 ∣ N :=
    (hp.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr (by omega)
  exact hex.2 hpow

/-- **LTE / Mod-3 Valuation Clause**: if `3 ∣ N` and `p ≡ 1 (mod 3)`, then `p^2 ‖ N` is impossible. -/
@[ualbf_core_theorem]
theorem qpn_div3_mod3_forbids_exp2 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hp : p.Prime) (hmod : p % 3 = 1) :
    ¬ ExactValuation p 2 N := by
  intro hex
  have hp_dvd : p ∣ N := dvd_trans (dvd_pow_self p (by decide)) hex.1
  have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_dvd, h_qpn.1.ne'⟩
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_mem
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
  have hne : (N.factorization p + 1) % 3 ≠ 0 := qpn_exp_mod3_rule h_qpn h3 hp_mem hmod
  have hpow : p ^ 3 ∣ N :=
    (hp.pow_dvd_iff_le_factorization h_qpn.1.ne').mpr (by omega)
  exact hex.2 hpow

/-! ### Part 5: Kernel-Verified Coupled Modular + LTE + Mod-8 LRAT Refutation Demo -/

theorem coupledDemoProof_valid : checkLRAT coupledDemoCNF coupledDemoProof = true := by
  decide

/-- **End-to-End Pure-Kernel LRAT Refutation of a Coupled Modular + LTE + Mod-8 Branch**:
    No quasiperfect number `N` can satisfy `3 ∣ N`, `11 ∣ N`, and
    `ExactValuation 3 4 N ∨ ExactValuation 5 2 N ∨ ExactValuation 7 2 N`.
    Verified via `checkLRAT` inside the Lean kernel with ZERO `Lean.ofReduceBool`. -/
@[ualbf_core_theorem]
theorem lrat_coupled_modular_lte_mod8_refutation {N : ℕ}
    (h3 : 3 ∣ N)
    (h11 : 11 ∣ N)
    (hdisj : ExactValuation 3 4 N ∨ ExactValuation 5 2 N ∨ ExactValuation 7 2 N) :
    ¬ IsQuasiperfect N := by
  refine lrat_qpn_refutation_sound coupledDemoAtoms coupledDemoCNF coupledDemoProof
    coupledDemoProof_valid ?_
  intro h_qpn entry hentry
  unfold coupledDemoCNF at hentry
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- C1: `3 ∣ N`
    exact unit_pos_clause_holds (v := 0) (a := .primeDiv 3) rfl h3
  · -- C2: `11 ∣ N`
    exact unit_pos_clause_holds (v := 1) (a := .primeDiv 11) rfl h11
  · -- C3: `3^4 ‖ N ∨ 5^2 ‖ N ∨ 7^2 ‖ N`
    unfold ClauseHolds
    rcases hdisj with h34 | h52 | h72
    · have ht := (qpnVal_eq_true_iff N coupledDemoAtoms (v := 2) (a := .exactVal 3 2) rfl).mpr h34
      simp [Clause.eval, Lit.eval, ht]
    · have ht := (qpnVal_eq_true_iff N coupledDemoAtoms (v := 3) (a := .exactVal 5 1) rfl).mpr h52
      simp [Clause.eval, Lit.eval, ht]
    · have ht := (qpnVal_eq_true_iff N coupledDemoAtoms (v := 4) (a := .exactVal 7 1) rfl).mpr h72
      simp [Clause.eval, Lit.eval, ht]
  · -- C4: `¬(3^4 ‖ N) ∨ ¬(11 ∣ N)` (cyclotomic exclusion `11 ∣ σ(3^4) = 121`)
    refine mutex_clause_holds (v1 := 2) (v2 := 1) (a1 := .exactVal 3 2) (a2 := .primeDiv 11)
      rfl rfl ?_
    intro h34
    have h11_dvd : 11 ∣ sigma (3 ^ (2 * 2)) := by
      have hsig : sigma (3 ^ (2 * 2)) = 121 := by decide
      rw [hsig]
      decide
    exact qpn_exact_val_sigma_not_dvd h_qpn Nat.prime_three (by decide) h34 h11_dvd
  · -- C5: `¬(5^2 ‖ N)` (Legendre–Cattaneo mod-8 rule)
    exact unit_neg_clause_holds (v := 3) (a := .exactVal 5 1) rfl
      (qpn_mod8_5_forbids_exp2 h_qpn (by decide) (by decide))
  · -- C6: `¬(3 ∣ N) ∨ ¬(7^2 ‖ N)` (LTE / Hagis–Cohen mod-3 rule)
    refine mutex_clause_holds (v1 := 0) (v2 := 4) (a1 := .primeDiv 3) (a2 := .exactVal 7 1)
      rfl rfl ?_
    intro h3'
    exact qpn_div3_mod3_forbids_exp2 h_qpn h3' (by decide) (by decide)
  · -- C7: `¬(3 ∣ N) ∨ σ(N) % 1296 = 163` (LTE `val_3_ge_4` + mod-1296)
    refine impl_clause_holds (v1 := 0) (v2 := 5) (a1 := .primeDiv 3) (a2 := .sigmaMod 1296 163)
      rfl rfl ?_
    exact qpn_sigma_mod_1296_of_3_dvd h_qpn

end UALBF.Certificate.LRATBridge
