import Mathlib.Tactic.Lemma
import NumberTheory.Attributes
import Quasiperfect.Kernel.LRATCore

/-!
# Pure-Kernel Soundness of RUP Clause Derivation

Proves literal/clause evaluation lemmas and `checkRUP_sound` for
`UALBF.Certificate.LRATBridge`.
-/

namespace UALBF.Certificate.LRATBridge

/-! ### Part 1: Literal & Clause Evaluation Helpers -/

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

lemma beq_eq_false_iff (a b : Lit) : (a == b) = false ↔ a ≠ b := by
  constructor
  · intro h hab
    have ht := (beq_eq_true_iff a b).mpr hab
    rw [h] at ht
    simp at ht
  · intro hne
    cases h : (a == b) with
    | false => rfl
    | true => exact absurd ((beq_eq_true_iff a b).mp h) hne

end Lit

/-! ### Part 2: Pure-Kernel Soundness of `checkRUP` -/

lemma lookupClause_sound {db : CNF} {id : Nat} {c : Clause}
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

lemma litIn_iff_mem {l : Lit} {pa : List Lit} :
    litIn l pa = true ↔ l ∈ pa := by
  induction pa with
  | nil => simp [litIn]
  | cons x xs ih =>
    unfold litIn
    cases heq : (x == l) with
    | true =>
      have hxl : x = l := (Lit.beq_eq_true_iff x l).mp heq
      subst hxl
      simp
    | false =>
      have hne : x ≠ l := (Lit.beq_eq_false_iff x l).mp heq
      simp only [Bool.cond_false, List.mem_cons]
      constructor
      · intro h; exact Or.inr (ih.mp h)
      · rintro (rfl | h)
        · exact absurd rfl hne
        · exact ih.mpr h

lemma litIn_sound {l : Lit} {pa : List Lit} {val : Nat → Bool}
    (hpa : ∀ x ∈ pa, x.eval val = true)
    (hin : litIn l pa = true) :
    l.eval val = true :=
  hpa l (litIn_iff_mem.mp hin)

lemma reduceClause_sound {pa : List Lit} {c rem : Clause} {val : Nat → Bool}
    (hpa : ∀ x ∈ pa, x.eval val = true)
    (hred : reduceClause pa c = some rem)
    (hc : Clause.eval val c = true) :
    Clause.eval val rem = true := by
  induction c generalizing rem with
  | nil => simp [Clause.eval] at hc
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

lemma checkRUPAux_sound {db : CNF} {pa : List Lit} {hints : List Nat}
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
        | nil => simp [Clause.eval] at hrem_sat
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
          | cons _ _ => simp at hrup

lemma clause_eval_true_iff {c : Clause} {val : Nat → Bool} :
    Clause.eval val c = true ↔ ∃ l ∈ c, l.eval val = true := by
  induction c with
  | nil => simp [Clause.eval]
  | cons l ls ih =>
    unfold Clause.eval
    simp only [Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (hl | ⟨x, hx, hxe⟩)
      · exact ⟨l, Or.inl rfl, hl⟩
      · exact ⟨x, Or.inr hx, hxe⟩
    · rintro ⟨x, rfl | hx, hxe⟩
      · exact Or.inl hxe
      · exact Or.inr ⟨x, hx, hxe⟩

lemma clause_eval_false_mem {c : Clause} {val : Nat → Bool}
    (hc : Clause.eval val c = false) {l : Lit} (hl_mem : l ∈ c) :
    l.eval val = false := by
  cases h : l.eval val with
  | false => rfl
  | true =>
    have hsat := clause_eval_true_iff.mpr ⟨l, hl_mem, h⟩
    rw [hc] at hsat
    simp at hsat

lemma clause_eval_false_implies_neg_true {c : Clause} {val : Nat → Bool}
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

end UALBF.Certificate.LRATBridge
