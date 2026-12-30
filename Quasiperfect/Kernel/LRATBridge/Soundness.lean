import Mathlib.Tactic.SplitIfs
import Quasiperfect.Kernel.LRATBridge.RUP

/-!
# Pure-Kernel Soundness of RAT and Full LRAT Verification

Proves:
- `checkRAT_sound`: equisatisfiability under flipping `pivot` in any satisfying
  assignment of `db` (constructing a satisfying assignment of `(id, clause) :: db`).
- `checkLRAT_sound`: any CNF refuted by `checkLRAT` (using `addRUP`, `addRAT`, and
  `delClauses`) is unsatisfiable under all boolean assignments `val : Nat → Bool`.
-/

namespace UALBF.Certificate.LRATBridge

/-! ### Part 1: Pure-Kernel Soundness of `checkRAT` (Equisatisfiability under Pivot Flip) -/

/-- Flip the boolean truth value of variable `v` in assignment `val`. -/
def flipVar (val : Nat → Bool) (v : Nat) : Nat → Bool :=
  fun x => if x = v then !(val v) else val x

private lemma lit_eval_flipVar_eq_var (val : Nat → Bool) (l : Lit) :
    l.eval (flipVar val l.var) = !(l.eval val) := by
  cases l with
  | mk v p => cases p <;> cases h : val v <;> simp [Lit.eval, flipVar, h]

private lemma lit_eval_flipVar_ne_var (val : Nat → Bool) {l : Lit} {v : Nat}
    (hne : l.var ≠ v) :
    l.eval (flipVar val v) = l.eval val := by
  cases l with
  | mk w p =>
    have hwn : w ≠ v := hne
    cases p <;> simp [Lit.eval, flipVar, hwn]

private lemma lit_eq_or_neg_of_same_var {a b : Lit} (hvar : a.var = b.var) :
    a = b ∨ a = b.neg := by
  cases a with
  | mk va pa =>
    cases b with
    | mk vb pb =>
      dsimp only at hvar
      subst hvar
      cases pa <;> cases pb <;> simp [Lit.neg]

private lemma propagateRUPHints_sound {db : CNF} {pa : List Lit} {hints : List Nat}
    {val : Nat → Bool}
    (hdb : CNF.eval val db = true)
    (hpa : ∀ x ∈ pa, x.eval val = true) :
    match propagateRUPHints db pa hints with
    | .conflict => False
    | .ok pa' => ∀ x ∈ pa', x.eval val = true
    | .fail => True := by
  induction hints generalizing pa with
  | nil => exact hpa
  | cons hid rest ih =>
    unfold propagateRUPHints
    cases hlook : lookupClause db hid with
    | none => trivial
    | some c =>
      dsimp only
      have hc_sat : Clause.eval val c = true := lookupClause_sound hdb hlook
      cases hred : reduceClause pa c with
      | none => trivial
      | some rem =>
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
            exact ih hpa'
          | cons _ _ => trivial

private lemma clauseSatOther_sound {pivotNeg : Lit} {pa : List Lit} {d : Clause}
    (h : clauseSatOther pivotNeg pa d = true) :
    ∃ l ∈ d, l ≠ pivotNeg ∧ l ∈ pa := by
  induction d with
  | nil => simp [clauseSatOther] at h
  | cons l ls ih =>
    unfold clauseSatOther at h
    cases hc : (!(l == pivotNeg) && litIn l pa) with
    | true =>
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact ⟨l, List.mem_cons_self .., (Lit.beq_eq_false_iff l pivotNeg).mp hc.1,
        litIn_iff_mem.mp hc.2⟩
    | false =>
      rw [hc] at h
      simp only [Bool.cond_false] at h
      obtain ⟨x, hx, hne, hpa⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem l hx, hne, hpa⟩

private lemma checkRATClauses_sound {db entries : CNF} {pivot : Lit} {pa1 : List Lit}
    {ratHints : List (Nat × List Nat)} {val : Nat → Bool}
    (hdb : CNF.eval val db = true)
    (hentries : CNF.eval val entries = true)
    (hpivot_false : pivot.eval val = false)
    (hpa1 : ∀ x ∈ pa1, x.eval val = true)
    (hcheck : checkRATClauses db pivot pa1 ratHints entries = true) :
    CNF.eval (flipVar val pivot.var) entries = true := by
  have hpivot_flip : pivot.eval (flipVar val pivot.var) = true := by
    rw [lit_eval_flipVar_eq_var, hpivot_false]; rfl
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨cid, d⟩
    unfold CNF.eval at hentries ⊢
    simp only [Bool.and_eq_true] at hentries ⊢
    unfold checkRATClauses at hcheck
    simp only [Bool.and_eq_true] at hcheck
    refine ⟨?_, ih hentries.2 hcheck.2⟩
    have h_entry := hcheck.1
    cases hneg_in : litIn pivot.neg d with
    | false =>
      obtain ⟨l, hl_mem, hl_val⟩ := clause_eval_true_iff.mp hentries.1
      have hl_ne_var : l.var ≠ pivot.var := by
        intro hvar
        rcases lit_eq_or_neg_of_same_var hvar with rfl | rfl
        · rw [hpivot_false] at hl_val; simp at hl_val
        · have hin : litIn pivot.neg d = true := litIn_iff_mem.mpr hl_mem
          rw [hneg_in] at hin; simp at hin
      refine clause_eval_true_iff.mpr ⟨l, hl_mem, ?_⟩
      rw [lit_eval_flipVar_ne_var val hl_ne_var, hl_val]
    | true =>
      rw [hneg_in] at h_entry
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h_entry
      cases htaut : (litIn pivot d || clauseSatOther pivot.neg pa1 d) with
      | true =>
        simp only [Bool.or_eq_true] at htaut
        rcases htaut with hp_mem | hother
        · exact clause_eval_true_iff.mpr ⟨pivot, litIn_iff_mem.mp hp_mem, hpivot_flip⟩
        · obtain ⟨l, hl_mem, hl_ne_neg, hl_pa⟩ := clauseSatOther_sound hother
          have hl_val : l.eval val = true := hpa1 l hl_pa
          have hl_ne_var : l.var ≠ pivot.var := by
            intro hvar
            rcases lit_eq_or_neg_of_same_var hvar with rfl | rfl
            · rw [hpivot_false] at hl_val; simp at hl_val
            · exact hl_ne_neg rfl
          refine clause_eval_true_iff.mpr ⟨l, hl_mem, ?_⟩
          rw [lit_eval_flipVar_ne_var val hl_ne_var, hl_val]
      | false =>
        rw [htaut] at h_entry
        simp only [Bool.false_eq_true, ↓reduceIte] at h_entry
        simp only [Bool.or_eq_false_iff] at htaut
        cases hlook : lookupRatHints cid ratHints with
        | none =>
          rw [hlook] at h_entry
          simp at h_entry
        | some rHints =>
          rw [hlook] at h_entry
          cases hd_flip : Clause.eval (flipVar val pivot.var) d with
          | true => rfl
          | false =>
            exfalso
            have hpa_res :
                ∀ x ∈ (d.filter fun l => !(l == pivot.neg)).map Lit.neg ++ pa1,
                  x.eval val = true := by
              intro x hx
              rcases List.mem_append.mp hx with hres | hpa
              · obtain ⟨l, hl_filt, rfl⟩ := List.mem_map.mp hres
                obtain ⟨hl_mem, hl_ne_neg_b⟩ := List.mem_filter.mp hl_filt
                have hl_ne_neg : l ≠ pivot.neg :=
                  (Lit.beq_eq_false_iff l pivot.neg).mp (by simpa using hl_ne_neg_b)
                have hl_ne_piv : l ≠ pivot := by
                  rintro rfl
                  have := litIn_iff_mem.mpr hl_mem
                  rw [htaut.1] at this; simp at this
                have hl_ne_var : l.var ≠ pivot.var := by
                  intro hvar
                  rcases lit_eq_or_neg_of_same_var hvar with rfl | rfl
                  · exact hl_ne_piv rfl
                  · exact hl_ne_neg rfl
                have hl_flip_false := clause_eval_false_mem hd_flip hl_mem
                rw [lit_eval_flipVar_ne_var val hl_ne_var] at hl_flip_false
                rw [Lit.eval_neg, hl_flip_false]
                rfl
              · exact hpa1 x hpa
            exact checkRUPAux_sound hdb hpa_res h_entry

/-- **Pure-Kernel Soundness of RAT Clause Addition (Equisatisfiability)**:
    If `checkRAT db pivot clause rupHints ratHints = true` and `val` satisfies `db`,
    then either `val` already satisfies `(id, clause) :: db` or flipping `pivot.var`
    yields an assignment `val'` satisfying `(id, clause) :: db`. -/
@[ualbf_core_theorem]
theorem checkRAT_sound {db : CNF} {id : Nat} {pivot : Lit} {clause : Clause}
    {rupHints : List Nat} {ratHints : List (Nat × List Nat)}
    {val : Nat → Bool}
    (hrat : checkRAT db pivot clause rupHints ratHints = true)
    (hdb : CNF.eval val db = true) :
    ∃ val' : Nat → Bool, CNF.eval val' ((id, clause) :: db) = true := by
  cases hc : Clause.eval val clause with
  | true =>
    refine ⟨val, ?_⟩
    unfold CNF.eval
    simp only [Bool.and_eq_true]
    exact ⟨hc, hdb⟩
  | false =>
    unfold checkRAT at hrat
    cases hpiv_in : litIn pivot clause with
    | false =>
      rw [hpiv_in] at hrat
      simp at hrat
    | true =>
      rw [hpiv_in] at hrat
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrat
      have hpiv_mem : pivot ∈ clause := litIn_iff_mem.mp hpiv_in
      have hpiv_false : pivot.eval val = false := clause_eval_false_mem hc hpiv_mem
      have hpa0 : ∀ x ∈ clause.map Lit.neg, x.eval val = true :=
        clause_eval_false_implies_neg_true hc
      have hprop := propagateRUPHints_sound hdb hpa0 (hints := rupHints)
      cases hres : propagateRUPHints db (clause.map Lit.neg) rupHints with
      | fail =>
        rw [hres] at hrat
        simp at hrat
      | conflict =>
        rw [hres] at hprop
        exact False.elim hprop
      | ok pa1 =>
        rw [hres] at hrat hprop
        refine ⟨flipVar val pivot.var, ?_⟩
        unfold CNF.eval
        simp only [Bool.and_eq_true]
        refine ⟨?_, checkRATClauses_sound hdb hdb hpiv_false hprop hrat⟩
        refine clause_eval_true_iff.mpr ⟨pivot, hpiv_mem, ?_⟩
        rw [lit_eval_flipVar_eq_var, hpiv_false]
        rfl

/-! ### Part 2: Pure-Kernel Soundness of Full `checkLRAT` (RUP + RAT + Deletion) -/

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

/-- **Pure-Kernel Soundness of Full LRAT Refutation (RUP + RAT + Deletion)**:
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
    induction proof generalizing db val with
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
          | nil => simp [Clause.eval] at hc_sat
          | cons l ls =>
            simp only [List.isEmpty_cons, Bool.cond_false] at hcheck
            have hdb' : CNF.eval val ((id, l :: ls) :: db) = true := by
              unfold CNF.eval
              simp only [Bool.and_eq_true]
              exact ⟨hc_sat, hdb⟩
            exact ih hcheck val hdb'
      | addRAT id pivot clause rupHints ratHints =>
        unfold checkLRAT at hcheck
        cases hrat : checkRAT db pivot clause rupHints ratHints with
        | false =>
          rw [hrat] at hcheck
          simp at hcheck
        | true =>
          rw [hrat] at hcheck
          simp only [Bool.cond_true] at hcheck
          obtain ⟨val', hdb'⟩ := checkRAT_sound (id := id) hrat hdb
          exact ih hcheck val' hdb'
      | delClauses ids =>
        unfold checkLRAT at hcheck
        exact ih hcheck val (deleteClauses_eval hdb)

end UALBF.Certificate.LRATBridge
