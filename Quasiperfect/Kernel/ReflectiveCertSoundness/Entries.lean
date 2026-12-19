import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.ReflectiveCertCore
import Quasiperfect.HagisCohen
/-!
# Shared Partition-State & Mod-8 Soundness (`ReflectiveCertSoundness.Entries`)

Proves soundness of `ValidEntries`, product bounds, `hasPrime`, `updateEntry`,
`getEntry?`, and canonical Cattaneo mod-8 admissibility (`allowedMod8`, `checkMod8Invalid`).
-/

namespace UALBF.QPN.ReflectiveCertSoundness

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.HagisCohen

/-! ### Part 1: ValidEntries and Product Bounds -/

def ValidEntries (N : ℕ) (es : List Entry) : Prop :=
  (es.map Entry.p).Nodup ∧
  ∀ x ∈ es, x.p ∈ N.primeFactors ∧ x.e ≤ N.factorization x.p ∧
    (x.fixed = true → N.factorization x.p = x.e)

lemma validEntries_subset {N : ℕ} {es : List Entry} (h : ValidEntries N es) :
    (es.map Entry.p).toFinset ⊆ N.primeFactors := by
  intro p hp
  rw [List.mem_toFinset, List.mem_map] at hp
  rcases hp with ⟨x, hx, rfl⟩
  exact (h.2 x hx).1

lemma validEntries_bounds {N : ℕ} {es : List Entry} (h : ValidEntries N es) :
    0 < lDenOf es ∧
    0 < uDenOf es ∧
    lDenOf es ≤ prodPow N (es.map Entry.p).toFinset ∧
    lNumOf es * prodPow N (es.map Entry.p).toFinset ≤
      lDenOf es * prodSigma N (es.map Entry.p).toFinset ∧
    prodSigma N (es.map Entry.p).toFinset * uDenOf es ≤
      prodPow N (es.map Entry.p).toFinset * uNumOf es := by
  induction es with
  | nil =>
    simp [lDenOf, uDenOf, lNumOf, uNumOf, prodPow, prodSigma]
  | cons x xs ih =>
    have hnodup : x.p ∉ xs.map Entry.p ∧ (xs.map Entry.p).Nodup := by
      simpa using h.1
    have hx := h.2 x (List.mem_cons_self ..)
    have hxs : ValidEntries N xs := ⟨hnodup.2, fun y hy => h.2 y (List.mem_cons_of_mem _ hy)⟩
    obtain ⟨hld_pos, hud_pos, hld_le, hlo, hhi⟩ := ih hxs
    have hprime : x.p.Prime := Nat.prime_of_mem_primeFactors hx.1
    have hx_not_mem : x.p ∉ (xs.map Entry.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hset : ((x :: xs).map Entry.p).toFinset = insert x.p (xs.map Entry.p).toFinset := by
      simp [List.toFinset_cons]
    have hP_eq : prodPow N ((x :: xs).map Entry.p).toFinset =
        x.p ^ (N.factorization x.p) * prodPow N (xs.map Entry.p).toFinset := by
      rw [hset, prodPow, Finset.prod_insert hx_not_mem]; rfl
    have hS_eq : prodSigma N ((x :: xs).map Entry.p).toFinset =
        sigma (x.p ^ (N.factorization x.p)) * prodSigma N (xs.map Entry.p).toFinset := by
      rw [hset, prodSigma, Finset.prod_insert hx_not_mem]; rfl
    have hpe_pos : 0 < x.p ^ x.e := Nat.pow_pos hprime.pos
    have hpm1_pos : 0 < x.p - 1 := by have := hprime.two_le; omega
    have hpe_le : x.p ^ x.e ≤ x.p ^ (N.factorization x.p) :=
      Nat.pow_le_pow_right hprime.pos hx.2.1
    have hsig_mono : sigmaPP x.p x.e * x.p ^ (N.factorization x.p) ≤
        x.p ^ x.e * sigma (x.p ^ (N.factorization x.p)) := by
      rw [sigmaPP_eq_sigma hprime]
      exact sigma_pp_mono hprime hx.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.mul_pos hpe_pos hld_pos
    · unfold uDenOf
      cases x.fixed
      · exact Nat.mul_pos hpm1_pos hud_pos
      · exact Nat.mul_pos hpe_pos hud_pos
    · rw [hP_eq]; exact Nat.mul_le_mul hpe_le hld_le
    · rw [hP_eq, hS_eq]
      change (sigmaPP x.p x.e * lNumOf xs) *
          (x.p ^ (N.factorization x.p) * prodPow N (xs.map Entry.p).toFinset) ≤
        (x.p ^ x.e * lDenOf xs) *
          (sigma (x.p ^ (N.factorization x.p)) * prodSigma N (xs.map Entry.p).toFinset)
      calc (sigmaPP x.p x.e * lNumOf xs) *
            (x.p ^ (N.factorization x.p) * prodPow N (xs.map Entry.p).toFinset)
          = (sigmaPP x.p x.e * x.p ^ (N.factorization x.p)) *
            (lNumOf xs * prodPow N (xs.map Entry.p).toFinset) := by ring
        _ ≤ (x.p ^ x.e * sigma (x.p ^ (N.factorization x.p))) *
            (lDenOf xs * prodSigma N (xs.map Entry.p).toFinset) := Nat.mul_le_mul hsig_mono hlo
        _ = (x.p ^ x.e * lDenOf xs) *
            (sigma (x.p ^ (N.factorization x.p)) * prodSigma N (xs.map Entry.p).toFinset) := by ring
    · rw [hP_eq, hS_eq]
      unfold uDenOf uNumOf
      simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_sub_eq, nat_mul_eq, nat_pow_eq]
      cases hf : x.fixed
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heul : sigma (x.p ^ (N.factorization x.p)) * (x.p - 1) ≤
            x.p ^ (N.factorization x.p) * x.p := le_of_lt (sigma_pp_lt_euler hprime)
        calc (sigma (x.p ^ (N.factorization x.p)) * prodSigma N (xs.map Entry.p).toFinset) *
              ((x.p - 1) * uDenOf xs)
            = (sigma (x.p ^ (N.factorization x.p)) * (x.p - 1)) *
              (prodSigma N (xs.map Entry.p).toFinset * uDenOf xs) := by ring
          _ ≤ (x.p ^ (N.factorization x.p) * x.p) *
              (prodPow N (xs.map Entry.p).toFinset * uNumOf xs) := Nat.mul_le_mul heul hhi
          _ = (x.p ^ (N.factorization x.p) * prodPow N (xs.map Entry.p).toFinset) *
              (x.p * uNumOf xs) := by ring
      · simp only [↓reduceIte]
        have heq := hx.2.2 hf
        rw [sigmaPP_eq_sigma hprime, heq]
        calc (sigma (x.p ^ x.e) * prodSigma N (xs.map Entry.p).toFinset) *
              (x.p ^ x.e * uDenOf xs)
            = (sigma (x.p ^ x.e) * x.p ^ x.e) *
              (prodSigma N (xs.map Entry.p).toFinset * uDenOf xs) := by ring
          _ ≤ (sigma (x.p ^ x.e) * x.p ^ x.e) *
              (prodPow N (xs.map Entry.p).toFinset * uNumOf xs) := Nat.mul_le_mul_left _ hhi
          _ = (x.p ^ x.e * prodPow N (xs.map Entry.p).toFinset) *
              (sigma (x.p ^ x.e) * uNumOf xs) := by ring

lemma validEntries_lDen_le_N {N : ℕ} (h_qpn : IsQuasiperfect N)
    {es : List Entry} (h : ValidEntries N es) : lDenOf es ≤ N := by
  have hsub := validEntries_subset h
  have hle := (validEntries_bounds h).2.2.1
  have hsplit := prodPow_split h_qpn.1.ne' hsub
  have hR_pos := prodPow_pos (N.primeFactors \ (es.map Entry.p).toFinset) Finset.sdiff_subset
  have hP_le : prodPow N (es.map Entry.p).toFinset ≤ N := by
    calc prodPow N (es.map Entry.p).toFinset
        ≤ prodPow N (es.map Entry.p).toFinset *
          prodPow N (N.primeFactors \ (es.map Entry.p).toFinset) :=
          Nat.le_mul_of_pos_right _ hR_pos
      _ = N := hsplit.symm
  exact le_trans hle hP_le

lemma hasPrime_sound {N q : ℕ} {es : List Entry} (hv : ValidEntries N es)
    (h : hasPrime q es = true) : q ∈ N.primeFactors := by
  induction es with
  | nil => simp [hasPrime] at h
  | cons x xs ih =>
    unfold hasPrime at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    by_cases hq : x.p = q
    · subst hq; exact (hv.2 x (List.mem_cons_self ..)).1
    · simp only [Nat.beq_eq, hq, ↓reduceIte] at h
      have hxs : ValidEntries N xs :=
        ⟨(List.nodup_cons.mp hv.1).2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
      exact ih hxs h

lemma getEntry?_eq_getElem? (idx : ℕ) (es : List Entry) :
    getEntry? idx es = es[idx]? := by
  induction es generalizing idx with
  | nil => cases idx <;> rfl
  | cons x xs ih =>
    cases idx with
    | zero => rfl
    | succ i => exact ih i

lemma updateEntry_valid {N idx e' : ℕ} {f' : Bool} {es : List Entry} {x : Entry}
    (hv : ValidEntries N es) (hget : es[idx]? = some x)
    (he' : e' ≤ N.factorization x.p) (hf' : f' = true → N.factorization x.p = e') :
    ValidEntries N (updateEntry idx e' f' es) ∧
    ((updateEntry idx e' f' es).map Entry.p = es.map Entry.p) ∧
    (∀ y ∈ updateEntry idx e' f' es, ∃ z ∈ es, y.p = z.p) := by
  induction es generalizing idx with
  | nil => simp at hget
  | cons a as ih =>
    cases idx with
    | zero =>
      simp at hget
      subst hget
      have hmap : (updateEntry 0 e' f' (a :: as)).map Entry.p = (a :: as).map Entry.p := rfl
      refine ⟨⟨by rw [hmap]; exact hv.1, ?_⟩, hmap, ?_⟩
      · intro y hy
        simp only [updateEntry, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨(hv.2 a (List.mem_cons_self ..)).1, he', hf'⟩
        · exact hv.2 y (List.mem_cons_of_mem _ hy)
      · intro y hy
        simp only [updateEntry, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨a, List.mem_cons_self .., rfl⟩
        · exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
    | succ i =>
      simp at hget
      have hnodup := List.nodup_cons.mp hv.1
      have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
      obtain ⟨hv', hmap', hmem'⟩ := ih has hget
      have hmap : (updateEntry (i + 1) e' f' (a :: as)).map Entry.p = (a :: as).map Entry.p := by
        simp [updateEntry, hmap']
      refine ⟨⟨by rw [hmap]; exact hv.1, ?_⟩, hmap, ?_⟩
      · intro y hy
        simp only [updateEntry, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hv.2 y (List.mem_cons_self ..)
        · exact hv'.2 y hy
      · intro y hy
        simp only [updateEntry, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨y, List.mem_cons_self .., rfl⟩
        · obtain ⟨z, hz, hzp⟩ := hmem' y hy
          exact ⟨z, List.mem_cons_of_mem _ hz, hzp⟩

/-! ### Part 2: Canonical Cattaneo Mod-8 Admissibility Soundness -/

lemma allowedMod8_of_qpn {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    allowedMod8 p (N.factorization p) = true := by
  unfold allowedMod8
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mod_eq, nat_beq_eq_beq]
  by_cases h1 : p % 8 = 1
  · simp only [h1, beq_self_eq_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
    exact qpn_exp_mod8_1 h_qpn hp h1
  · simp only [beq_iff_eq, h1, ↓reduceIte]
    by_cases h3 : p % 8 = 3
    · simp only [h3, ↓reduceIte, beq_iff_eq]
      exact qpn_exp_mod8_3 h_qpn hp h3
    · simp only [h3, ↓reduceIte]
      by_cases h5 : p % 8 = 5
      · simp only [h5, ↓reduceIte, Bool.or_eq_true, beq_iff_eq]
        exact qpn_exp_mod8_5 h_qpn hp h5
      · simp only [h5, ↓reduceIte]

lemma checkMod8Invalid_sound {N p k : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hcheck : checkMod8Invalid p k = true) :
    N.factorization p ≠ k := by
  intro heq
  unfold checkMod8Invalid at hcheck
  have hadm := allowedMod8_of_qpn h_qpn hp
  rw [heq] at hadm
  rw [hadm] at hcheck
  simp at hcheck

end UALBF.QPN.ReflectiveCertSoundness
