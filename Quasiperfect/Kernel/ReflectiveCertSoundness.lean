import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.ReflectiveCertCore
import Quasiperfect.HagisCohen
/-!
# Shared Soundness Library for QPN Reflective Verifiers (Layer 2)

Proves shared soundness theorems for the partition-state, abundancy, Euler-tail,
wheel-sweep, and multilinear-lift helpers in `UALBF.QPN.ReflectiveCertCore`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.ReflectiveCertSoundness

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.BasicProperties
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

/-! ### Part 2: Abundancy, Range, Modular, and Euler Tail Soundness -/

lemma isAbundantNat_sound {lNum lDen pMin : ℕ} (h : isAbundantNat lNum lDen pMin = true) :
    2 * lDen < lNum ∧ lDen < (lNum - 2 * lDen) * pMin := by
  unfold isAbundantNat at h
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_sub_eq, nat_mul_eq, Nat.blt_eq] at h
  split_ifs at h with h1
  exact ⟨h1, Nat.blt_eq.mp h⟩

lemma allInRange_sound {lo hi : ℕ} {qs : List ℕ} (h : allInRange lo hi qs = true) :
    ∀ q ∈ qs, lo < q ∧ q < hi := by
  induction qs with
  | nil => intro q hq; simp at hq
  | cons a as ih =>
    unfold allInRange at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact ih h.2 q hq

lemma checkCompOutside_sound {allowed : List ℕ} :
    ∀ steps start, checkCompOutside allowed steps start = true →
      ∀ x, start ≤ x → x < start + steps → x.Prime → x ∈ allowed := by
  intro steps
  induction steps with
  | zero => intro start _ x h1 h2 _; omega
  | succ steps ih =>
    intro start hcheck x h1 h2 hxp
    unfold checkCompOutside at hcheck
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq] at hcheck
    by_cases hmem : memNat start allowed = true
    · simp only [hmem, ↓reduceIte] at hcheck
      by_cases hxeq : x = start
      · subst hxeq; exact memNat_iff.mp hmem
      · exact ih (start + 1) hcheck x (by omega) (by omega) hxp
    · simp only [hmem] at hcheck
      by_cases hcomp : isComposite start = true
      · simp only [hcomp] at hcheck
        by_cases hxeq : x = start
        · subst hxeq; exact absurd hxp (not_prime_of_isComposite hcomp)
        · exact ih (start + 1) hcheck x (by omega) (by omega) hxp
      · simp [hcomp] at hcheck

lemma sigmaModList_sound {N x : ℕ} {es : List Entry}
    (hv : ValidEntries N es) (hfix : allFixed es = true) :
    prodSigma N (es.map Entry.p).toFinset % x = sigmaModList x es := by
  induction es with
  | nil => simp [prodSigma, sigmaModList, nat_mod_eq]
  | cons a as ih =>
    unfold allFixed at hfix
    simp only [Bool.and_eq_true] at hfix
    have hnodup := List.nodup_cons.mp hv.1
    have ha := hv.2 a (List.mem_cons_self ..)
    have has : ValidEntries N as := ⟨hnodup.2, fun y hy => hv.2 y (List.mem_cons_of_mem _ hy)⟩
    have ha_not_mem : a.p ∉ (as.map Entry.p).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hset : ((a :: as).map Entry.p).toFinset = insert a.p (as.map Entry.p).toFinset := by
      simp [List.toFinset_cons]
    have hS_eq : prodSigma N ((a :: as).map Entry.p).toFinset =
        sigma (a.p ^ (N.factorization a.p)) * prodSigma N (as.map Entry.p).toFinset := by
      rw [hset, prodSigma, Finset.prod_insert ha_not_mem]; rfl
    rw [hS_eq, Nat.mul_mod, ih has hfix.2, ha.2.2 hfix.1,
      ← sigmaPP_eq_sigma (Nat.prime_of_mem_primeFactors ha.1)]
    rfl

lemma nat_euler_head_tail_bound (S : Finset ℕ) (qs : List ℕ) (T : ℕ)
    (hT : 2 ≤ T)
    (hS2 : ∀ p ∈ S, 2 ≤ p)
    (h_head : ∀ p ∈ S, p < T → p ∈ qs)
    (hqs : ∀ q ∈ qs, 2 ≤ q ∧ q < T)
    (hcard : S.card ≤ qs.length) :
    (∏ p ∈ S, p) * prodPredList qs ≤ (∏ p ∈ S, (p - 1)) * prodList qs := by
  have h_pos_pred : ∀ n : ℕ, 2 ≤ n → (0 : ℚ) < (n : ℚ) - 1 := by
    intro n hn
    have h2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    linarith
  have h_ratio_ge : ∀ q : ℕ, 2 ≤ q → q < T →
      ((T : ℚ) / ((T : ℚ) - 1)) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
    intro q hq2 hqT
    have hq_pos := h_pos_pred q hq2
    have hT_pos := h_pos_pred T hT
    rw [div_le_div_iff₀ hT_pos hq_pos]
    have : (q : ℚ) ≤ (T : ℚ) := by exact_mod_cast (le_of_lt hqT)
    nlinarith
  have h_ratio_le : ∀ p : ℕ, T ≤ p →
      (p : ℚ) / ((p : ℚ) - 1) ≤ (T : ℚ) / ((T : ℚ) - 1) := by
    intro p hpT
    have hp_pos := h_pos_pred p (le_trans hT hpT)
    have hT_pos := h_pos_pred T hT
    rw [div_le_div_iff₀ hp_pos hT_pos]
    have : (T : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpT
    nlinarith
  have h_list_split : ∀ (l : List ℕ) (H : Finset ℕ),
      (∀ q ∈ l, 2 ≤ q ∧ q < T) → (∀ p ∈ H, p ∈ l) →
      (∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) * ((T : ℚ) / ((T : ℚ) - 1)) ^ (l.length - H.card) ≤
        (prodList l : ℚ) / (prodPredList l : ℚ) := by
    intro l
    induction l with
    | nil =>
      intro H _ hsub
      have hH : H = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; exact absurd (hsub p hp) (by simp)
      subst hH
      simp [prodList, prodPredList]
    | cons a as ih =>
      intro H hl hsub
      have ha := hl a (List.mem_cons_self ..)
      have has : ∀ q ∈ as, 2 ≤ q ∧ q < T := fun q hq => hl q (List.mem_cons_of_mem _ hq)
      have h_pl_pos : (0 : ℚ) < (prodPredList as : ℚ) := by
        exact_mod_cast prodPredList_pos (fun q hq => (has q hq).1)
      have h_cons_eq : (prodList (a :: as) : ℚ) / (prodPredList (a :: as) : ℚ) =
          ((a : ℚ) / ((a : ℚ) - 1)) * ((prodList as : ℚ) / (prodPredList as : ℚ)) := by
        have h_sub : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        change (((a * prodList as : ℕ) : ℚ) / (((a - 1) * prodPredList as : ℕ) : ℚ)) = _
        push_cast
        rw [h_sub]
        field_simp [ne_of_gt h_pl_pos, ne_of_gt (h_pos_pred a ha.1)]
      rw [h_cons_eq]
      by_cases haH : a ∈ H
      · have hsub' : ∀ p ∈ H.erase a, p ∈ as := by
          intro p hp
          have hne := (Finset.mem_erase.mp hp).1
          have hmem := hsub p (Finset.mem_erase.mp hp).2
          rcases List.mem_cons.mp hmem with rfl | h'
          · exact absurd rfl hne
          · exact h'
        have h_ih := ih (H.erase a) has hsub'
        have hcard_eq : (a :: as).length - H.card = as.length - (H.erase a).card := by
          have hc := Finset.card_erase_of_mem haH
          have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨a, haH⟩
          simp [hc]; omega
        rw [hcard_eq]
        have hprod_eq : ∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((a : ℚ) / ((a : ℚ) - 1)) * ∏ p ∈ H.erase a, ((p : ℚ) / ((p : ℚ) - 1)) :=
          (Finset.mul_prod_erase H _ haH).symm
        rw [hprod_eq, mul_assoc]
        apply mul_le_mul_of_nonneg_left h_ih
        exact div_nonneg (Nat.cast_nonneg a) (le_of_lt (h_pos_pred a ha.1))
      · have hsub' : ∀ p ∈ H, p ∈ as := by
          intro p hp
          rcases List.mem_cons.mp (hsub p hp) with rfl | h'
          · exact absurd hp haH
          · exact h'
        have h_ih := ih H has hsub'
        by_cases hle : H.card ≤ as.length
        · have hcard_eq : (a :: as).length - H.card = (as.length - H.card) + 1 := by
            simp; omega
          rw [hcard_eq, pow_succ]
          have hT_nn : (0 : ℚ) ≤ (T : ℚ) / ((T : ℚ) - 1) :=
            div_nonneg (Nat.cast_nonneg T) (le_of_lt (h_pos_pred T hT))
          have hH_nn : (0 : ℚ) ≤ ∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1)) := by
            apply Finset.prod_nonneg
            intro p hp
            have hp2 := (has p (hsub' p hp)).1
            exact div_nonneg (Nat.cast_nonneg p) (le_of_lt (h_pos_pred p hp2))
          calc (∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) *
                (((T : ℚ) / ((T : ℚ) - 1)) ^ (as.length - H.card) * ((T : ℚ) / ((T : ℚ) - 1)))
              = ((T : ℚ) / ((T : ℚ) - 1)) *
                ((∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) * ((T : ℚ) / ((T : ℚ) - 1)) ^ (as.length - H.card)) := by ring
            _ ≤ ((a : ℚ) / ((a : ℚ) - 1)) * ((prodList as : ℚ) / (prodPredList as : ℚ)) :=
                mul_le_mul (h_ratio_ge a ha.1 ha.2) h_ih
                  (mul_nonneg hH_nn (pow_nonneg hT_nn _))
                  (div_nonneg (Nat.cast_nonneg a) (le_of_lt (h_pos_pred a ha.1)))
        · have hcard_eq : (a :: as).length - H.card = 0 := by simp; omega
          have hcard_eq2 : as.length - H.card = 0 := by omega
          rw [hcard_eq]
          rw [hcard_eq2] at h_ih
          have h1_le : (1 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
            rw [le_div_iff₀ (h_pos_pred a ha.1)]; linarith
          have h_ih' : 0 ≤ (prodList as : ℚ) / (prodPredList as : ℚ) :=
            div_nonneg (Nat.cast_nonneg _) (le_of_lt h_pl_pos)
          calc (∏ p ∈ H, ((p : ℚ) / ((p : ℚ) - 1))) * ((T : ℚ) / ((T : ℚ) - 1)) ^ 0
              ≤ (prodList as : ℚ) / (prodPredList as : ℚ) := h_ih
            _ = 1 * ((prodList as : ℚ) / (prodPredList as : ℚ)) := (one_mul _).symm
            _ ≤ ((a : ℚ) / ((a : ℚ) - 1)) * ((prodList as : ℚ) / (prodPredList as : ℚ)) :=
                mul_le_mul_of_nonneg_right h1_le h_ih'
  set head := S.filter (· < T)
  set tail := S.filter (fun p => ¬ p < T)
  have h_ht : head.card + tail.card = S.card :=
    Finset.card_filter_add_card_filter_not (· < T)
  have h_tail_le : tail.card ≤ qs.length - head.card := by omega
  have h_head_sub : ∀ p ∈ head, p ∈ qs := fun p hp =>
    h_head p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
  have hT_ge1 : (1 : ℚ) ≤ (T : ℚ) / ((T : ℚ) - 1) := by
    rw [le_div_iff₀ (h_pos_pred T hT)]; linarith
  have h_tail_bound : ∏ p ∈ tail, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((T : ℚ) / ((T : ℚ) - 1)) ^ tail.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp
      exact div_nonneg (Nat.cast_nonneg p) (le_of_lt (h_pos_pred p (hS2 p (Finset.mem_filter.mp hp).1)))
    · intro p hp
      have hnot := (Finset.mem_filter.mp hp).2
      exact h_ratio_le p (by omega)
  have h_tail_pow : ((T : ℚ) / ((T : ℚ) - 1)) ^ tail.card ≤
      ((T : ℚ) / ((T : ℚ) - 1)) ^ (qs.length - head.card) :=
    pow_le_pow_right₀ hT_ge1 h_tail_le
  have h_head_nn : (0 : ℚ) ≤ ∏ p ∈ head, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    exact div_nonneg (Nat.cast_nonneg p) (le_of_lt (h_pos_pred p (hS2 p (Finset.mem_filter.mp hp).1)))
  have h_q_bound : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      (prodList qs : ℚ) / (prodPredList qs : ℚ) := by
    calc ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))
        = (∏ p ∈ head, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ tail, ((p : ℚ) / ((p : ℚ) - 1))) :=
          (Finset.prod_filter_mul_prod_filter_not S (· < T) _).symm
      _ ≤ (∏ p ∈ head, ((p : ℚ) / ((p : ℚ) - 1))) * ((T : ℚ) / ((T : ℚ) - 1)) ^ (qs.length - head.card) :=
          mul_le_mul_of_nonneg_left (le_trans h_tail_bound h_tail_pow) h_head_nn
      _ ≤ (prodList qs : ℚ) / (prodPredList qs : ℚ) := h_list_split qs head hqs h_head_sub
  have hS_pred_pos : (0 : ℚ) < ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    have : 0 < ∏ p ∈ S, (p - 1) := Finset.prod_pos fun p hp => by have := hS2 p hp; omega
    exact_mod_cast this
  have hqs_pred_pos : (0 : ℚ) < (prodPredList qs : ℚ) := by
    exact_mod_cast prodPredList_pos (fun q hq => (hqs q hq).1)
  have hS_div_eq : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
      ((∏ p ∈ S, p : ℕ) : ℚ) / ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    have := hS2 p hp
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hS_div_eq, div_le_div_iff₀ hS_pred_pos hqs_pred_pos] at h_q_bound
  rw [mul_comm ((prodList qs : ℚ))] at h_q_bound
  exact_mod_cast h_q_bound

lemma nat_tail_bound_le2 (S : Finset ℕ) (hi : ℕ) (hhi : 1 ≤ hi)
    (hcard : S.card ≤ 2) (hge : ∀ p ∈ S, hi + 1 ≤ p) :
    (∏ p ∈ S, p) * (hi * hi) ≤ (∏ p ∈ S, (p - 1)) * ((hi + 1) * (hi + 1)) := by
  have hS2 : ∀ p ∈ S, 2 ≤ p := fun p hp => by have := hge p hp; omega
  have h1 : ∀ p ∈ S, p * hi ≤ (p - 1) * (hi + 1) := by
    intro p hp
    have := hge p hp
    zify [show 1 ≤ p by omega]
    nlinarith
  have h_pos : ∀ p ∈ S, (0 : ℚ) < (p : ℚ) - 1 := by
    intro p hp; have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS2 p hp
    linarith
  have hhi_pos : (0 : ℚ) < (hi : ℚ) := by exact_mod_cast (show 0 < hi by omega)
  have h_each : ∀ p ∈ S, (p : ℚ) / ((p : ℚ) - 1) ≤ ((hi : ℚ) + 1) / (hi : ℚ) := by
    intro p hp
    rw [div_le_div_iff₀ (h_pos p hp) hhi_pos]
    have hp1 : 1 ≤ p := by have := hS2 p hp; omega
    have hq : ((p * hi : ℕ) : ℚ) ≤ (((p - 1) * (hi + 1) : ℕ) : ℚ) := by exact_mod_cast h1 p hp
    push_cast [Nat.cast_sub hp1] at hq
    linarith
  have h_prod : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (((hi : ℚ) + 1) / (hi : ℚ)) ^ S.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro p hp; exact div_nonneg (Nat.cast_nonneg p) (le_of_lt (h_pos p hp))
    · exact h_each
  have h_ge1 : (1 : ℚ) ≤ ((hi : ℚ) + 1) / (hi : ℚ) := by
    rw [le_div_iff₀ hhi_pos]; linarith
  have h_pow : (((hi : ℚ) + 1) / (hi : ℚ)) ^ S.card ≤ (((hi : ℚ) + 1) / (hi : ℚ)) ^ 2 :=
    pow_le_pow_right₀ h_ge1 hcard
  have h_comb := le_trans h_prod h_pow
  have hS_div : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
      ((∏ p ∈ S, p : ℕ) : ℚ) / ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    rw [Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]
    congr 1; apply Finset.prod_congr rfl; intro p hp
    have := hS2 p hp; rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hS_pred_pos : (0 : ℚ) < ((∏ p ∈ S, (p - 1) : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos (fun p hp => by have := hS2 p hp; omega)
  have h_rhs : (((hi : ℚ) + 1) / (hi : ℚ)) ^ 2 =
      ((((hi + 1) * (hi + 1) : ℕ) : ℚ)) / (((hi * hi : ℕ) : ℚ)) := by
    push_cast; field_simp [ne_of_gt hhi_pos]
  rw [hS_div, h_rhs, div_le_div_iff₀ hS_pred_pos
    (by exact_mod_cast Nat.mul_pos (show 0 < hi by omega) (show 0 < hi by omega))] at h_comb
  rw [mul_comm ((((hi + 1) * (hi + 1) : ℕ) : ℚ))] at h_comb
  exact_mod_cast h_comb

/-! ### Part 3: Wheel-Sweep and Multilinear-Lift Soundness -/

lemma quad_ratio_decreasing {x y : ℕ} (hxy : x ≤ y) :
    (y * y + y + 1) * (x * x) ≤ (x * x + x + 1) * (y * y) := by
  have h1 : x * x * y ≤ x * y * y := by
    have : x * y ≤ y * y := Nat.mul_le_mul_right y hxy
    calc x * x * y = x * (x * y) := by ring
      _ ≤ x * (y * y) := Nat.mul_le_mul_left x this
      _ = x * y * y := by ring
  have h2 : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
  linarith

lemma checkHiLoop_sound {N l5n l5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hpMin : pMin ≤ N)
    (hgt : ∀ q ∈ N.primeFactors \ T5, x < q) :
    ∀ steps hi,
      (∀ q ∈ N.primeFactors \ T5, q ≤ hi) →
      checkHiLoop l5n l5d pMin x hi steps = true →
      N.primeFactors \ T5 = ∅ := by
  intro steps
  induction steps with
  | zero => intro hi _ h; simp [checkHiLoop] at h
  | succ steps ih =>
    intro hi hle hcheck
    unfold checkHiLoop at hcheck
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq, nat_sub_eq, nat_mul_eq] at hcheck
    by_cases hhi_le : hi ≤ x
    · ext q
      simp only [Finset.notMem_empty, iff_false]
      intro hq
      have := hgt q hq
      have := hle q hq
      omega
    · have hble : Nat.ble hi x = false := by
        rw [Bool.eq_false_iff]; simp [Nat.ble_eq]; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hcheck
      by_cases hab : isAbundantNat (l5n * (hi * hi + hi + 1)) (l5d * (hi * hi)) pMin = true
      · by_contra hne
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        obtain ⟨hgt_ab, hgap_ab⟩ := isAbundantNat_sound hab
        have hq_mem : q ∈ N.primeFactors := (Finset.mem_sdiff.mp hq).1
        have hq_not : q ∉ T5 := (Finset.mem_sdiff.mp hq).2
        have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
        have hq_ge2 := qpn_factorization_ge_two h_qpn hq_mem
        have hT6_sub : insert q T5 ⊆ N.primeFactors :=
          Finset.insert_subset_iff.mpr ⟨hq_mem, hT5⟩
        have hP6 : prodPow N (insert q T5) = q ^ (N.factorization q) * prodPow N T5 := by
          rw [prodPow, Finset.prod_insert hq_not]; rfl
        have hS6 : prodSigma N (insert q T5) =
            sigma (q ^ (N.factorization q)) * prodSigma N T5 := by
          rw [prodSigma, Finset.prod_insert hq_not]; rfl
        have hquad : (hi * hi + hi + 1) * (q * q) ≤ (q * q + q + 1) * (hi * hi) :=
          quad_ratio_decreasing (hle q hq)
        have hmono : (q * q + q + 1) * q ^ (N.factorization q) ≤
            (q * q) * sigma (q ^ (N.factorization q)) := by
          have := sigma_pp_mono hq_prime hq_ge2
          rw [sigma_pp_eq_two hq_prime, sq] at this
          exact this
        have hstep : (hi * hi + hi + 1) * q ^ (N.factorization q) ≤
            (hi * hi) * sigma (q ^ (N.factorization q)) := by
          have hqsq_pos : 0 < q * q := Nat.mul_pos hq_prime.pos hq_prime.pos
          have h1 : (hi * hi + hi + 1) * q ^ (N.factorization q) * (q * q) ≤
              (hi * hi) * sigma (q ^ (N.factorization q)) * (q * q) := by
            calc (hi * hi + hi + 1) * q ^ (N.factorization q) * (q * q)
                = ((hi * hi + hi + 1) * (q * q)) * q ^ (N.factorization q) := by ring
              _ ≤ ((q * q + q + 1) * (hi * hi)) * q ^ (N.factorization q) :=
                  Nat.mul_le_mul_right _ hquad
              _ = (hi * hi) * ((q * q + q + 1) * q ^ (N.factorization q)) := by ring
              _ ≤ (hi * hi) * ((q * q) * sigma (q ^ (N.factorization q))) :=
                  Nat.mul_le_mul_left _ hmono
              _ = (hi * hi) * sigma (q ^ (N.factorization q)) * (q * q) := by ring
          exact Nat.le_of_mul_le_mul_right h1 hqsq_pos
        have hlo6 : (l5n * (hi * hi + hi + 1)) * prodPow N (insert q T5) ≤
            (l5d * (hi * hi)) * prodSigma N (insert q T5) := by
          rw [hP6, hS6]
          calc l5n * (hi * hi + hi + 1) * (q ^ (N.factorization q) * prodPow N T5)
              = ((hi * hi + hi + 1) * q ^ (N.factorization q)) * (l5n * prodPow N T5) := by ring
            _ ≤ ((hi * hi) * sigma (q ^ (N.factorization q))) * (l5d * prodSigma N T5) :=
                Nat.mul_le_mul hstep hlo5
            _ = l5d * (hi * hi) * (sigma (q ^ (N.factorization q)) * prodSigma N T5) := by ring
        exact qpn_abundant_contra h_qpn hT6_sub hlo6 hpMin hgt_ab hgap_ab
      · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hcheck
        by_cases hsc : isSmallComp hi = true
        · simp only [hsc, ↓reduceIte] at hcheck
          have hnotp := not_prime_of_isSmallComp hsc
          have hle' : ∀ q ∈ N.primeFactors \ T5, q ≤ hi - 1 := by
            intro q hq
            have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hq).1
            have hqle := hle q hq
            have hqne : q ≠ hi := fun heq => hnotp (heq ▸ hqp)
            omega
          exact ih (hi - 1) hle' hcheck
        · simp [hsc] at hcheck

lemma checkRangeLU_sound {N l5n l5d u5n u5d pMin x : ℕ} {T5 : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hT5 : T5 ⊆ N.primeFactors)
    (hlo5 : l5n * prodPow N T5 ≤ l5d * prodSigma N T5)
    (hhi5 : prodSigma N T5 * u5d ≤ prodPow N T5 * u5n)
    (hu5d_pos : 0 < u5d) (hpMin : pMin ≤ N)
    (hcard : (N.primeFactors \ T5).card ≤ 1)
    (hgt : ∀ q ∈ N.primeFactors \ T5, x < q)
    (hcheck : checkRangeLU l5n l5d u5n u5d pMin x = true) :
    False := by
  unfold checkRangeLU at hcheck
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_sub_eq, nat_mul_eq, nat_div_eq] at hcheck
  by_cases hab : isAbundantNat l5n l5d pMin = true
  · obtain ⟨h1, h2⟩ := isAbundantNat_sound hab
    exact qpn_abundant_contra h_qpn hT5 hlo5 hpMin h1 h2
  · simp only [hab, Bool.false_eq_true, ↓reduceIte] at hcheck
    by_cases hle : 2 * u5d ≤ u5n
    · have hble : Nat.ble (2 * u5d) u5n = true := Nat.ble_eq.mpr hle
      simp [hble] at hcheck
    · have hble : Nat.ble (2 * u5d) u5n = false := by
        rw [Bool.eq_false_iff]; simp [Nat.ble_eq]; omega
      simp only [hble, Bool.false_eq_true, ↓reduceIte] at hcheck
      set hi := (2 * u5d - 1) / (2 * u5d - u5n)
      have hle_hi : ∀ q ∈ N.primeFactors \ T5, q ≤ hi := by
        intro q hq
        by_contra hgt_hi
        have hq_mem : q ∈ N.primeFactors := (Finset.mem_sdiff.mp hq).1
        have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
        have hdiff : N.primeFactors \ T5 = {q} := by
          have hc1 : (N.primeFactors \ T5).card = 1 := by
            have := Finset.card_pos.mpr ⟨q, hq⟩; omega
          obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc1
          rw [hr] at hq ⊢
          have : q = r := Finset.mem_singleton.mp hq
          subst this; rfl
        have htail : prodSigma N (N.primeFactors \ T5) * (q - 1) ≤
            prodPow N (N.primeFactors \ T5) * q := by
          rw [hdiff, prodSigma, prodPow, Finset.prod_singleton, Finset.prod_singleton]
          exact le_of_lt (sigma_pp_lt_euler hq_prime)
        have hq_ge : hi + 1 ≤ q := by omega
        have hd_pos : 0 < 2 * u5d - u5n := by omega
        have hdiv : 2 * u5d ≤ (hi + 1) * (2 * u5d - u5n) := by
          have h1 : (2 * u5d - u5n) * hi + (2 * u5d - 1) % (2 * u5d - u5n) = 2 * u5d - 1 :=
            Nat.div_add_mod (2 * u5d - 1) (2 * u5d - u5n)
          have h2 := Nat.mod_lt (2 * u5d - 1) hd_pos
          have h3 : (hi + 1) * (2 * u5d - u5n) = (2 * u5d - u5n) * hi + (2 * u5d - u5n) := by ring
          omega
        have hmul : 2 * u5d ≤ q * (2 * u5d - u5n) :=
          le_trans hdiv (Nat.mul_le_mul_right _ hq_ge)
        have hbound : u5n * q ≤ 2 * u5d * (q - 1) := by
          have hq1 : 1 ≤ q := by have := hq_prime.two_le; omega
          zify [hq1, show u5n ≤ 2 * u5d by omega] at hmul ⊢
          nlinarith
        exact qpn_deficient_contra h_qpn hT5 hu5d_pos hhi5
          (by have := hq_prime.two_le; omega) htail hbound
      have hemp := checkHiLoop_sound h_qpn hT5 hlo5 hpMin hgt 12 hi hle_hi hcheck
      have htail : prodSigma N (N.primeFactors \ T5) * 1 ≤
          prodPow N (N.primeFactors \ T5) * 1 := by
        rw [hemp]; simp [prodSigma, prodPow]
      exact qpn_deficient_contra h_qpn hT5 hu5d_pos hhi5 Nat.one_pos htail (by omega)

lemma checkWheelBlock_sound {checkPoint : Nat → Bool} {p base : ℕ}
    (hp_prime : p.Prime) (hp_ge7 : 7 ≤ p)
    (hbase_mod : base % 30 = 0) (hbase_le : base ≤ p) (hp_lt : p < base + 30)
    (hcheck : checkWheelBlock checkPoint base = true) :
    checkPoint p = true := by
  unfold checkWheelBlock at hcheck
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq] at hcheck
  have hm2 : p % 2 ≠ 0 := by
    intro h0; rcases hp_prime.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hm3 : p % 3 ≠ 0 := by
    intro h0; rcases hp_prime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hm5 : p % 5 ≠ 0 := by
    intro h0; rcases hp_prime.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h' | h' <;> omega
  have hr_eq : p = base + (p - base) := by omega
  have hr_lt : p - base < 30 := by omega
  have hr2 : (p - base) % 2 ≠ 0 := by omega
  have hr3 : (p - base) % 3 ≠ 0 := by omega
  have hr5 : (p - base) % 5 ≠ 0 := by omega
  have hcases : p = base + 1 ∨ p = base + 7 ∨ p = base + 11 ∨ p = base + 13 ∨
      p = base + 17 ∨ p = base + 19 ∨ p = base + 23 ∨ p = base + 29 := by
    have hr_lt' : p - base < 30 := hr_lt
    interval_cases h : p - base <;> omega
  have ite_and : ∀ {b c : Bool}, (if b = true then c else false) = true → b = true ∧ c = true := by
    intro b c h; cases b <;> simp at h ⊢; exact h
  obtain ⟨h1, hcheck⟩ := ite_and hcheck
  obtain ⟨h2, hcheck⟩ := ite_and hcheck
  obtain ⟨h3', hcheck⟩ := ite_and hcheck
  obtain ⟨h4, hcheck⟩ := ite_and hcheck
  obtain ⟨h5, hcheck⟩ := ite_and hcheck
  obtain ⟨h6, hcheck⟩ := ite_and hcheck
  obtain ⟨h7, h8⟩ := ite_and hcheck
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3'
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

lemma sweepWheel_sound {checkPoint : Nat → Bool} {p hi : ℕ}
    (hp_prime : p.Prime) (hp_ge7 : 7 ≤ p) (hp_le_hi : p ≤ hi) :
    ∀ d base,
      sweepWheel checkPoint hi d base = true →
      base % 30 = 0 → base ≤ p → p < base + 30 * Nat.shiftLeft 1 d →
      checkPoint p = true := by
  intro d
  induction d with
  | zero =>
    intro base hcheck hbase_mod hbase_le hp_lt_end
    have hshift : Nat.shiftLeft 1 0 = 1 := rfl
    rw [hshift] at hp_lt_end
    unfold sweepWheel at hcheck
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at hcheck
    have hblt : Nat.blt hi base = false := by
      rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
    simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hcheck
    exact checkWheelBlock_sound hp_prime hp_ge7 hbase_mod hbase_le (by omega) hcheck
  | succ d ih =>
    intro base hcheck hbase_mod hbase_le hp_lt_end
    unfold sweepWheel at hcheck
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq, nat_mul_eq] at hcheck
    have hblt : Nat.blt hi base = false := by
      rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
    simp only [hblt, Bool.false_eq_true, ↓reduceIte] at hcheck
    cases h1 : sweepWheel checkPoint hi d base with
    | false => rw [h1] at hcheck; simp at hcheck
    | true =>
      rw [h1] at hcheck
      simp only [↓reduceIte] at hcheck
      have hshift_eq : Nat.shiftLeft 1 (d + 1) = Nat.shiftLeft 1 d + Nat.shiftLeft 1 d := by
        have h1' : Nat.shiftLeft 1 (d + 1) = 1 * 2 ^ (d + 1) := Nat.shiftLeft_eq 1 (d + 1)
        have h2' : Nat.shiftLeft 1 d = 1 * 2 ^ d := Nat.shiftLeft_eq 1 d
        rw [h1', h2']; ring
      have hmid_mod : (base + 30 * Nat.shiftLeft 1 d) % 30 = 0 := by omega
      by_cases hlt_mid : p < base + 30 * Nat.shiftLeft 1 d
      · exact ih base h1 hbase_mod hbase_le hlt_mid
      · exact ih (base + 30 * Nat.shiftLeft 1 d) hcheck hmid_mod (by omega)
          (by rw [hshift_eq] at hp_lt_end; omega)

lemma applyMultilinearLifts_valid {W : Type} {N : ℕ}
    {checkRange : List Entry → Nat → List (Nat × W) → Nat → Nat → Bool}
    (h_qpn : IsQuasiperfect N)
    (hRange : ∀ es p wits steps start,
      ValidEntries N es → p ∈ N.primeFactors → 2 ∣ start →
      checkRange es p wits steps start = true →
      ∀ k, start ≤ k → k < start + 2 * steps → 2 ∣ k → N.factorization p ≠ k)
    (lifts : List (Nat × Nat × List (Nat × W))) :
    ∀ {es es' : List Entry},
      applyMultilinearLifts checkRange lifts es = some es' →
      ValidEntries N es →
      ValidEntries N es' ∧
      (es'.map Entry.p = es.map Entry.p) ∧
      (∀ y ∈ es', ∃ z ∈ es, y.p = z.p) := by
  induction lifts with
  | nil =>
    intro es es' h hv
    simp only [applyMultilinearLifts, Option.some.injEq] at h
    subst h
    exact ⟨hv, rfl, fun y hy => ⟨y, hy, rfl⟩⟩
  | cons hd tl ih =>
    intro es es' h hv
    rcases hd with ⟨idx, eNext, wits⟩
    unfold applyMultilinearLifts at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_sub_eq, nat_div_eq, nat_mod_eq] at h
    cases hget : es[idx]? with
    | none => rw [hget] at h; cases h
    | some x =>
      rw [hget] at h
      simp only at h
      split_ifs at h with hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq] at hcond
      obtain ⟨⟨⟨⟨_, he2⟩, hen2⟩, hlt⟩, hrange⟩ := hcond
      have hx_mem : x ∈ es := List.mem_of_getElem? hget
      have hx_v := hv.2 x hx_mem
      have hv_even := qpn_factorization_even h_qpn x.p
      have hge_next : eNext ≤ N.factorization x.p := by
        by_contra hlt_e
        have hlo_e : x.e ≤ N.factorization x.p := hx_v.2.1
        have hhi_e : N.factorization x.p < x.e + 2 * ((eNext - x.e) / 2) := by omega
        exact hRange es x.p wits ((eNext - x.e) / 2) x.e hv hx_v.1
          (Nat.dvd_of_mod_eq_zero he2) hrange (N.factorization x.p) hlo_e hhi_e hv_even rfl
      obtain ⟨hv1, hmap1, hmem1⟩ := @updateEntry_valid N idx eNext false es x
        hv hget hge_next (fun h' => by cases h')
      obtain ⟨hv', hmap', hmem'⟩ := ih h hv1
      refine ⟨hv', hmap'.trans hmap1, fun y hy => ?_⟩
      obtain ⟨w, hw, hyw⟩ := hmem' y hy
      obtain ⟨z, hz, hwz⟩ := hmem1 w hw
      exact ⟨z, hz, hyw.trans hwz⟩

end UALBF.QPN.ReflectiveCertSoundness
