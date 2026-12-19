import Quasiperfect.Kernel.ReflectiveCertSoundness.Entries
/-!
# Shared Abundancy, Range, Modular, and Euler Tail Soundness (`ReflectiveCertSoundness.Bounds`)

Proves soundness of `isAbundantNat`, `allInRange`, `checkCompOutside`, `sigmaModList`,
`nat_euler_head_tail_bound`, and `nat_tail_bound_le2`.
-/

namespace UALBF.QPN.ReflectiveCertSoundness

open UALBF
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.ReflectiveCertCore
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen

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

end UALBF.QPN.ReflectiveCertSoundness
