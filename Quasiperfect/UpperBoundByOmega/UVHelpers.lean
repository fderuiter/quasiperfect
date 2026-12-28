import Quasiperfect.UpperBoundByOmega.Defs

/-!
# Euler-Product and Sylvester Step Helpers for `(U, V, W)` Induction

Helper lemmas for the gap-preserving `(U, V, W)` Nielsen–Sylvester induction:
exact Euler-product decomposition, tail minimum prime bound, weighted cofactor
extraction, and the four arithmetic step inequalities.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

lemma finset_abundancy_euler_eq {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    (hdisj : Disjoint U V) :
    abundancy_index (∏ p ∈ U ∪ V, p ^ N.factorization p) =
      (((sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ) /
        (((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1) : ℕ) : ℚ)) *
        ∏ p ∈ V, (1 - 1 / ((p : ℚ) ^ (N.factorization p + 1))) := by
  set A := ∏ p ∈ U, p ^ N.factorization p
  obtain ⟨_, _, _, _, _, habU, _⟩ := unitary_split_props h_qpn hU
  obtain ⟨_, _, _, _, _, habUV, _⟩ := unitary_split_props h_qpn (Finset.union_subset hU hV)
  have hden_eq :
      (((sigma A * ∏ p ∈ V, p : ℕ) : ℚ) / ((A * ∏ p ∈ V, (p - 1) : ℕ) : ℚ)) =
        abundancy_index A * ∏ p ∈ V, ((p : ℚ) / ((p : ℚ) - 1)) := by
    unfold abundancy_index
    rw [Finset.prod_div_distrib, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_prod (f := fun p => p), Nat.cast_prod (f := fun p => p - 1)]
    have hpred : ∏ p ∈ V, ((p : ℚ) - 1) = ∏ p ∈ V, ((p - 1 : ℕ) : ℚ) :=
      Finset.prod_congr rfl fun p hp => by
        have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors (hV hp)).one_le
        rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hpred]
    ring
  rw [habUV, Finset.prod_union hdisj, ← habU, hden_eq, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p hp => ?_
  exact abundancy_prime_pow_eq (Nat.prime_of_mem_primeFactors (hV hp)) _

lemma odd_prod_of_mem {N : ℕ} (h_qpn : IsQuasiperfect N)
    {V : Finset ℕ} (hV : V ⊆ N.primeFactors) :
    Odd (∏ p ∈ V, p) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Odd.mul (qpn_prime_odd_ge3 h_qpn (hV (Finset.mem_insert_self a s))).1
      (ih (Finset.Subset.trans (Finset.subset_insert a s) hV))

lemma self_le_sigma {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
  unfold sigma
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n hn.ne')

lemma prod_one_sub_inv_le_one {N : ℕ} (h_qpn : IsQuasiperfect N)
    {V : Finset ℕ} (hV : V ⊆ N.primeFactors) :
    ∏ p ∈ V, (1 - 1 / ((p : ℚ) ^ (N.factorization p + 1))) ≤ 1 := by
  refine Finset.prod_le_one (fun p hp => ?_) (fun p hp => ?_)
  · have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (qpn_prime_odd_ge3 h_qpn (hV hp)).2
    have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (N.factorization p + 1) := one_le_pow₀ (by linarith)
    have : 1 / ((p : ℚ) ^ (N.factorization p + 1)) ≤ 1 := div_le_one_of_le₀ h1 (by linarith)
    linarith
  · have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (qpn_prime_odd_ge3 h_qpn (hV hp)).2
    have : (0 : ℚ) < 1 / ((p : ℚ) ^ (N.factorization p + 1)) := by positivity
    linarith

/-- Helper: if `W = ∅`, then `2 * den < num`. -/
lemma two_den_lt_num_of_W_empty {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    (hdisj : Disjoint U V) (hw0 : (N.primeFactors \ (U ∪ V)).card = 0) :
    2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) <
      sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p := by
  set A := ∏ p ∈ U, p ^ N.factorization p
  set num := sigma A * ∏ p ∈ V, p
  set den := A * ∏ p ∈ V, (p - 1)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hQ_pos : 0 < ∏ p ∈ V, p :=
    Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega
  have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) hQ_pos
  have hden_pos : 0 < den :=
    Nat.mul_pos hA_pos (Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega)
  have hUV_eq : U ∪ V = N.primeFactors := by
    have hsub := Finset.union_subset hU hV
    exact Finset.eq_of_subset_of_card_le hsub (by
      have := Finset.card_sdiff_add_card_eq_card hsub; omega)
  have hD_eq : ∏ p ∈ U ∪ V, p ^ N.factorization p = N := by
    rw [hUV_eq]; exact Nat.prod_factorization_pow_eq_self h_qpn.1.ne'
  have hD_ab := finset_abundancy_euler_eq h_qpn hU hV hdisj
  rw [hD_eq] at hD_ab
  have h2_lt_N : (2 : ℚ) < abundancy_index N := by
    unfold abundancy_index; rw [h_qpn.2, lt_div_iff₀ (by exact_mod_cast h_qpn.1)]
    push_cast; linarith
  have hprod_le1 := prod_one_sub_inv_le_one h_qpn hV
  have hX_pos : (0 : ℚ) < (num : ℚ) / (den : ℚ) :=
    div_pos (by exact_mod_cast hnum_pos) (by exact_mod_cast hden_pos)
  have h2_lt_X : (2 : ℚ) < (num : ℚ) / (den : ℚ) := by
    have : abundancy_index N ≤ (num : ℚ) / (den : ℚ) := by rw [hD_ab]; nlinarith
    linarith
  rw [lt_div_iff₀ (by exact_mod_cast hden_pos)] at h2_lt_X
  exact_mod_cast h2_lt_X

/-- Helper: if `V = ∅` and `W ≠ ∅`, then `num < 2 * den`. -/
lemma num_lt_two_den_of_V_empty {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U : Finset ℕ} (hU : U ⊆ N.primeFactors) (hw_pos : 1 ≤ (N.primeFactors \ U).card) :
    sigma (∏ p ∈ U, p ^ N.factorization p) < 2 * (∏ p ∈ U, p ^ N.factorization p) := by
  obtain ⟨hmulU, hcopU, hA_pos, hB_pos, _, _, _⟩ := unitary_split_props h_qpn hU
  obtain ⟨q, hqU⟩ := Finset.card_pos.mp hw_pos
  have hq_mem := Finset.sdiff_subset hqU
  have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_v := qpn_factorization_ge_two h_qpn hq_mem
  have hB_gt1 : 1 < ∏ r ∈ N.primeFactors \ U, r ^ N.factorization r :=
    lt_of_lt_of_le (lt_of_lt_of_le hq_prime.one_lt
      (by simpa using Nat.pow_le_pow_right hq_prime.pos (by omega : 1 ≤ _)))
      (Nat.le_of_dvd hB_pos (Finset.dvd_prod_of_mem _ hqU))
  exact qpn_proper_unitary_sigma_lt_two_mul h_qpn hA_pos hB_gt1 hmulU hcopU

/-- Base case `w + v = 1` of the `(U, V, W)` induction. -/
lemma qpn_uv_base {N C : ℕ} (h_qpn : IsQuasiperfect N) (hC : 1 ≤ C)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    (hdisj : Disjoint U V) (hwv1 : (N.primeFactors \ (U ∪ V)).card + V.card = 1) :
    let W := N.primeFactors \ (U ∪ V)
    let A := ∏ p ∈ U, p ^ N.factorization p
    let num := sigma A * ∏ p ∈ V, p
    let den := A * ∏ p ∈ V, (p - 1)
    (num < 2 * den →
      (N : ℚ) < ((C : ℚ) * (((2 * den : ℕ) : ℚ) ^ 2 / ((2 * den - num : ℕ) : ℚ))) ^
        (2 ^ (2 * W.card + V.card - 1))) ∧
    (2 * den < num →
      (N : ℚ) < ((C : ℚ) * (num : ℚ)) ^ (2 ^ (2 * W.card + V.card))) := by
  intro W A num den
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hC_q : (1 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC
  have hcardU : (N.primeFactors \ U).card = 1 := by
    have hEq : N.primeFactors \ U = W ∪ V := by
      ext p; simp only [W, Finset.mem_sdiff, Finset.mem_union]
      constructor
      · intro ⟨hpN, hpU⟩
        by_cases hpV : p ∈ V
        · exact Or.inr hpV
        · exact Or.inl ⟨hpN, fun h => h.elim hpU hpV⟩
      · intro h
        rcases h with ⟨hpN, hpUV⟩ | hpV
        · exact ⟨hpN, fun hpU => hpUV (Or.inl hpU)⟩
        · exact ⟨hV hpV, fun hpU => (Finset.disjoint_left.mp hdisj) hpU hpV⟩
    have hWV_disj : Disjoint W V :=
      (Disjoint.mono_left Finset.subset_union_right disjoint_sdiff).symm
    rw [hEq, Finset.card_union_of_disjoint hWV_disj]
    exact hwv1
  have hbase_nat : N < 4 * A ^ 2 := by
    have h1 := qpn_prefix_base_case h_qpn hU hcardU
    change N < 2 * A ^ 2 + A * ((2 * A - 1) / (2 * A - sigma A)) at h1
    have hdiv : (2 * A - 1) / (2 * A - sigma A) ≤ 2 * A :=
      le_trans (Nat.div_le_self _ _) (by omega)
    have hmul : A * ((2 * A - 1) / (2 * A - sigma A)) ≤ A * (2 * A) :=
      Nat.mul_le_mul_left A hdiv
    nlinarith
  have hbase_q : (N : ℚ) < 4 * (A : ℚ) ^ 2 := by exact_mod_cast hbase_nat
  have hwv1' : W.card + V.card = 1 := hwv1
  constructor
  · intro hlt
    have hw1 : W.card = 1 ∧ V.card = 0 := by
      by_cases hv0 : V.card = 0
      · exact ⟨by omega, hv0⟩
      · exfalso
        have hcontra : 2 * den < num :=
          two_den_lt_num_of_W_empty h_qpn hU hV hdisj (by change W.card = 0; omega)
        omega
    have hV_emp : V = ∅ := Finset.card_eq_zero.mp hw1.2
    have hden_eq_A : den = A := by dsimp only [den]; rw [hV_emp, Finset.prod_empty, mul_one]
    have hnum_eq_sig : num = sigma A := by dsimp only [num]; rw [hV_emp, Finset.prod_empty, mul_one]
    have hg_le_A : 2 * den - num ≤ A := by have := self_le_sigma hA_pos; omega
    have hg_pos : (0 : ℚ) < ((2 * den - num : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < 2 * den - num)
    have hM_ge : 4 * (A : ℚ) ≤ ((2 * den : ℕ) : ℚ) ^ 2 / ((2 * den - num : ℕ) : ℚ) := by
      rw [le_div_iff₀ hg_pos]
      have h1 : ((2 * den - num : ℕ) : ℚ) ≤ (A : ℚ) := by exact_mod_cast hg_le_A
      have h2 : ((2 * den : ℕ) : ℚ) = 2 * (A : ℚ) := by rw [hden_eq_A]; push_cast; ring
      rw [h2]; nlinarith
    rw [hw1.1, hw1.2]; norm_num
    have hA_q : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA_pos
    have hCM_ge : 4 * (A : ℚ) ≤
        (C : ℚ) * (((2 * den : ℕ) : ℚ) ^ 2 / ((2 * den - num : ℕ) : ℚ)) := by nlinarith
    have hsq : (4 * (A : ℚ)) ^ 2 ≤
        ((C : ℚ) * (((2 * den : ℕ) : ℚ) ^ 2 / ((2 * den - num : ℕ) : ℚ))) ^ 2 := by nlinarith
    have h2den : ((2 * den : ℕ) : ℚ) = 2 * (den : ℚ) := by push_cast; ring
    rw [h2den] at hsq
    nlinarith
  · intro hgt
    have hv1 : W.card = 0 ∧ V.card = 1 := by
      by_cases hw0 : W.card = 0
      · exact ⟨hw0, by omega⟩
      · exfalso
        have hV_emp : V = ∅ := Finset.card_eq_zero.mp (by omega)
        have hden_eq_A : den = A := by dsimp only [den]; rw [hV_emp, Finset.prod_empty, mul_one]
        have hnum_eq_sig : num = sigma A := by dsimp only [num]; rw [hV_emp, Finset.prod_empty, mul_one]
        have hcontra : sigma A < 2 * A := num_lt_two_den_of_V_empty h_qpn hU (by omega)
        omega
    obtain ⟨p, hpV⟩ := Finset.card_eq_one.mp hv1.2
    have hp3 : 3 ≤ p := (qpn_prime_odd_ge3 h_qpn (hV (hpV ▸ Finset.mem_singleton_self p))).2
    have hnum_ge : 3 * A ≤ num := by
      dsimp only [num]; rw [hpV, Finset.prod_singleton, Nat.mul_comm 3 A]
      exact Nat.mul_le_mul (self_le_sigma hA_pos) hp3
    rw [hv1.1, hv1.2]; norm_num
    have hnum_q : 3 * (A : ℚ) ≤ (num : ℚ) := by exact_mod_cast hnum_ge
    have hA_q : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA_pos
    have hCnum_ge : 3 * (A : ℚ) ≤ (C : ℚ) * (num : ℚ) := by nlinarith
    nlinarith

/-- Helper: tail Euler-product bound `(2 * den - num) * (p - 1) < w * num` for `p = min(W)`. -/
lemma uv_tail_min_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    (hdisj : Disjoint U V)
    (hw_pos : 1 ≤ (N.primeFactors \ (U ∪ V)).card)
    (hlt : sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p <
      2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1))) :
    let W := N.primeFactors \ (U ∪ V)
    let L := W.sort (· ≤ ·)
    let p := L[0]'(by dsimp only [L, W]; rw [Finset.length_sort]; omega)
    (2 * ((∏ q ∈ U, q ^ N.factorization q) * ∏ q ∈ V, (q - 1)) -
      sigma (∏ q ∈ U, q ^ N.factorization q) * ∏ q ∈ V, q) * (p - 1) <
      W.card * (sigma (∏ q ∈ U, q ^ N.factorization q) * ∏ q ∈ V, q) := by
  intro W L p
  set A := ∏ q ∈ U, q ^ N.factorization q
  set num := sigma A * ∏ q ∈ V, q
  set den := A * ∏ q ∈ V, (q - 1)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hW_sub : W ⊆ N.primeFactors := Finset.sdiff_subset
  have hQ_pos : 0 < ∏ q ∈ V, q :=
    Finset.prod_pos fun q hq => by have := (qpn_prime_odd_ge3 h_qpn (hV hq)).2; omega
  have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) hQ_pos
  have hden_pos : 0 < den :=
    Nat.mul_pos hA_pos (Finset.prod_pos fun q hq => by have := (qpn_prime_odd_ge3 h_qpn (hV hq)).2; omega)
  have hL_len : L.length = W.card := Finset.length_sort (· ≤ ·)
  have hw_pos' : 1 ≤ W.card := hw_pos
  have hpW : p ∈ W := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by rw [hL_len]; omega))
  have hp3 : 3 ≤ p := (qpn_prime_odd_ge3 h_qpn (hW_sub hpW)).2
  have hW_prod_gt : (2 : ℚ) / ((num : ℚ) / (den : ℚ)) < ∏ q ∈ W, ((q : ℚ) / ((q : ℚ) - 1)) := by
    have hX_pos : (0 : ℚ) < (num : ℚ) / (den : ℚ) :=
      div_pos (by exact_mod_cast hnum_pos) (by exact_mod_cast hden_pos)
    rw [div_lt_iff₀ hX_pos]
    have h2_lt_N : (2 : ℚ) < abundancy_index N := by
      unfold abundancy_index; rw [h_qpn.2, lt_div_iff₀ (by exact_mod_cast h_qpn.1)]
      push_cast; linarith
    obtain ⟨_, _, _, _, _, habFull, _⟩ := unitary_split_props h_qpn (Finset.Subset.refl N.primeFactors)
    have hN_eq : N = ∏ q ∈ N.primeFactors, q ^ N.factorization q :=
      (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
    have hUV_sub : U ∪ V ⊆ N.primeFactors := Finset.union_subset hU hV
    have hsplit_ab :
        abundancy_index N =
          abundancy_index (∏ q ∈ U ∪ V, q ^ N.factorization q) *
            ∏ q ∈ W, abundancy_index (q ^ N.factorization q) := by
      obtain ⟨_, _, _, _, _, habUV, _⟩ := unitary_split_props h_qpn hUV_sub
      conv_lhs => rw [hN_eq]
      rw [habFull, ← Finset.union_sdiff_of_subset hUV_sub, Finset.prod_union disjoint_sdiff, ← habUV]
    have hN_ab_lt :
        abundancy_index N < ((num : ℚ) / (den : ℚ)) * ∏ q ∈ W, ((q : ℚ) / ((q : ℚ) - 1)) := by
      rw [hsplit_ab, finset_abundancy_euler_eq h_qpn hU hV hdisj, mul_assoc]
      have h1 := prod_one_sub_inv_le_one h_qpn hV
      have h2 : ∏ q ∈ W, abundancy_index (q ^ N.factorization q) <
          ∏ q ∈ W, ((q : ℚ) / ((q : ℚ) - 1)) :=
        Finset.prod_lt_prod_of_nonempty
          (fun q hq => abundancy_prime_pow_pos (Nat.prime_of_mem_primeFactors (hW_sub hq)) _)
          (fun q hq => abundancy_prime_pow_lt_euler (Nat.prime_of_mem_primeFactors (hW_sub hq)) _)
          ⟨p, hpW⟩
      have hW_ab_pos : (0 : ℚ) < ∏ q ∈ W, abundancy_index (q ^ N.factorization q) :=
        Finset.prod_pos fun q hq =>
          abundancy_prime_pow_pos (Nat.prime_of_mem_primeFactors (hW_sub hq)) _
      have hmul_lt :
          (∏ q ∈ V, (1 - 1 / ((q : ℚ) ^ (N.factorization q + 1)))) *
              (∏ q ∈ W, abundancy_index (q ^ N.factorization q)) <
            ∏ q ∈ W, ((q : ℚ) / ((q : ℚ) - 1)) := by nlinarith
      exact mul_lt_mul_of_pos_left hmul_lt hX_pos
    linarith
  have hW_prod_le : ∏ q ∈ W, ((q : ℚ) / ((q : ℚ) - 1)) ≤ 1 + (W.card : ℚ) / ((p : ℚ) - 1) := by
    rw [prod_finset_eq_prod_range_sort W]
    have hle :
        ∏ s ∈ Finset.range L.length, (((L.getD s 0 : ℕ) : ℚ) / (((L.getD s 0 : ℕ) : ℚ) - 1)) ≤
          ∏ s ∈ Finset.range L.length, (((p + s : ℕ) : ℚ) / (((p + s : ℕ) : ℚ) - 1)) := by
      refine Finset.prod_le_prod (fun s hs => ?_) (fun s hs => ?_)
      · have hs_lt := Finset.mem_range.mp hs
        have hget : L.getD s 0 = L[s]'hs_lt := by simp [List.getD, List.getElem?_eq_getElem hs_lt]
        rw [hget]
        have h3 : (3 : ℚ) ≤ (L[s] : ℚ) := by
          exact_mod_cast (qpn_prime_odd_ge3 h_qpn (hW_sub ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hs_lt)))).2
        exact le_of_lt (div_pos (by linarith) (by linarith))
      · have hs_lt := Finset.mem_range.mp hs
        have hget : L.getD s 0 = L[s]'hs_lt := by simp [List.getD, List.getElem?_eq_getElem hs_lt]
        rw [hget]
        have hstep := sorted_getElem_add_le (Finset.pairwise_sort W (· ≤ ·))
          (Finset.sort_nodup W (· ≤ ·)) (Nat.zero_le s) hs_lt
        simp only [Nat.sub_zero] at hstep
        exact euler_factor_le_of_le (by omega) hstep
    rw [telescoping_euler_prod p L.length (by omega)] at hle
    have hp_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
    have heq : (((p + L.length : ℕ) : ℚ) - 1) / ((p : ℚ) - 1) = 1 + (W.card : ℚ) / ((p : ℚ) - 1) := by
      rw [hL_len]; push_cast; field_simp [show (p : ℚ) - 1 ≠ 0 by linarith]; ring
    exact heq ▸ hle
  have hcmp : (2 : ℚ) / ((num : ℚ) / (den : ℚ)) < 1 + (W.card : ℚ) / ((p : ℚ) - 1) :=
    lt_of_lt_of_le hW_prod_gt hW_prod_le
  have hnum_q : (0 : ℚ) < (num : ℚ) := by exact_mod_cast hnum_pos
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos
  have hp_q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp3
  have hsub_q : (2 : ℚ) / ((num : ℚ) / (den : ℚ)) - 1 =
      ((2 * den - num : ℕ) : ℚ) / (num : ℚ) := by
    rw [Nat.cast_sub (le_of_lt hlt)]
    have h2den : ((2 * den : ℕ) : ℚ) = 2 * (den : ℚ) := by push_cast; ring
    rw [h2den]
    field_simp [ne_of_gt hnum_q, ne_of_gt hden_q]
  have hdiv_lt : ((2 * den - num : ℕ) : ℚ) / (num : ℚ) < (W.card : ℚ) / ((p : ℚ) - 1) := by
    linarith
  rw [div_lt_div_iff₀ hnum_q (by linarith)] at hdiv_lt
  have hq_nat : (((2 * den - num) * (p - 1) : ℕ) : ℚ) < ((W.card * num : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, Nat.cast_mul]
    exact hdiv_lt
  exact_mod_cast hq_nat

/-- Helper: when `2 * den < num`, extracts `p ∈ V` with `2 * p^(v_p) < num * (p - 1)`. -/
lemma uv_extract_gt {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    (hdisj : Disjoint U V) (hv_pos : 1 ≤ V.card)
    (hgt : 2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) <
      sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p) :
    ∃ p ∈ V, 2 * p ^ N.factorization p <
      (sigma (∏ q ∈ U, q ^ N.factorization q) * ∏ q ∈ V, q) * (p - 1) := by
  set W := N.primeFactors \ (U ∪ V)
  set A := ∏ q ∈ U, q ^ N.factorization q
  set num := sigma A * ∏ q ∈ V, q
  set den := A * ∏ q ∈ V, (q - 1)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hV_odd : ∀ p ∈ V, Odd p ∧ 3 ≤ p := fun p hp => qpn_prime_odd_ge3 h_qpn (hV hp)
  have hQ_pos : 0 < ∏ q ∈ V, q := Finset.prod_pos fun q hq => by have := (hV_odd q hq).2; omega
  have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) hQ_pos
  have hden_pos : 0 < den := Nat.mul_pos hA_pos (Finset.prod_pos fun q hq => by have := (hV_odd q hq).2; omega)
  have hD_ab := finset_abundancy_euler_eq h_qpn hU hV hdisj
  have hX_pos : (0 : ℚ) < (num : ℚ) / (den : ℚ) :=
    div_pos (by exact_mod_cast hnum_pos) (by exact_mod_cast hden_pos)
  have hnum_q : (0 : ℚ) < (num : ℚ) := by exact_mod_cast hnum_pos
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden_pos
  have hgap1 : (1 : ℚ) ≤ (num : ℚ) - 2 * (den : ℚ) := by
    have : ((2 * den + 1 : ℕ) : ℚ) ≤ (num : ℚ) := by exact_mod_cast (by omega : 2 * den + 1 ≤ num)
    push_cast at this; linarith
  have hprod_lt :
      ∏ q ∈ V, (1 - 1 / ((q : ℚ) ^ (N.factorization q + 1))) < 1 - (2 : ℚ) / (3 * (num : ℚ)) := by
    by_cases hw0 : W.card = 0
    · have hUV_eq : U ∪ V = N.primeFactors := by
        have hsub := Finset.union_subset hU hV
        have hw0' : (N.primeFactors \ (U ∪ V)).card = 0 := hw0
        exact Finset.eq_of_subset_of_card_le hsub (by
          have := Finset.card_sdiff_add_card_eq_card hsub; omega)
      have hD_eq : ∏ q ∈ U ∪ V, q ^ N.factorization q = N := by
        rw [hUV_eq]; exact Nat.prod_factorization_pow_eq_self h_qpn.1.ne'
      have hN_eq_UV : N = A * ∏ q ∈ V, q ^ N.factorization q := by
        conv_lhs => rw [← hD_eq]
        exact Finset.prod_union hdisj
      obtain ⟨q0, hq0V⟩ := Finset.card_pos.mp hv_pos
      have h3den_lt_N : 3 * den < N := by
        have hprod_ge : 3 * ∏ q ∈ V, (q - 1) < ∏ q ∈ V, q ^ N.factorization q := by
          have hq0_lt : 3 * (q0 - 1) < q0 ^ N.factorization q0 := by
            have hq0_3 := (hV_odd q0 hq0V).2
            have hq0_v := qpn_factorization_ge_two h_qpn (hV hq0V)
            have hsq : q0 ^ 2 ≤ q0 ^ N.factorization q0 := Nat.pow_le_pow_right (by omega) hq0_v
            have hsub : 3 * (q0 - 1) + 3 = 3 * q0 := by omega
            nlinarith
          have hrest_le : ∏ q ∈ V.erase q0, (q - 1) ≤ ∏ q ∈ V.erase q0, q ^ N.factorization q := by
            refine Finset.prod_le_prod' fun q hq => ?_
            have hq_mem := hV (Finset.mem_of_mem_erase hq)
            have hq3 := (hV_odd q (Finset.mem_of_mem_erase hq)).2
            have hqv := qpn_factorization_ge_two h_qpn hq_mem
            calc q - 1 ≤ q := Nat.sub_le q 1
              _ = q ^ 1 := (pow_one q).symm
              _ ≤ q ^ N.factorization q := Nat.pow_le_pow_right (by omega) (by omega)
          have hrest_pos : 0 < ∏ q ∈ V.erase q0, q ^ N.factorization q :=
            Finset.prod_pos fun q hq =>
              Nat.pow_pos (Nat.prime_of_mem_primeFactors (hV (Finset.mem_of_mem_erase hq))).pos
          rw [← Finset.mul_prod_erase V _ hq0V, ← Finset.mul_prod_erase V _ hq0V]
          calc 3 * ((q0 - 1) * ∏ q ∈ V.erase q0, (q - 1))
              = (3 * (q0 - 1)) * ∏ q ∈ V.erase q0, (q - 1) := by ring
            _ ≤ (3 * (q0 - 1)) * ∏ q ∈ V.erase q0, q ^ N.factorization q := Nat.mul_le_mul_left _ hrest_le
            _ < q0 ^ N.factorization q0 * ∏ q ∈ V.erase q0, q ^ N.factorization q :=
                Nat.mul_lt_mul_of_pos_right hq0_lt hrest_pos
        rw [hN_eq_UV]
        calc 3 * den = A * (3 * ∏ q ∈ V, (q - 1)) := by dsimp only [den]; ring
          _ < A * ∏ q ∈ V, q ^ N.factorization q := Nat.mul_lt_mul_of_pos_left hprod_ge hA_pos
      have hD_ab_eq : abundancy_index (∏ q ∈ U ∪ V, q ^ N.factorization q) = 2 + 1 / (N : ℚ) := by
        rw [hD_eq]; unfold abundancy_index; rw [h_qpn.2]
        have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h_qpn.1.ne'
        push_cast; field_simp [hN_ne]
      have hden_div_N : (den : ℚ) / (N : ℚ) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by exact_mod_cast h_qpn.1) (by norm_num)]
        have : ((3 * den : ℕ) : ℚ) < (N : ℚ) := by exact_mod_cast h3den_lt_N
        push_cast at this; linarith
      have hprod_eq :
          ∏ q ∈ V, (1 - 1 / ((q : ℚ) ^ (N.factorization q + 1))) =
            (2 + 1 / (N : ℚ)) / ((num : ℚ) / (den : ℚ)) := by
        rw [eq_div_iff (ne_of_gt hX_pos), mul_comm, ← hD_ab, hD_ab_eq]
      rw [hprod_eq]
      have h1 : (2 + 1 / (N : ℚ)) / ((num : ℚ) / (den : ℚ)) =
          (2 * (den : ℚ) + (den : ℚ) / (N : ℚ)) / (num : ℚ) := by
        field_simp [ne_of_gt hnum_q, ne_of_gt hden_q,
          show (N : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr h_qpn.1.ne']
      have h2 : 1 - (2 : ℚ) / (3 * (num : ℚ)) = ((num : ℚ) - 2 / 3) / (num : ℚ) := by
        field_simp [ne_of_gt hnum_q]
      rw [h1, h2, div_lt_div_iff_of_pos_right hnum_q]; linarith
    · obtain ⟨q, hqW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
      obtain ⟨hmulD, hcopD, hD_pos, hE_pos, _, _, _⟩ :=
        unitary_split_props h_qpn (Finset.union_subset hU hV)
      have hq_prime := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hqW)
      have hq_v := qpn_factorization_ge_two h_qpn (Finset.sdiff_subset hqW)
      have hE_gt1 : 1 < ∏ r ∈ W, r ^ N.factorization r :=
        lt_of_lt_of_le (lt_of_lt_of_le hq_prime.one_lt
          (by simpa using Nat.pow_le_pow_right hq_prime.pos (by omega : 1 ≤ _)))
          (Nat.le_of_dvd hE_pos (Finset.dvd_prod_of_mem _ hqW))
      have hD_ab_lt : abundancy_index (∏ r ∈ U ∪ V, r ^ N.factorization r) < 2 := by
        unfold abundancy_index; rw [div_lt_iff₀ (by exact_mod_cast hD_pos)]
        exact_mod_cast qpn_proper_unitary_sigma_lt_two_mul h_qpn hD_pos hE_gt1 hmulD hcopD
      have hprod_lt2 :
          ∏ q ∈ V, (1 - 1 / ((q : ℚ) ^ (N.factorization q + 1))) <
            2 / ((num : ℚ) / (den : ℚ)) := by
        rw [lt_div_iff₀ hX_pos, mul_comm, ← hD_ab]; exact hD_ab_lt
      have h2_eq : 2 / ((num : ℚ) / (den : ℚ)) = (2 * (den : ℚ)) / (num : ℚ) := by
        field_simp [ne_of_gt hnum_q, ne_of_gt hden_q]
      have h3_eq : 1 - (2 : ℚ) / (3 * (num : ℚ)) = ((num : ℚ) - 2 / 3) / (num : ℚ) := by
        field_simp [ne_of_gt hnum_q]
      rw [h2_eq] at hprod_lt2; rw [h3_eq]
      have hle : (2 * (den : ℚ)) / (num : ℚ) ≤ ((num : ℚ) - 2 / 3) / (num : ℚ) := by
        rw [div_le_div_iff_of_pos_right hnum_q]; linarith
      linarith
  exact extract_weighted_cofactor_pow hnum_pos hV_odd hprod_lt

end UALBF.QPN.UpperBoundByOmega
