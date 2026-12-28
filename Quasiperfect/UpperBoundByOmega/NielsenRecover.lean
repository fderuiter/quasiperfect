import Quasiperfect.UpperBoundByOmega.NielsenAllKHelpers

/-!
# Budget-Recovery Lemma for `t ≥ 2` in the Uniform All-`k` Nielsen Induction

Proves `nielsen_t_ge_two_recover`: at any `(U, V)` with `t = 2 * |U| + |V| ≥ 2`,
`X_0 < 2`, `M_0 ≤ 2 ^ (2 ^ (t + 1))`, and `g_1 > num_0 ^ 2`, some nonempty prefix
`prefixTake W s` (`1 ≤ s ≤ |W|`) recovers `X_s < 2` and `M_s ≤ 2 ^ (2 ^ (t + s + 1))`.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

/-- Pure-`ℚ` helper: given `q_1 > 11 * 2^B`, `q_{J-1} > 11 * 2^B`, and
    `q_i > 2^(i+3) * 2^B` for `2 ≤ i < J - 1` (with `3 ≤ J`), bounds
    `∑_{i ∈ [1, J)} 1 / q_i < (1 / 4) / 2^B`. -/
private lemma sum_inv_tail_lt_quarter {B J : ℕ} {q : ℕ → ℕ}
    (hJ3 : 3 ≤ J)
    (hq1 : (11 : ℚ) * (2 : ℚ) ^ B < (q 1 : ℚ))
    (hqlast : (11 : ℚ) * (2 : ℚ) ^ B < (q (J - 1) : ℚ))
    (hqmid : ∀ i, 2 ≤ i → i < J - 1 → (2 : ℚ) ^ (i + 3) * (2 : ℚ) ^ B < (q i : ℚ)) :
    ∑ i ∈ Finset.Ico 1 J, (1 : ℚ) / (q i : ℚ) < (1 / 4 : ℚ) / (2 : ℚ) ^ B := by
  have hsplit1 : Finset.Ico 1 J = insert 1 (insert (J - 1) (Finset.Ico 2 (J - 1))) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have hnot1 : 1 ∉ insert (J - 1) (Finset.Ico 2 (J - 1)) := by
    simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  have hnotJ : J - 1 ∉ Finset.Ico 2 (J - 1) := by simp only [Finset.mem_Ico]; omega
  rw [hsplit1, Finset.sum_insert hnot1, Finset.sum_insert hnotJ]
  have h1_lt : (1 : ℚ) / (q 1 : ℚ) < 1 / (11 * (2 : ℚ) ^ B) :=
    one_div_lt_one_div_of_lt (by positivity) hq1
  have hJ_lt : (1 : ℚ) / (q (J - 1) : ℚ) < 1 / (11 * (2 : ℚ) ^ B) :=
    one_div_lt_one_div_of_lt (by positivity) hqlast
  have hmid_lt : ∑ i ∈ Finset.Ico 2 (J - 1), (1 : ℚ) / (q i : ℚ) <
      1 / (16 * (2 : ℚ) ^ B) := by
    have hle : ∑ i ∈ Finset.Ico 2 (J - 1), (1 : ℚ) / (q i : ℚ) ≤
        ∑ i ∈ Finset.Ico 2 (J - 1), (1 : ℚ) / ((2 : ℚ) ^ (i + 3) * (2 : ℚ) ^ B) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi1 := (Finset.mem_Ico.mp hi).1
      have hi2 := (Finset.mem_Ico.mp hi).2
      exact le_of_lt (one_div_lt_one_div_of_lt (by positivity) (hqmid i hi1 hi2))
    have hgeom : ∑ i ∈ Finset.Ico 2 (J - 1), (1 : ℚ) / ((2 : ℚ) ^ (i + 3) * (2 : ℚ) ^ B) =
        (1 / (16 * (2 : ℚ) ^ B)) *
          ∑ k ∈ Finset.range (J - 3), (1 : ℚ) / (2 : ℚ) ^ (k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun i _ => i - 2) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; dsimp only at hab; omega
      · intro k hk; refine ⟨k + 2, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
      · intro i hi
        have hi2 : 2 ≤ i := (Finset.mem_Ico.mp hi).1
        have hex : i + 3 = 4 + (i - 2 + 1) := by omega
        rw [hex, pow_add]; norm_num; ring
    have hlt1 := sum_inv_pow_two_lt (J - 3)
    have hpos16 : (0 : ℚ) < 1 / (16 * (2 : ℚ) ^ B) := by positivity
    calc ∑ i ∈ Finset.Ico 2 (J - 1), (1 : ℚ) / (q i : ℚ)
        ≤ ∑ i ∈ Finset.Ico 2 (J - 1), (1 : ℚ) / ((2 : ℚ) ^ (i + 3) * (2 : ℚ) ^ B) := hle
      _ = (1 / (16 * (2 : ℚ) ^ B)) *
            ∑ k ∈ Finset.range (J - 3), (1 : ℚ) / (2 : ℚ) ^ (k + 1) := hgeom
      _ < (1 / (16 * (2 : ℚ) ^ B)) * 1 := mul_lt_mul_of_pos_left hlt1 hpos16
      _ = 1 / (16 * (2 : ℚ) ^ B) := mul_one _
  have h2B_pos : (0 : ℚ) < (2 : ℚ) ^ B := by positivity
  have hcomb : 1 / (11 * (2 : ℚ) ^ B) + 1 / (11 * (2 : ℚ) ^ B) + 1 / (16 * (2 : ℚ) ^ B) <
      (1 / 4 : ℚ) / (2 : ℚ) ^ B := by
    have : (1 / 11 + 1 / 11 + 1 / 16 : ℚ) < 1 / 4 := by norm_num
    have hrew1 : 1 / (11 * (2 : ℚ) ^ B) + 1 / (11 * (2 : ℚ) ^ B) + 1 / (16 * (2 : ℚ) ^ B) =
        (1 / 11 + 1 / 11 + 1 / 16 : ℚ) / (2 : ℚ) ^ B := by ring
    rw [hrew1]; exact div_lt_div_of_pos_right this h2B_pos
  linarith

set_option maxHeartbeats 800000 in
/-- **Budget-Recovery Lemma for `t ≥ 2`**:
    At any `(U, V)` with `t = 2 * U.card + V.card ≥ 2`, `X_0 < 2`, `M_0 ≤ 2 ^ (2 ^ (t + 1))`,
    and `g_1 > num_0 ^ 2`, there exists `1 ≤ s ≤ W.card` such that at `V' = V ∪ prefixTake W s`,
    `X_s < 2` and `M_s ≤ 2 ^ (2 ^ (t + s + 1))`. -/
lemma nielsen_t_ge_two_recover {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors) (hdisj : Disjoint U V)
    (ht2 : 2 ≤ 2 * U.card + V.card)
    (hw_pos : 1 ≤ (N.primeFactors \ (U ∪ V)).card)
    (hlt0 : sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p <
      2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)))
    (hM0 :
      (((2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) : ℕ) : ℚ) ^ 2 /
        ((2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) -
          sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ)) ≤
        (2 : ℚ) ^ (2 ^ (2 * U.card + V.card + 1)))
    (hg1_gt :
      let W := N.primeFactors \ (U ∪ V)
      let p0 := (W.sort (· ≤ ·))[0]'(by rw [Finset.length_sort]; exact hw_pos)
      let A := ∏ p ∈ U, p ^ N.factorization p
      let num0 := sigma A * ∏ p ∈ V, p
      let den0 := A * ∏ p ∈ V, (p - 1)
      num0 ^ 2 < (2 * den0 - num0) * (p0 - 1) - num0) :
    ∃ s, 1 ≤ s ∧ s ≤ (N.primeFactors \ (U ∪ V)).card ∧
      let V' := V ∪ prefixTake (N.primeFactors \ (U ∪ V)) s
      let A := ∏ p ∈ U, p ^ N.factorization p
      let num' := sigma A * ∏ p ∈ V', p
      let den' := A * ∏ p ∈ V', (p - 1)
      num' < 2 * den' ∧
        (((2 * den' : ℕ) : ℚ) ^ 2 / ((2 * den' - num' : ℕ) : ℚ)) ≤
          (2 : ℚ) ^ (2 ^ (2 * U.card + V.card + s + 1)) := by
  classical
  set W := N.primeFactors \ (U ∪ V)
  set L := W.sort (· ≤ ·)
  have hlen : L.length = W.card := Finset.length_sort (· ≤ ·)
  set t := 2 * U.card + V.card
  set B := 2 ^ (t + 1)
  have hB8 : 8 ≤ B := by
    have : 2 ^ 3 ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [B] using this
  set A := ∏ p ∈ U, p ^ N.factorization p
  set num0 := sigma A * ∏ p ∈ V, p
  set den0 := A * ∏ p ∈ V, (p - 1)
  set b0 := 2 * den0
  set g0 := b0 - num0
  have h0_len : 0 < L.length := by rw [hlen]; exact hw_pos
  set p0 := L[0]'h0_len
  change num0 ^ 2 < g0 * (p0 - 1) - num0 at hg1_gt
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hW_sub : W ⊆ N.primeFactors := Finset.sdiff_subset
  have hnum0_ge9 : 9 ≤ num0 := by
    have h1 : 3 ^ t ≤ num0 := num_ge_three_pow_t h_qpn hU hV
    have h2 : 3 ^ 2 ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) ht2
    exact le_trans (by decide : 9 ≤ 3 ^ 2) (le_trans h2 h1)
  have hden0_le_num0 : den0 ≤ num0 := den_le_num h_qpn hU
  have hb0_pos : 0 < b0 := by omega
  have hg0_pos : 0 < g0 := by omega
  have hden0_pos : 0 < den0 := by omega
  let Vs := fun s => V ∪ prefixTake W s
  let nums := fun s => sigma A * ∏ p ∈ Vs s, p
  let dens := fun s => A * ∏ p ∈ Vs s, (p - 1)
  let Xs := fun s => (nums s : ℚ) / (dens s : ℚ)
  have hVs_sub : ∀ s ≤ W.card, Vs s ⊆ N.primeFactors := fun s hs =>
    Finset.union_subset hV (Finset.Subset.trans (prefixTake_subset W hs) hW_sub)
  have hVs_disj : ∀ s ≤ W.card, Disjoint U (Vs s) := fun s hs =>
    Finset.disjoint_union_right.mpr ⟨hdisj,
      Disjoint.mono_right (prefixTake_subset W hs)
        (Disjoint.mono_left Finset.subset_union_left disjoint_sdiff)⟩
  have hdisj_V_pref : ∀ s ≤ W.card, Disjoint V (prefixTake W s) := fun s hs =>
    Disjoint.mono_right (prefixTake_subset W hs)
      (Disjoint.mono_left Finset.subset_union_right disjoint_sdiff)
  have hX_full : 2 < Xs W.card := by
    have hUV_full : U ∪ Vs W.card = N.primeFactors := by
      dsimp only [Vs]; rw [prefixTake_full W]
      rw [← Finset.union_assoc, Finset.union_sdiff_of_subset (Finset.union_subset hU hV)]
    have hw0 : (N.primeFactors \ (U ∪ Vs W.card)).card = 0 := by rw [hUV_full, Finset.sdiff_self]; rfl
    have hgt := two_den_lt_num_of_W_empty h_qpn hU (hVs_sub W.card le_rfl) (hVs_disj W.card le_rfl) hw0
    have hd_pos : (0 : ℚ) < (dens W.card : ℚ) := by
      exact_mod_cast Nat.mul_pos hA_pos (Finset.prod_pos fun p hp => by
        have := (qpn_prime_odd_ge3 h_qpn (hVs_sub W.card le_rfl hp)).2; omega)
    dsimp only [Xs]; rw [lt_div_iff₀ hd_pos]; exact_mod_cast hgt
  have hV0_eq : Vs 0 = V := by simp [Vs, prefixTake_zero]
  have hX0_gap : 2 - Xs 0 = (2 * (g0 : ℚ)) / (b0 : ℚ) := by
    have hnum0_eq : nums 0 = num0 := by simp [nums, hV0_eq, num0]
    have hden0_eq : dens 0 = den0 := by simp [dens, hV0_eq, den0]
    dsimp only [Xs]; rw [hnum0_eq, hden0_eq]
    have hb0_q : (b0 : ℚ) = 2 * (den0 : ℚ) := by push_cast [b0]; ring
    have hg0_q : (g0 : ℚ) = 2 * (den0 : ℚ) - (num0 : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hlt0)]; push_cast [b0]; ring
    rw [hb0_q, hg0_q]; field_simp [show (den0 : ℚ) ≠ 0 by exact_mod_cast hden0_pos.ne']
  have hX0_pos_gap : (0 : ℚ) < 2 - Xs 0 := by rw [hX0_gap]; positivity
  have hex_J : ∃ j, j ≤ W.card ∧ 2 - Xs j < (1 / 2 : ℚ) * (2 - Xs 0) :=
    ⟨W.card, le_rfl, by linarith⟩
  set J := Nat.find hex_J
  have hJ_spec := Nat.find_spec hex_J
  have hJ_le : J ≤ W.card := hJ_spec.1
  have hJ_lt_gap : 2 - Xs J < (1 / 2 : ℚ) * (2 - Xs 0) := hJ_spec.2
  have hJ_min : ∀ s < J, (1 / 2 : ℚ) * (2 - Xs 0) ≤ 2 - Xs s := fun s hs => by
    have hnot := Nat.find_min hex_J hs; push Not at hnot
    exact hnot (le_trans (le_of_lt hs) hJ_le)
  have hp0_mem : p0 ∈ N.primeFactors := hW_sub ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_len))
  have hp0_3 : 3 ≤ p0 := (qpn_prime_odd_ge3 h_qpn hp0_mem).2
  have hV1 : Vs 1 = insert p0 V := by
    dsimp only [Vs]; obtain ⟨h1, _⟩ := prefixTake_succ W hw_pos
    rw [h1, prefixTake_zero, Finset.union_insert, Finset.union_empty]
  have hp0_not_V : p0 ∉ V := fun h =>
    (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_len))).2
      (Finset.mem_union_right U h)
  have hnum1 : nums 1 = num0 * p0 := by
    dsimp only [nums, num0]; rw [hV1, Finset.prod_insert hp0_not_V]; ring
  have hden1 : dens 1 = den0 * (p0 - 1) := by
    dsimp only [dens, den0]; rw [hV1, Finset.prod_insert hp0_not_V]; ring
  have hX1_gap : (9 / 10 : ℚ) * (2 - Xs 0) < 2 - Xs 1 := by
    have hg1_pos_nat : 9 * num0 < g0 * (p0 - 1) - num0 := by
      have hsq : 9 * num0 ≤ num0 ^ 2 := by nlinarith
      exact lt_of_le_of_lt hsq hg1_gt
    have hge : num0 ≤ g0 * (p0 - 1) := by omega
    have hlt0' : num0 < 2 * den0 := hlt0
    have hlt1 : num0 * p0 < 2 * (den0 * (p0 - 1)) := by
      dsimp only [g0, b0] at hg1_pos_nat hge
      zify [le_of_lt hlt0', hge, (by omega : 1 ≤ p0)] at hg1_pos_nat ⊢
      nlinarith only [hg1_pos_nat]
    have hd0_q : (0 : ℚ) < (den0 : ℚ) := by exact_mod_cast hden0_pos
    have hp0_q : (0 : ℚ) < ((p0 - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p0 - 1)
    have hgap1_eq : 2 - Xs 1 = ((2 * (den0 * (p0 - 1)) - num0 * p0 : ℕ) : ℚ) /
        ((den0 * (p0 - 1) : ℕ) : ℚ) := by
      dsimp only [Xs]; rw [hnum1, hden1, Nat.cast_sub (le_of_lt hlt1)]
      push_cast; field_simp [ne_of_gt hd0_q, ne_of_gt hp0_q]
    rw [hgap1_eq, hX0_gap]
    have hnum_sub : 2 * (den0 * (p0 - 1)) - num0 * p0 = g0 * (p0 - 1) - num0 := by
      dsimp only [g0, b0] at hge ⊢
      zify [le_of_lt hlt1, le_of_lt hlt0', hge, (by omega : 1 ≤ p0)]
      ring
    rw [hnum_sub]
    have hmul_lt : 9 * (g0 * (p0 - 1)) < 10 * (g0 * (p0 - 1) - num0) := by omega
    have hmul_q : (9 : ℚ) * ((g0 : ℚ) * ((p0 - 1 : ℕ) : ℚ)) <
        10 * ((g0 * (p0 - 1) - num0 : ℕ) : ℚ) := by exact_mod_cast hmul_lt
    have hb0_q : (b0 : ℚ) = 2 * (den0 : ℚ) := by exact_mod_cast (rfl : b0 = 2 * den0)
    rw [hb0_q, show (9 / 10 : ℚ) * (2 * (g0 : ℚ) / (2 * (den0 : ℚ))) =
        (9 * (g0 : ℚ)) / (10 * (den0 : ℚ)) by field_simp [ne_of_gt hd0_q]]
    rw [Nat.cast_mul den0 (p0 - 1),
      div_lt_div_iff₀ (mul_pos (by norm_num) hd0_q) (mul_pos hd0_q hp0_q)]
    nlinarith only [hmul_q, hd0_q]
  have hJ_ge2 : 2 ≤ J := by
    by_contra hlt2
    have : J = 0 ∨ J = 1 := by omega
    rcases this with h0 | h1
    · rw [h0] at hJ_lt_gap; linarith only [hJ_lt_gap, hX0_pos_gap]
    · rw [h1] at hJ_lt_gap; linarith only [hJ_lt_gap, hX1_gap, hX0_pos_gap]
  have hJ_ge3 : 3 ≤ J := by
    by_contra hlt3
    have hJ2 : J = 2 := by omega
    have h2_le_W : 2 ≤ W.card := hJ2 ▸ hJ_le
    have h1_len : 1 < L.length := by rw [hlen]; omega
    set p1 := L[1]'h1_len
    have hp0_lt_p1 : p0 < p1 := by
      have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort W (· ≤ ·)) 0 1 h0_len h1_len (by decide)
      have hne : p0 ≠ p1 := fun h =>
        absurd ((List.Nodup.getElem_inj_iff (Finset.sort_nodup W (· ≤ ·))).mp h) (by decide)
      change p0 ≤ p1 at hle; omega
    have hrat := prefixTake_X_ratio h_qpn hU hV (a := 1) (b := 2) (by decide) h2_le_W
    change 1 - ∑ i ∈ Finset.Ico 1 2, (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) ≤ Xs 1 / Xs 2 at hrat
    have hico : Finset.Ico 1 2 = {1} := by decide
    rw [hico, Finset.sum_singleton, list_getD_eq_getElem L h1_len] at hrat
    have h9_mul : 9 * b0 < 2 * g0 * (p1 - 1) := by
      have hsq : 9 * num0 ≤ num0 ^ 2 := by nlinarith only [hnum0_ge9]
      have h1 : 9 * num0 < g0 * (p0 - 1) := by omega
      have h2 : g0 * (p0 - 1) < g0 * (p1 - 1) := Nat.mul_lt_mul_of_pos_left (by omega) hg0_pos
      have h3 : b0 ≤ 2 * num0 := by dsimp only [b0]; omega
      calc 9 * b0 ≤ 9 * (2 * num0) := Nat.mul_le_mul_left 9 h3
        _ = 2 * (9 * num0) := by ring
        _ < 2 * (g0 * (p0 - 1)) := Nat.mul_lt_mul_of_pos_left h1 (by decide)
        _ < 2 * (g0 * (p1 - 1)) := Nat.mul_lt_mul_of_pos_left h2 (by decide)
        _ = 2 * g0 * (p1 - 1) := by ring
    have hp1_gt : (9 : ℚ) / (2 - Xs 0) < (p1 : ℚ) := by
      rw [hX0_gap, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
      have h9q : (9 : ℚ) * (b0 : ℚ) < 2 * (g0 : ℚ) * ((p1 - 1 : ℕ) : ℚ) := by exact_mod_cast h9_mul
      rw [Nat.cast_sub (by omega : 1 ≤ p1), Nat.cast_one] at h9q
      have hg0_q : (0 : ℚ) < (g0 : ℚ) := by exact_mod_cast hg0_pos
      nlinarith only [h9q, hg0_q]
    have hX2_step : Xs 2 = Xs 1 * ((p1 : ℚ) / ((p1 : ℚ) - 1)) :=
      prefixTake_X_step h_qpn hU (s := 1) (show 1 < W.card by omega)
    have hX1_pos : (0 : ℚ) < Xs 1 := by
      dsimp only [Xs]; rw [hnum1, hden1]
      exact div_pos
        (by exact_mod_cast Nat.mul_pos (by omega : 0 < num0) (by omega : 0 < p0))
        (by exact_mod_cast Nat.mul_pos hden0_pos (by omega : 0 < p0 - 1))
    have hp1_q3 : (3 : ℚ) ≤ (p1 : ℚ) := by exact_mod_cast (by omega : 3 ≤ p1)
    have hX2_pos : (0 : ℚ) < Xs 2 := by
      rw [hX2_step]; exact mul_pos hX1_pos (div_pos (by linarith only [hp1_q3]) (by linarith only [hp1_q3]))
    have hX1_lt2 : Xs 1 < 2 := by linarith only [hX1_gap, hX0_pos_gap]
    have hX2_lt3 : Xs 2 < 3 := by
      have hfac : (p1 : ℚ) / ((p1 : ℚ) - 1) ≤ 3 / 2 := by
        rw [div_le_div_iff₀ (by linarith only [hp1_q3]) (by norm_num)]; linarith only [hp1_q3]
      rw [hX2_step]; nlinarith only [hX1_pos, hX1_lt2, hfac]
    have h1_sub : 1 - (2 - Xs 0) / 9 < 1 - (1 : ℚ) / (p1 : ℚ) := by
      have : (1 : ℚ) / (p1 : ℚ) < (2 - Xs 0) / 9 := by
        rw [div_lt_div_iff₀ (by linarith only [hp1_q3]) (by norm_num)]
        have := (div_lt_iff₀ hX0_pos_gap).mp hp1_gt; linarith only [this]
      linarith only [this]
    have h2_gap : 2 - Xs 2 < (1 / 2 : ℚ) * (2 - Xs 0) := hJ2 ▸ hJ_lt_gap
    have hX1_div_X2 : Xs 1 / Xs 2 < 1 - (2 - Xs 0) / 9 := by
      rw [div_lt_iff₀ hX2_pos]; nlinarith only [hX1_gap, h2_gap, hX2_lt3, hX0_pos_gap]
    linarith only [hrat, h1_sub, hX1_div_X2]
  -- Now prove by contradiction that some `s ∈ {1, ..., J - 1}` recovers the budget
  by_contra h_none
  push Not at h_none
  have hlt_s : ∀ s < J, nums s < 2 * dens s := fun s hs => by
    have hg := hJ_min s hs
    have hXs_lt2 : Xs s < 2 := by linarith
    have hd_pos : (0 : ℚ) < (dens s : ℚ) := by
      exact_mod_cast Nat.mul_pos hA_pos (Finset.prod_pos fun p hp => by
        have := (qpn_prime_odd_ge3 h_qpn (hVs_sub s (le_trans (le_of_lt hs) hJ_le) hp)).2; omega)
    dsimp only [Xs] at hXs_lt2
    rw [div_lt_iff₀ hd_pos] at hXs_lt2
    exact_mod_cast hXs_lt2
  have hM_gt_s : ∀ s, 1 ≤ s → s < J →
      (2 : ℚ) ^ (2 ^ (t + s + 1)) <
        (((2 * dens s : ℕ) : ℚ) ^ 2 / ((2 * dens s - nums s : ℕ) : ℚ)) := fun s hs1 hsJ => by
    by_contra hle
    exact h_none s hs1 (le_trans (le_of_lt hsJ) hJ_le) ⟨hlt_s s hsJ, not_lt.mp hle⟩
  have hq_pow_gt : ∀ (s : ℕ), 2 ≤ s → ∀ (hsJ : s < J),
      (2 : ℚ) ^ ((2 ^ s - 1) * B - 1) <
        ((L[s - 1]'(by have := lt_of_lt_of_le hsJ hJ_le; rw [hlen]; omega) - 1 : ℕ) : ℚ) ^ s := by
    intro s hs2 hsJ
    have hs_le : s ≤ W.card := le_trans (le_of_lt hsJ) hJ_le
    have hgap_s : (1 / 2 : ℚ) * ((2 * (g0 : ℚ)) / (b0 : ℚ)) ≤
        (2 * ((2 * dens s - nums s : ℕ) : ℚ)) / ((2 * dens s : ℕ) : ℚ) := by
      have h1 := hJ_min s hsJ
      rw [hX0_gap] at h1
      have hd_pos : (0 : ℚ) < (dens s : ℚ) := by
        exact_mod_cast Nat.mul_pos hA_pos (Finset.prod_pos fun p hp => by
          have := (qpn_prime_odd_ge3 h_qpn (hVs_sub s hs_le hp)).2; omega)
      have hXs_gap : 2 - Xs s = (2 * ((2 * dens s - nums s : ℕ) : ℚ)) / ((2 * dens s : ℕ) : ℚ) := by
        dsimp only [Xs]; rw [Nat.cast_sub (le_of_lt (hlt_s s hsJ))]
        push_cast; field_simp [ne_of_gt hd_pos]
      rwa [← hXs_gap]
    have hbs_eq : 2 * dens s = b0 * ∏ p ∈ prefixTake W s, (p - 1) := by
      dsimp only [dens, b0, den0, Vs]
      rw [Finset.prod_union (hdisj_V_pref s hs_le)]; ring
    have hprod_gt := prefixTake_q_pow_gt_of_M_gt hb0_pos hg0_pos
      (by have := hlt_s s hsJ; omega : 0 < 2 * dens s - nums s) hbs_eq
      (by positivity : (0 : ℚ) < (2 : ℚ) ^ (2 ^ (t + s + 1)))
      hgap_s (hM_gt_s s (by omega) hsJ)
    have hM0_pos : (0 : ℚ) < (b0 : ℚ) ^ 2 / (g0 : ℚ) :=
      div_pos (pow_pos (by exact_mod_cast hb0_pos) 2) (by exact_mod_cast hg0_pos)
    have hdiv_ge : (2 : ℚ) ^ ((2 ^ s - 1) * B - 1) ≤
        (1 / 2 : ℚ) * ((2 : ℚ) ^ (2 ^ (t + s + 1)) / ((b0 : ℚ) ^ 2 / (g0 : ℚ))) := by
      have h1 : (2 : ℚ) ^ (2 ^ (t + s + 1)) / (2 : ℚ) ^ B ≤
          (2 : ℚ) ^ (2 ^ (t + s + 1)) / ((b0 : ℚ) ^ 2 / (g0 : ℚ)) :=
        div_le_div_of_nonneg_left (by positivity) hM0_pos hM0
      have hexp_eq : 2 ^ (t + s + 1) = B + (2 ^ s - 1) * B := by
        have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
        dsimp only [B]
        rw [show t + s + 1 = (t + 1) + s by omega, pow_add, Nat.sub_mul, Nat.one_mul]
        have : 2 ^ (t + 1) ≤ 2 ^ (t + 1) * 2 ^ s := Nat.le_mul_of_pos_right _ h1
        rw [Nat.mul_comm (2 ^ s)]; omega
      have hsub1 : 1 ≤ (2 ^ s - 1) * B := by
        have : 4 ≤ 2 ^ s := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hs2)
        have : 1 ≤ 2 ^ s - 1 := by omega
        nlinarith
      have hpow_div : (1 / 2 : ℚ) * ((2 : ℚ) ^ (2 ^ (t + s + 1)) / (2 : ℚ) ^ B) =
          (2 : ℚ) ^ ((2 ^ s - 1) * B - 1) := by
        rw [hexp_eq, pow_add, mul_div_cancel_left₀ _ (by positivity)]
        rw [show (2 : ℚ) ^ ((2 ^ s - 1) * B) = 2 * (2 : ℚ) ^ ((2 ^ s - 1) * B - 1) by
          conv_lhs => rw [← Nat.sub_add_cancel hsub1, pow_succ']]
        ring
      rw [← hpow_div]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hle_pow : ((∏ p ∈ prefixTake W s, (p - 1) : ℕ) : ℚ) ≤
        ((L[s - 1]'(by rw [hlen]; omega) - 1 : ℕ) : ℚ) ^ s := by
      exact_mod_cast prefixTake_prod_pred_le_pow W (by omega) hs_le
    exact lt_of_le_of_lt hdiv_ge (lt_of_lt_of_le hprod_gt hle_pow)
  have h1_len : 1 < L.length := by rw [hlen]; omega
  have hJ1_len : J - 1 < L.length := by rw [hlen]; omega
  have hq1_gt : (11 : ℚ) * (2 : ℚ) ^ B < (L.getD 1 0 : ℚ) := by
    have h2 := hq_pow_gt 2 le_rfl (by omega)
    rw [list_getD_eq_getElem L h1_len]
    have h121 : ((11 : ℚ) * (2 : ℚ) ^ B) ^ 2 < (2 : ℚ) ^ ((2 ^ 2 - 1) * B - 1) := by
      have hpow_le : (2 : ℚ) ^ (2 * B + 7) ≤ (2 : ℚ) ^ ((2 ^ 2 - 1) * B - 1) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h121_lt : ((11 : ℚ) * (2 : ℚ) ^ B) ^ 2 < (2 : ℚ) ^ (2 * B + 7) := by
        have hpos : (0 : ℚ) < ((2 : ℚ) ^ B) ^ 2 := by positivity
        rw [mul_pow, pow_add, show (2 : ℚ) ^ (2 * B) = ((2 : ℚ) ^ B) ^ 2 by rw [← pow_mul, mul_comm]]
        linarith only [hpos]
      exact lt_of_lt_of_le h121_lt hpow_le
    have hsq_lt : ((11 : ℚ) * (2 : ℚ) ^ B) ^ 2 < ((L[1]'h1_len - 1 : ℕ) : ℚ) ^ 2 := lt_trans h121 h2
    have hlin : (11 : ℚ) * (2 : ℚ) ^ B < ((L[1]'h1_len - 1 : ℕ) : ℚ) := by
      have h0 : (0 : ℚ) ≤ (11 : ℚ) * (2 : ℚ) ^ B := by positivity
      have h1 : (0 : ℚ) ≤ ((L[1]'h1_len - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      nlinarith only [hsq_lt, h0, h1]
    have hsub_le : ((L[1]'h1_len - 1 : ℕ) : ℚ) ≤ (L[1]'h1_len : ℚ) := by exact_mod_cast Nat.sub_le _ 1
    linarith only [hlin, hsub_le]
  have hqlast_gt : (11 : ℚ) * (2 : ℚ) ^ B < (L.getD (J - 1) 0 : ℚ) := by
    rw [list_getD_eq_getElem L h1_len] at hq1_gt; rw [list_getD_eq_getElem L hJ1_len]
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort W (· ≤ ·)) 1 (J - 1) h1_len hJ1_len (by omega)
    have hle_q : (L[1]'h1_len : ℚ) ≤ (L[J - 1]'hJ1_len : ℚ) := by exact_mod_cast hle
    linarith
  have hqmid_gt : ∀ i, 2 ≤ i → i < J - 1 → (2 : ℚ) ^ (i + 3) * (2 : ℚ) ^ B < (L.getD i 0 : ℚ) := by
    intro i hi2 hiJ
    have hi_len : i < L.length := by rw [hlen]; omega
    have hs_pow := hq_pow_gt (i + 1) (by omega) (by omega)
    rw [list_getD_eq_getElem L hi_len]
    have hexp := exp_step_ge_three hB8 (by omega : 3 ≤ i + 1)
    have hpow_le : ((2 : ℚ) ^ (i + 3) * (2 : ℚ) ^ B) ^ (i + 1) ≤ (2 : ℚ) ^ ((2 ^ (i + 1) - 1) * B - 1) := by
      rw [← pow_add, ← pow_mul]
      refine pow_le_pow_right₀ (by norm_num) ?_
      have hcomm : (i + 3 + B) * (i + 1) = (i + 1) * (B + (i + 1) + 2) := by ring
      rw [hcomm]; exact hexp
    have hlt_pow : ((2 : ℚ) ^ (i + 3) * (2 : ℚ) ^ B) ^ (i + 1) < ((L[i]'hi_len - 1 : ℕ) : ℚ) ^ (i + 1) :=
      lt_of_le_of_lt hpow_le hs_pow
    have hlt_lin : (2 : ℚ) ^ (i + 3) * (2 : ℚ) ^ B < ((L[i]'hi_len - 1 : ℕ) : ℚ) := by
      by_contra hge; push Not at hge
      have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hge (i + 1)
      exact not_lt_of_ge hpow hlt_pow
    have hsub_le : ((L[i]'hi_len - 1 : ℕ) : ℚ) ≤ (L[i]'hi_len : ℚ) := by exact_mod_cast Nat.sub_le _ 1
    exact lt_of_lt_of_le hlt_lin hsub_le
  have hsum_lt := sum_inv_tail_lt_quarter hJ_ge3 hq1_gt hqlast_gt hqmid_gt
  have hrat := prefixTake_X_ratio h_qpn hU hV (a := 1) (b := J) (by omega) hJ_le
  change 1 - ∑ i ∈ Finset.Ico 1 J, (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) ≤ Xs 1 / Xs J at hrat
  have hQ0_le : (b0 : ℚ) / (g0 : ℚ) ≤ (2 : ℚ) ^ B := by
    have hb0_ge1 : (1 : ℚ) ≤ (b0 : ℚ) := by exact_mod_cast hb0_pos
    have h1 : (b0 : ℚ) / (g0 : ℚ) ≤ (b0 : ℚ) ^ 2 / (g0 : ℚ) := by
      rw [div_le_div_iff_of_pos_right (by exact_mod_cast hg0_pos)]; nlinarith only [hb0_ge1]
    exact le_trans h1 hM0
  have hgap_ge : (2 : ℚ) / (2 : ℚ) ^ B ≤ 2 - Xs 0 := by
    rw [hX0_gap, div_le_div_iff₀ (by positivity) (by exact_mod_cast hb0_pos)]
    have hq := (div_le_iff₀ (by exact_mod_cast hg0_pos)).mp hQ0_le
    linarith only [hq]
  have hXJ_step : Xs J = Xs (J - 1) * ((L[J - 1]'hJ1_len : ℚ) / ((L[J - 1]'hJ1_len : ℚ) - 1)) := by
    have hst := prefixTake_X_step h_qpn hU (s := J - 1) (show J - 1 < W.card by omega)
    rw [show J - 1 + 1 = J by omega] at hst
    exact hst
  have hqJ3 : (3 : ℚ) ≤ (L[J - 1]'hJ1_len : ℚ) := by
    exact_mod_cast (qpn_prime_odd_ge3 h_qpn (hW_sub ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hJ1_len)))).2
  have hXJ_pos : (0 : ℚ) < Xs J := by
    have hX1_pos : (0 : ℚ) < Xs 1 := by
      dsimp only [Xs]; rw [hnum1, hden1]
      exact div_pos
        (by exact_mod_cast Nat.mul_pos (by omega : 0 < num0) (by omega : 0 < p0))
        (by exact_mod_cast Nat.mul_pos hden0_pos (by omega : 0 < p0 - 1))
    linarith only [hX1_pos, hX1_gap, hJ_lt_gap, hX0_pos_gap]
  have hXJ_lt3 : Xs J < 3 := by
    have hprev_lt2 : Xs (J - 1) < 2 := by
      have := hJ_min (J - 1) (by omega); linarith only [this, hX0_pos_gap]
    have hprev_nonneg : (0 : ℚ) ≤ Xs (J - 1) := by dsimp only [Xs]; positivity
    have hfac : (L[J - 1]'hJ1_len : ℚ) / ((L[J - 1]'hJ1_len : ℚ) - 1) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by linarith only [hqJ3]) (by norm_num)]; linarith only [hqJ3]
    rw [hXJ_step]; nlinarith only [hprev_lt2, hprev_nonneg, hfac]
  have hX1_div_XJ : Xs 1 / Xs J < 1 - (1 / 4 : ℚ) / (2 : ℚ) ^ B := by
    rw [div_lt_iff₀ hXJ_pos]
    have h1 : (1 / 4 : ℚ) / (2 : ℚ) ^ B * Xs J < (3 / 8 : ℚ) * (2 / (2 : ℚ) ^ B) := by
      have h1a : (1 / 4 : ℚ) / (2 : ℚ) ^ B * Xs J < (1 / 4 : ℚ) / (2 : ℚ) ^ B * 3 :=
        mul_lt_mul_of_pos_left hXJ_lt3 (by positivity)
      have h1b : (1 / 4 : ℚ) / (2 : ℚ) ^ B * 3 = (3 / 8 : ℚ) * (2 / (2 : ℚ) ^ B) := by ring
      linarith only [h1a, h1b]
    have h2 : (3 / 8 : ℚ) * (2 / (2 : ℚ) ^ B) ≤ (3 / 8 : ℚ) * (2 - Xs 0) :=
      mul_le_mul_of_nonneg_left hgap_ge (by norm_num)
    have h3 : (1 - (1 / 4 : ℚ) / (2 : ℚ) ^ B) * Xs J =
        Xs J - (1 / 4 : ℚ) / (2 : ℚ) ^ B * Xs J := by ring
    linarith only [h1, h2, h3, hX1_gap, hJ_lt_gap, hX0_pos_gap]
  linarith only [hrat, hsum_lt, hX1_div_XJ]

end UALBF.QPN.UpperBoundByOmega
