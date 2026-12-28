import Quasiperfect.UpperBoundByOmega.NielsenRecover

/-!
# Entry Recovery Case C (`p_0 = 3, p_1 ≥ 17`) for the All-`k` Nielsen Bound
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

/-- Exponent inequality `(s - 1) * (s + 2) ≤ 2 ^ (s + 1) - 5` for `s ≥ 4`. -/
private lemma exp_entry_p3 {s : ℕ} (hs : 4 ≤ s) : (s - 1) * (s + 2) ≤ 2 ^ (s + 1) - 5 := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 32 ≤ 2 ^ (m + 1) :=
      le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
    have hmul : 2 * ((m - 1) * (m + 2)) ≥ m * (m + 3) := by
      have : (m - 1) + 1 = m := by omega
      nlinarith
    have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
    rw [show m + 1 - 1 = m by omega, show m + 1 + 2 = m + 3 by omega]
    omega

set_option maxHeartbeats 800000 in
/-- Case C (`p_0 = 3, p_1 ≥ 17`): recovers `2 ≤ s ≤ k` with `X_s < 2` and `M_s ≤ 2^(2^(s+1))`. -/
lemma nielsen_entry_p3_ge17 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hk3 : 3 ≤ N.primeFactors.card)
    (hp0 : (N.primeFactors.sort (· ≤ ·))[0]'(by rw [Finset.length_sort]; omega) = 3)
    (hp1 : 17 ≤ (N.primeFactors.sort (· ≤ ·))[1]'(by rw [Finset.length_sort]; omega)) :
    ∃ s, 2 ≤ s ∧ s ≤ N.primeFactors.card ∧
      let V := prefixTake N.primeFactors s
      (∏ p ∈ V, p < 2 * ∏ p ∈ V, (p - 1)) ∧
      ((2 * ∏ p ∈ V, (p - 1) : ℕ) : ℚ) ^ 2 /
        ((2 * ∏ p ∈ V, (p - 1) - ∏ p ∈ V, p : ℕ) : ℚ) ≤ (2 : ℚ) ^ (2 ^ (s + 1)) := by
  set W := N.primeFactors
  set L := W.sort (· ≤ ·)
  have hlen : L.length = W.card := Finset.length_sort (· ≤ ·)
  have h0_len : 0 < L.length := by rw [hlen]; omega
  have h1_len : 1 < L.length := by rw [hlen]; omega
  have h2_len : 2 < L.length := by rw [hlen]; omega
  have hpair := Finset.pairwise_sort W (· ≤ ·)
  have hnodup := Finset.sort_nodup W (· ≤ ·)
  have hlt_L : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i]'hi < L[j]'hj :=
    fun i j hi hj hij => by
      have hle : L[i]'hi ≤ L[j]'hj := List.pairwise_iff_getElem.mp hpair i j hi hj hij
      have hne : L[i]'hi ≠ L[j]'hj := fun h => absurd ((List.Nodup.getElem_inj_iff hnodup).mp h) (by omega)
      omega
  have hp2_ge : 18 ≤ L[2]'h2_len := by
    have hlt := hlt_L 1 2 h1_len h2_len (by decide)
    change 17 ≤ L[1]'h1_len at hp1
    omega
  let Vs := fun s => prefixTake W s
  let nums := fun s => ∏ p ∈ Vs s, p
  let dens := fun s => ∏ p ∈ Vs s, (p - 1)
  let Xs := fun s => (nums s : ℚ) / (dens s : ℚ)
  have hsig1 : sigma 1 = 1 := by decide
  have hVs_sub : ∀ s ≤ W.card, Vs s ⊆ N.primeFactors := fun s hs => prefixTake_subset W hs
  have hX_full : (2 : ℚ) < Xs W.card := by
    have hfull : Vs W.card = N.primeFactors := prefixTake_full W
    have hgt := two_den_lt_num_of_W_empty h_qpn (U := ∅) (V := N.primeFactors)
      (Finset.empty_subset _) Subset.rfl (Finset.disjoint_empty_left _) (by simp)
    simp only [Finset.prod_empty, hsig1, one_mul] at hgt
    have hd_pos : (0 : ℚ) < (dens W.card : ℚ) := by
      exact_mod_cast Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hVs_sub _ le_rfl hp)).2; omega
    dsimp only [Xs]; rw [lt_div_iff₀ hd_pos]
    have : ((2 * dens W.card : ℕ) : ℚ) < (nums W.card : ℚ) := by
      exact_mod_cast (by simpa only [nums, dens, hfull] using hgt)
    push_cast at this; linarith only [this]
  have hV1_eq : Vs 1 = {3} := by
    dsimp only [Vs]; obtain ⟨h1, _⟩ := prefixTake_succ W (by omega : 0 < W.card)
    rw [h1, prefixTake_zero, hp0]; rfl
  have hX1 : Xs 1 = 3 / 2 := by dsimp only [Xs, nums, dens]; rw [hV1_eq]; norm_num
  have hX2_eq : Xs 2 = Xs 1 * ((L[1]'h1_len : ℚ) / ((L[1]'h1_len : ℚ) - 1)) := by
    have hst := prefixTake_X_step h_qpn (U := ∅) (V := ∅) (Finset.empty_subset _)
      (s := 1) (by simpa [W] using (by omega : 1 < W.card))
    simpa only [Finset.prod_empty, hsig1, one_mul, Finset.empty_union, Finset.sdiff_empty] using hst
  have hX3_eq : Xs 3 = Xs 2 * ((L[2]'h2_len : ℚ) / ((L[2]'h2_len : ℚ) - 1)) := by
    have hst := prefixTake_X_step h_qpn (U := ∅) (V := ∅) (Finset.empty_subset _)
      (s := 2) (by simpa [W] using (by omega : 2 < W.card))
    simpa only [Finset.prod_empty, hsig1, one_mul, Finset.empty_union, Finset.sdiff_empty] using hst
  have hX2_le : Xs 2 ≤ 51 / 32 := by
    rw [hX2_eq, hX1]
    have hq : (17 : ℚ) ≤ (L[1]'h1_len : ℚ) := by exact_mod_cast hp1
    have hfac : (L[1]'h1_len : ℚ) / ((L[1]'h1_len : ℚ) - 1) ≤ 17 / 16 := by
      rw [div_le_div_iff₀ (by linarith only [hq]) (by norm_num)]; linarith only [hq]
    linarith only [hfac]
  have hX3_le : Xs 3 ≤ 27 / 16 := by
    rw [hX3_eq]
    have hq : (18 : ℚ) ≤ (L[2]'h2_len : ℚ) := by exact_mod_cast hp2_ge
    have hfac : (L[2]'h2_len : ℚ) / ((L[2]'h2_len : ℚ) - 1) ≤ 18 / 17 := by
      rw [div_le_div_iff₀ (by linarith only [hq]) (by norm_num)]; linarith only [hq]
    have hX2_nn : (0 : ℚ) ≤ Xs 2 := by dsimp only [Xs]; positivity
    have hfac_nn : (0 : ℚ) ≤ (L[2]'h2_len : ℚ) / ((L[2]'h2_len : ℚ) - 1) :=
      div_nonneg (by linarith only [hq]) (by linarith only [hq])
    nlinarith only [hX2_le, hX2_nn, hfac, hfac_nn]
  have hex_J : ∃ j ≤ W.card, (7 / 4 : ℚ) < Xs j := ⟨W.card, le_rfl, by linarith only [hX_full]⟩
  classical
  set J := Nat.find hex_J
  have hJ_spec : J ≤ W.card ∧ (7 / 4 : ℚ) < Xs J := Nat.find_spec hex_J
  have hJ_le : J ≤ W.card := hJ_spec.1
  have hJ_gt : (7 / 4 : ℚ) < Xs J := hJ_spec.2
  have hJ_min : ∀ s < J, Xs s ≤ 7 / 4 := fun s hs => by
    have := Nat.find_min hex_J hs; push Not at this
    exact this (le_trans (le_of_lt hs) hJ_le)
  have hJ_ge4 : 4 ≤ J := by
    by_contra hlt4
    have hcases : J = 0 ∨ J = 1 ∨ J = 2 ∨ J = 3 := by omega
    rcases hcases with h | h | h | h
    · have hX0 : Xs 0 = 1 := by dsimp only [Xs, nums, dens, Vs]; rw [prefixTake_zero]; norm_num
      rw [h] at hJ_gt; linarith only [hX0, hJ_gt]
    · rw [h] at hJ_gt; linarith only [hX1, hJ_gt]
    · rw [h] at hJ_gt; linarith only [hX2_le, hJ_gt]
    · rw [h] at hJ_gt; linarith only [hX3_le, hJ_gt]
  by_contra h_none; push Not at h_none
  have hlt_s : ∀ s < J, nums s < 2 * dens s := fun s hs => by
    have hXs_lt2 : Xs s < 2 := by linarith only [hJ_min s hs]
    have hd_pos : (0 : ℚ) < (dens s : ℚ) := by
      exact_mod_cast Finset.prod_pos fun p hp => by
        have := (qpn_prime_odd_ge3 h_qpn (hVs_sub s (le_trans (le_of_lt hs) hJ_le) hp)).2; omega
    dsimp only [Xs] at hXs_lt2; rw [div_lt_iff₀ hd_pos] at hXs_lt2; exact_mod_cast hXs_lt2
  have hq_pow_gt : ∀ (s : ℕ), 3 ≤ s → ∀ (hsJ : s < J),
      (2 : ℚ) ^ (2 ^ (s + 1) - 5) <
        ((L[s - 1]'(by have := lt_of_lt_of_le hsJ hJ_le; rw [hlen]; omega) - 1 : ℕ) : ℚ) ^ (s - 1) := by
    intro s hs3 hsJ
    have hs_le : s ≤ W.card := le_trans (le_of_lt hsJ) hJ_le
    have hM_gt : (2 : ℚ) ^ (2 ^ (s + 1)) <
        ((2 * dens s : ℕ) : ℚ) ^ 2 / ((2 * dens s - nums s : ℕ) : ℚ) := by
      by_contra hle; exact h_none s (by omega) hs_le ⟨hlt_s s hsJ, not_lt.mp hle⟩
    have hgap_s : (1 / 2 : ℚ) * ((2 * ((1 : ℕ) : ℚ)) / ((4 : ℕ) : ℚ)) ≤
        (2 * ((2 * dens s - nums s : ℕ) : ℚ)) / ((2 * dens s : ℕ) : ℚ) := by
      have h1 := hJ_min s hsJ
      have hd_pos : (0 : ℚ) < (dens s : ℚ) := by
        exact_mod_cast Finset.prod_pos fun p hp => by
          have := (qpn_prime_odd_ge3 h_qpn (hVs_sub s hs_le hp)).2; omega
      have hXs_gap : 2 - Xs s = (2 * ((2 * dens s - nums s : ℕ) : ℚ)) / ((2 * dens s : ℕ) : ℚ) := by
        dsimp only [Xs]; rw [Nat.cast_sub (le_of_lt (hlt_s s hsJ))]
        push_cast; field_simp [ne_of_gt hd_pos]
      rw [← hXs_gap]; norm_num; linarith only [h1]
    have hbs_eq : 2 * dens s = 4 * ∏ i ∈ Finset.Ico 1 s, (L.getD i 0 - 1) := by
      dsimp only [dens, Vs]; rw [prefixTake_prod W (fun p => p - 1) hs_le]
      have hsplit : Finset.range s = insert 0 (Finset.Ico 1 s) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.prod_insert (by simp), list_getD_eq_getElem L h0_len, hp0]; ring
    have hprod_gt := prefixTake_q_pow_gt_of_M_gt (b0 := 4) (g0 := 1) (by decide) (by decide)
      (by have := hlt_s s hsJ; omega : 0 < 2 * dens s - nums s) hbs_eq
      (by positivity : (0 : ℚ) < (2 : ℚ) ^ (2 ^ (s + 1))) hgap_s hM_gt
    have hdiv_eq : (1 / 2 : ℚ) * ((2 : ℚ) ^ (2 ^ (s + 1)) / (((4 : ℕ) : ℚ) ^ 2 / ((1 : ℕ) : ℚ))) =
        (2 : ℚ) ^ (2 ^ (s + 1) - 5) := by
      have h16 : 5 ≤ 2 ^ (s + 1) :=
        le_trans (by decide : 5 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show (2 : ℚ) ^ (2 ^ (s + 1)) = (2 : ℚ) ^ 5 * (2 : ℚ) ^ (2 ^ (s + 1) - 5) by
        rw [← pow_add, Nat.add_sub_of_le h16]]
      norm_num; ring
    rw [hdiv_eq] at hprod_gt
    have hprod_le : ∏ i ∈ Finset.Ico 1 s, (L.getD i 0 - 1) ≤
        (L[s - 1]'(by rw [hlen]; omega) - 1) ^ (s - 1) := by
      calc ∏ i ∈ Finset.Ico 1 s, (L.getD i 0 - 1)
          ≤ ∏ _i ∈ Finset.Ico 1 s, (L[s - 1]'(by rw [hlen]; omega) - 1) := by
            refine Finset.prod_le_prod' fun i hi => ?_
            have hi1 := (Finset.mem_Ico.mp hi).1
            have hi2 := (Finset.mem_Ico.mp hi).2
            have hi_len : i < L.length := by rw [hlen]; omega
            rw [list_getD_eq_getElem L hi_len]
            by_cases heq : i = s - 1
            · subst heq; exact le_rfl
            · exact Nat.sub_le_sub_right (le_of_lt (hlt_L i (s - 1) hi_len (by rw [hlen]; omega) (by omega))) 1
        _ = (L[s - 1]'(by rw [hlen]; omega) - 1) ^ (s - 1) := by simp
    exact lt_of_lt_of_le hprod_gt (by exact_mod_cast hprod_le)
  have hq2_ge47 : (47 : ℚ) ≤ (L.getD 2 0 : ℚ) := by
    have h3 := hq_pow_gt 3 le_rfl (by omega)
    rw [list_getD_eq_getElem L h2_len]
    have h45 : (45 : ℚ) ^ 2 < ((L[2]'h2_len - 1 : ℕ) : ℚ) ^ 2 := by
      have h1 : (45 : ℚ) ^ 2 < (2 : ℚ) ^ (2 ^ (3 + 1) - 5) := by norm_num
      exact lt_trans h1 h3
    have h45_lt : (45 : ℚ) < ((L[2]'h2_len - 1 : ℕ) : ℚ) := by
      have h0 : (0 : ℚ) ≤ ((L[2]'h2_len - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      nlinarith only [h45, h0]
    have hnat : 45 < L[2]'h2_len - 1 := by exact_mod_cast h45_lt
    exact_mod_cast (by omega : 47 ≤ L[2]'h2_len)
  have hJ1_len : J - 1 < L.length := by rw [hlen]; omega
  have hqJ1_ge47 : (47 : ℚ) ≤ (L.getD (J - 1) 0 : ℚ) := by
    rw [list_getD_eq_getElem L h2_len] at hq2_ge47; rw [list_getD_eq_getElem L hJ1_len]
    have hle : L[2]'h2_len ≤ L[J - 1]'hJ1_len := by
      by_cases hJ4 : J - 1 = 2
      · omega
      · exact le_of_lt (hlt_L 2 (J - 1) h2_len hJ1_len (by omega))
    exact le_trans hq2_ge47 (by exact_mod_cast hle)
  have hsum_lt : ∑ i ∈ Finset.Ico 1 J, (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) < 1 / 7 := by
    have h1_le : (1 : ℚ) / ((L.getD 1 0 : ℕ) : ℚ) ≤ 1 / 17 := by
      rw [list_getD_eq_getElem L h1_len]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp1)
    have h2_le : (1 : ℚ) / ((L.getD 2 0 : ℕ) : ℚ) ≤ 1 / 47 :=
      one_div_le_one_div_of_le (by norm_num) hq2_ge47
    have hlast_le : (1 : ℚ) / ((L.getD (J - 1) 0 : ℕ) : ℚ) ≤ 1 / 47 :=
      one_div_le_one_div_of_le (by norm_num) hqJ1_ge47
    by_cases hJ4 : J = 4
    · rw [hJ4, show Finset.Ico 1 4 = {1, 2, 3} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
      rw [hJ4, show 4 - 1 = 3 by decide] at hlast_le; linarith only [h1_le, h2_le, hlast_le]
    · have hJ5 : 5 ≤ J := by omega
      have hsplit : Finset.Ico 1 J =
          insert 1 (insert 2 (insert (J - 1) (Finset.Ico 3 (J - 1)))) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp)]
      have hmid_le : ∑ i ∈ Finset.Ico 3 (J - 1), (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) < 1 / 32 := by
        have hterm : ∀ i ∈ Finset.Ico 3 (J - 1),
            (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ (i + 3) := by
          intro i hi
          have hi3 := (Finset.mem_Ico.mp hi).1
          have hiJ := (Finset.mem_Ico.mp hi).2
          have hi_len : i < L.length := by rw [hlen]; omega
          have hs := hq_pow_gt (i + 1) (by omega) (by omega)
          have hexp := exp_entry_p3 (by omega : 4 ≤ i + 1)
          have hpow_le : ((2 : ℚ) ^ (i + 3)) ^ i ≤ (2 : ℚ) ^ (2 ^ (i + 1 + 1) - 5) := by
            rw [← pow_mul]
            refine pow_le_pow_right₀ (by norm_num) ?_
            have : (i + 3) * i = (i + 1 - 1) * (i + 1 + 2) := by
              rw [show i + 1 - 1 = i by omega]; ring
            rw [this]; exact hexp
          have hlt_pow : ((2 : ℚ) ^ (i + 3)) ^ i < ((L[i]'hi_len - 1 : ℕ) : ℚ) ^ i := by
            refine lt_of_le_of_lt hpow_le ?_
            simpa [show i + 1 - 1 = i by omega] using hs
          have hlt_lin : (2 : ℚ) ^ (i + 3) < (L[i]'hi_len : ℚ) := by
            have h1 : (2 : ℚ) ^ (i + 3) < ((L[i]'hi_len - 1 : ℕ) : ℚ) := by
              by_contra hge; push Not at hge
              exact not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _) hge i) hlt_pow
            exact lt_of_lt_of_le h1 (by exact_mod_cast Nat.sub_le _ 1)
          rw [list_getD_eq_getElem L hi_len]
          exact le_of_lt (one_div_lt_one_div_of_lt (by positivity) hlt_lin)
        have hgeom : ∑ i ∈ Finset.Ico 3 (J - 1), (1 : ℚ) / (2 : ℚ) ^ (i + 3) =
            (1 / 32 : ℚ) * ∑ k ∈ Finset.range (J - 4), (1 : ℚ) / (2 : ℚ) ^ (k + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun i _ => i - 3) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
          · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; dsimp only at hab; omega
          · intro k hk; refine ⟨k + 3, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
          · intro i hi
            have hi3 := (Finset.mem_Ico.mp hi).1
            rw [show i + 3 = 5 + (i - 3 + 1) by omega, pow_add]; norm_num; ring
        have h1 := Finset.sum_le_sum hterm
        have h2 := sum_inv_pow_two_lt (J - 4)
        linarith only [h1, hgeom, h2]
      linarith only [h1_le, h2_le, hlast_le, hmid_le]
  have hrat := prefixTake_X_ratio h_qpn (U := ∅) (V := ∅) (Finset.empty_subset _)
    (Finset.empty_subset _) (a := 1) (b := J) (by omega) (by simpa [W] using hJ_le)
  simp only [Finset.prod_empty, hsig1, one_mul, Finset.empty_union, Finset.sdiff_empty] at hrat
  change 1 - ∑ i ∈ Finset.Ico 1 J, (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) ≤ Xs 1 / Xs J at hrat
  have hX1_div_XJ : Xs 1 / Xs J < 6 / 7 := by
    rw [hX1, div_lt_div_iff₀ (by linarith only [hJ_gt]) (by norm_num)]; linarith only [hJ_gt]
  linarith only [hrat, hsum_lt, hX1_div_XJ]

end UALBF.QPN.UpperBoundByOmega
