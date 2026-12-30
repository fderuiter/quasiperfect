import Quasiperfect.UpperBoundByOmega.NielsenEntryP3
import Mathlib.Tactic.NormNum.Prime

/-!
# Entry Recovery (`t = 0 → t ≥ 2`) for the All-`k` Nielsen Bound

Proves Case D (`p_0 ≥ 5, ¬(p_0 = 5 ∧ p_1 ≤ 11)`) and combines Cases A–D into
`nielsen_entry_recover`: for every quasiperfect `N` with `k = N.primeFactors.card ≥ 3`,
there exists `V ⊆ N.primeFactors` with `2 ≤ V.card`, `X(∅, V) < 2`, and
`M(∅, V) ≤ 2 ^ (2 ^ (V.card + 1))`.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

/-- Exponent inequality `s * (s + 3) ≤ 2 ^ (s + 1) - 3` for `s ≥ 4`. -/
private lemma exp_entry_p5 {s : ℕ} (hs : 4 ≤ s) : s * (s + 3) ≤ 2 ^ (s + 1) - 3 := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 32 ≤ 2 ^ (m + 1) :=
      le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by decide) (by omega))
    have hmul : 2 * (m * (m + 3)) ≥ (m + 1) * (m + 4) := by nlinarith
    have h2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
    rw [show m + 1 + 3 = m + 4 by omega]
    omega

set_option maxHeartbeats 800000 in
/-- Case D (`p_0 ≥ 5` and `¬(p_0 = 5 ∧ p_1 ≤ 11)`): recovers `2 ≤ s ≤ k` with `X_s < 2` and `M_s ≤ 2^(2^(s+1))`. -/
private lemma nielsen_entry_p5_large {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hk3 : 3 ≤ N.primeFactors.card)
    (hp0 : 5 ≤ (N.primeFactors.sort (· ≤ ·))[0]'(by rw [Finset.length_sort]; omega))
    (hcase : (5 = (N.primeFactors.sort (· ≤ ·))[0]'(by rw [Finset.length_sort]; omega) ∧
        13 ≤ (N.primeFactors.sort (· ≤ ·))[1]'(by rw [Finset.length_sort]; omega)) ∨
      7 ≤ (N.primeFactors.sort (· ≤ ·))[0]'(by rw [Finset.length_sort]; omega)) :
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
  have hX0 : Xs 0 = 1 := by dsimp only [Xs, nums, dens, Vs]; rw [prefixTake_zero]; norm_num
  have hstep : ∀ s (hs : s < W.card),
      Xs (s + 1) = Xs s * ((L[s]'(by rw [hlen]; exact hs) : ℚ) / ((L[s]'(by rw [hlen]; exact hs) : ℚ) - 1)) := by
    intro s hs
    have hst := prefixTake_X_step h_qpn (U := ∅) (V := ∅) (Finset.empty_subset _)
      (s := s) (by simpa [W] using hs)
    simpa only [Finset.prod_empty, hsig1, one_mul, Finset.empty_union, Finset.sdiff_empty] using hst
  have hX1_le : Xs 1 ≤ 5 / 4 := by
    rw [hstep 0 (by omega), hX0, one_mul]
    have hq : (5 : ℚ) ≤ (L[0]'h0_len : ℚ) := by exact_mod_cast hp0
    rw [div_le_div_iff₀ (by linarith only [hq]) (by norm_num)]; linarith only [hq]
  have hX2_le : Xs 2 ≤ 65 / 48 := by
    rw [hstep 1 (by omega), hstep 0 (by omega), hX0, one_mul]
    rcases hcase with ⟨heq5, hp1_13⟩ | hp0_7
    · have hq0 : (L[0]'h0_len : ℚ) = 5 := by exact_mod_cast heq5.symm
      have hq1 : (13 : ℚ) ≤ (L[1]'h1_len : ℚ) := by exact_mod_cast hp1_13
      have hf1 : (L[1]'h1_len : ℚ) / ((L[1]'h1_len : ℚ) - 1) ≤ 13 / 12 := by
        rw [div_le_div_iff₀ (by linarith only [hq1]) (by norm_num)]; linarith only [hq1]
      rw [hq0]; linarith only [hf1]
    · have hp1_ge : 8 ≤ L[1]'h1_len := by
        have hlt := hlt_L 0 1 h0_len h1_len (by decide)
        change 7 ≤ L[0]'h0_len at hp0_7; omega
      have hp1_prime : (L[1]'h1_len).Prime :=
        Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1_len))
      have hp1_11 : 11 ≤ L[1]'h1_len := by
        by_contra hlt11
        have hcases : L[1]'h1_len = 8 ∨ L[1]'h1_len = 9 ∨ L[1]'h1_len = 10 := by omega
        rcases hcases with h | h | h <;> rw [h] at hp1_prime <;> norm_num at hp1_prime
      have hq0 : (7 : ℚ) ≤ (L[0]'h0_len : ℚ) := by exact_mod_cast hp0_7
      have hq1 : (11 : ℚ) ≤ (L[1]'h1_len : ℚ) := by exact_mod_cast hp1_11
      have hf0 : (L[0]'h0_len : ℚ) / ((L[0]'h0_len : ℚ) - 1) ≤ 7 / 6 := by
        rw [div_le_div_iff₀ (by linarith only [hq0]) (by norm_num)]; linarith only [hq0]
      have hf1 : (L[1]'h1_len : ℚ) / ((L[1]'h1_len : ℚ) - 1) ≤ 11 / 10 := by
        rw [div_le_div_iff₀ (by linarith only [hq1]) (by norm_num)]; linarith only [hq1]
      have hf0_nn : (0 : ℚ) ≤ (L[0]'h0_len : ℚ) / ((L[0]'h0_len : ℚ) - 1) :=
        div_nonneg (by linarith only [hq0]) (by linarith only [hq0])
      nlinarith only [hf0, hf1, hf0_nn]
  have hX3_le : Xs 3 < 3 / 2 := by
    rw [hstep 2 (by omega)]
    have hp2_13 : 13 ≤ L[2]'h2_len := by
      rcases hcase with ⟨_, hp1_13⟩ | hp0_7
      · have hlt := hlt_L 1 2 h1_len h2_len (by decide)
        change 13 ≤ L[1]'h1_len at hp1_13; omega
      · have hp1_8 : 8 ≤ L[1]'h1_len := by
          have hlt := hlt_L 0 1 h0_len h1_len (by decide)
          change 7 ≤ L[0]'h0_len at hp0_7; omega
        have hp1_p : (L[1]'h1_len).Prime :=
          Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1_len))
        have hp1_11 : 11 ≤ L[1]'h1_len := by
          by_contra hlt11; have : L[1]'h1_len = 8 ∨ L[1]'h1_len = 9 ∨ L[1]'h1_len = 10 := by omega
          rcases this with h | h | h <;> rw [h] at hp1_p <;> norm_num at hp1_p
        have hp2_12 : 12 ≤ L[2]'h2_len := by
          have hlt := hlt_L 1 2 h1_len h2_len (by decide); omega
        have hp2_p : (L[2]'h2_len).Prime :=
          Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h2_len))
        by_contra hlt13; have h12 : L[2]'h2_len = 12 := by omega
        rw [h12] at hp2_p; norm_num at hp2_p
    have hq2 : (13 : ℚ) ≤ (L[2]'h2_len : ℚ) := by exact_mod_cast hp2_13
    have hf2 : (L[2]'h2_len : ℚ) / ((L[2]'h2_len : ℚ) - 1) ≤ 13 / 12 := by
      rw [div_le_div_iff₀ (by linarith only [hq2]) (by norm_num)]; linarith only [hq2]
    have hX2_nn : (0 : ℚ) ≤ Xs 2 := by dsimp only [Xs]; positivity
    have hf2_nn : (0 : ℚ) ≤ (L[2]'h2_len : ℚ) / ((L[2]'h2_len : ℚ) - 1) :=
      div_nonneg (by linarith only [hq2]) (by linarith only [hq2])
    nlinarith only [hX2_le, hX2_nn, hf2, hf2_nn]
  have hex_J : ∃ j ≤ W.card, (3 / 2 : ℚ) < Xs j := ⟨W.card, le_rfl, by linarith only [hX_full]⟩
  classical
  set J := Nat.find hex_J
  have hJ_spec : J ≤ W.card ∧ (3 / 2 : ℚ) < Xs J := Nat.find_spec hex_J
  have hJ_le : J ≤ W.card := hJ_spec.1
  have hJ_gt : (3 / 2 : ℚ) < Xs J := hJ_spec.2
  have hJ_min : ∀ s < J, Xs s ≤ 3 / 2 := fun s hs => by
    have := Nat.find_min hex_J hs; push Not at this
    exact this (le_trans (le_of_lt hs) hJ_le)
  have hJ_ge4 : 4 ≤ J := by
    by_contra hlt4
    have hcases : J = 0 ∨ J = 1 ∨ J = 2 ∨ J = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [h] at hJ_gt; linarith only [hX0, hJ_gt]
    · rw [h] at hJ_gt; linarith only [hX1_le, hJ_gt]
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
      (2 : ℚ) ^ (2 ^ (s + 1) - 3) <
        ((L[s - 1]'(by have := lt_of_lt_of_le hsJ hJ_le; rw [hlen]; omega) - 1 : ℕ) : ℚ) ^ s := by
    intro s hs3 hsJ
    have hs_le : s ≤ W.card := le_trans (le_of_lt hsJ) hJ_le
    have hM_gt : (2 : ℚ) ^ (2 ^ (s + 1)) <
        ((2 * dens s : ℕ) : ℚ) ^ 2 / ((2 * dens s - nums s : ℕ) : ℚ) := by
      by_contra hle; exact h_none s (by omega) hs_le ⟨hlt_s s hsJ, not_lt.mp hle⟩
    have hgap_s : (1 / 2 : ℚ) * ((2 * ((1 : ℕ) : ℚ)) / ((2 : ℕ) : ℚ)) ≤
        (2 * ((2 * dens s - nums s : ℕ) : ℚ)) / ((2 * dens s : ℕ) : ℚ) := by
      have h1 := hJ_min s hsJ
      have hd_pos : (0 : ℚ) < (dens s : ℚ) := by
        exact_mod_cast Finset.prod_pos fun p hp => by
          have := (qpn_prime_odd_ge3 h_qpn (hVs_sub s hs_le hp)).2; omega
      have hXs_gap : 2 - Xs s = (2 * ((2 * dens s - nums s : ℕ) : ℚ)) / ((2 * dens s : ℕ) : ℚ) := by
        dsimp only [Xs]; rw [Nat.cast_sub (le_of_lt (hlt_s s hsJ))]
        push_cast; field_simp [ne_of_gt hd_pos]
      rw [← hXs_gap]; norm_num; linarith only [h1]
    have hprod_gt := prefixTake_q_pow_gt_of_M_gt (b0 := 2) (g0 := 1) (by decide) (by decide)
      (by have := hlt_s s hsJ; omega : 0 < 2 * dens s - nums s) (rfl : 2 * dens s = 2 * dens s)
      (by positivity : (0 : ℚ) < (2 : ℚ) ^ (2 ^ (s + 1))) hgap_s hM_gt
    have hdiv_eq : (1 / 2 : ℚ) * ((2 : ℚ) ^ (2 ^ (s + 1)) / (((2 : ℕ) : ℚ) ^ 2 / ((1 : ℕ) : ℚ))) =
        (2 : ℚ) ^ (2 ^ (s + 1) - 3) := by
      have h8 : 3 ≤ 2 ^ (s + 1) :=
        le_trans (by decide : 3 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [show (2 : ℚ) ^ (2 ^ (s + 1)) = (2 : ℚ) ^ 3 * (2 : ℚ) ^ (2 ^ (s + 1) - 3) by
        rw [← pow_add, Nat.add_sub_of_le h8]]
      norm_num; ring
    rw [hdiv_eq] at hprod_gt
    have hprod_le : ((dens s : ℕ) : ℚ) ≤ ((L[s - 1]'(by rw [hlen]; omega) - 1 : ℕ) : ℚ) ^ s := by
      exact_mod_cast prefixTake_prod_pred_le_pow W (by omega) hs_le
    exact lt_of_lt_of_le hprod_gt hprod_le
  have hq2_ge22 : 22 ≤ L[2]'h2_len := by
    have h3 := hq_pow_gt 3 le_rfl (by omega)
    have h20 : (20 : ℚ) ^ 3 < ((L[2]'h2_len - 1 : ℕ) : ℚ) ^ 3 := by
      have h1 : (20 : ℚ) ^ 3 < (2 : ℚ) ^ (2 ^ (3 + 1) - 3) := by norm_num
      exact lt_trans h1 h3
    have h20_lt : (20 : ℚ) < ((L[2]'h2_len - 1 : ℕ) : ℚ) := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _) hge 3) h20
    have hnat : 20 < L[2]'h2_len - 1 := by exact_mod_cast h20_lt
    omega
  have hsum_lt : ∑ i ∈ Finset.Ico 2 J, (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) < 7 / 72 := by
    have h2_le : (1 : ℚ) / ((L.getD 2 0 : ℕ) : ℚ) ≤ 1 / 22 := by
      rw [list_getD_eq_getElem L h2_len]
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq2_ge22)
    by_cases hJ4 : J = 4
    · have h3_len : 3 < L.length := by rw [hlen]; omega
      have hq3_ge23 : 23 ≤ L[3]'h3_len := by have := hlt_L 2 3 h2_len h3_len (by decide); omega
      have h3_le : (1 : ℚ) / ((L.getD 3 0 : ℕ) : ℚ) ≤ 1 / 23 := by
        rw [list_getD_eq_getElem L h3_len]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq3_ge23)
      rw [hJ4, show Finset.Ico 2 4 = {2, 3} by decide]
      simp only [Finset.sum_insert, Finset.mem_singleton, Finset.sum_singleton,
        Nat.reduceEqDiff, not_false_eq_true]
      linarith only [h2_le, h3_le]
    · have hJ5 : 5 ≤ J := by omega
      have h3_len : 3 < L.length := by rw [hlen]; omega
      have hJ1_len : J - 1 < L.length := by rw [hlen]; omega
      have hq3_gt128 : (128 : ℚ) < (L[3]'h3_len : ℚ) := by
        have h4 := hq_pow_gt 4 (by decide) (by omega)
        have h128 : (128 : ℚ) ^ 4 < ((L[3]'h3_len - 1 : ℕ) : ℚ) ^ 4 := by
          have h1 : (128 : ℚ) ^ 4 < (2 : ℚ) ^ (2 ^ (4 + 1) - 3) := by norm_num
          exact lt_trans h1 h4
        have h1 : (128 : ℚ) < ((L[3]'h3_len - 1 : ℕ) : ℚ) := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _) hge 4) h128
        exact lt_of_lt_of_le h1 (by exact_mod_cast Nat.sub_le _ 1)
      have hlast_le : (1 : ℚ) / ((L.getD (J - 1) 0 : ℕ) : ℚ) ≤ 1 / 128 := by
        rw [list_getD_eq_getElem L hJ1_len]
        have hle : L[3]'h3_len ≤ L[J - 1]'hJ1_len := by
          by_cases hJ5' : J - 1 = 3
          · omega
          · exact le_of_lt (hlt_L 3 (J - 1) h3_len hJ1_len (by omega))
        exact one_div_le_one_div_of_le (by norm_num) (le_of_lt (lt_of_lt_of_le hq3_gt128 (by exact_mod_cast hle)))
      have hsplit : Finset.Ico 2 J = insert 2 (insert (J - 1) (Finset.Ico 3 (J - 1))) := by
        ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
      have hmid_le : ∑ i ∈ Finset.Ico 3 (J - 1), (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) < 1 / 64 := by
        have hterm : ∀ i ∈ Finset.Ico 3 (J - 1),
            (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) ≤ (1 : ℚ) / (2 : ℚ) ^ (i + 4) := by
          intro i hi
          have hi3 := (Finset.mem_Ico.mp hi).1
          have hiJ := (Finset.mem_Ico.mp hi).2
          have hi_len : i < L.length := by rw [hlen]; omega
          have hs := hq_pow_gt (i + 1) (by omega) (by omega)
          have hexp := exp_entry_p5 (by omega : 4 ≤ i + 1)
          have hpow_le : ((2 : ℚ) ^ (i + 4)) ^ (i + 1) ≤ (2 : ℚ) ^ (2 ^ (i + 1 + 1) - 3) := by
            rw [← pow_mul]
            refine pow_le_pow_right₀ (by norm_num) ?_
            have : (i + 4) * (i + 1) = (i + 1) * (i + 1 + 3) := by ring
            rw [this]; exact hexp
          have hlt_pow : ((2 : ℚ) ^ (i + 4)) ^ (i + 1) < ((L[i]'hi_len - 1 : ℕ) : ℚ) ^ (i + 1) :=
            lt_of_le_of_lt hpow_le hs
          have hlt_lin : (2 : ℚ) ^ (i + 4) < (L[i]'hi_len : ℚ) := by
            have h1 : (2 : ℚ) ^ (i + 4) < ((L[i]'hi_len - 1 : ℕ) : ℚ) := by
              by_contra hge; push Not at hge
              exact not_lt_of_ge (pow_le_pow_left₀ (Nat.cast_nonneg _) hge (i + 1)) hlt_pow
            exact lt_of_lt_of_le h1 (by exact_mod_cast Nat.sub_le _ 1)
          rw [list_getD_eq_getElem L hi_len]
          exact le_of_lt (one_div_lt_one_div_of_lt (by positivity) hlt_lin)
        have hgeom : ∑ i ∈ Finset.Ico 3 (J - 1), (1 : ℚ) / (2 : ℚ) ^ (i + 4) =
            (1 / 64 : ℚ) * ∑ k ∈ Finset.range (J - 4), (1 : ℚ) / (2 : ℚ) ^ (k + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun i _ => i - 3) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
          · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; dsimp only at hab; omega
          · intro k hk; refine ⟨k + 3, ?_, by dsimp only; omega⟩
            simp only [Finset.mem_range] at hk; simp only [Finset.mem_Ico]; omega
          · intro i hi
            have hi3 := (Finset.mem_Ico.mp hi).1
            rw [show i + 4 = 6 + (i - 3 + 1) by omega, pow_add]; norm_num; ring
        have h1 := Finset.sum_le_sum hterm
        have h2 := sum_inv_pow_two_lt (J - 4)
        linarith only [h1, hgeom, h2]
      linarith only [h2_le, hlast_le, hmid_le]
  have hrat := prefixTake_X_ratio h_qpn (U := ∅) (V := ∅) (Finset.empty_subset _)
    (Finset.empty_subset _) (a := 2) (b := J) (by omega) (by simpa [W] using hJ_le)
  simp only [Finset.prod_empty, hsig1, one_mul, Finset.empty_union, Finset.sdiff_empty] at hrat
  change 1 - ∑ i ∈ Finset.Ico 2 J, (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) ≤ Xs 2 / Xs J at hrat
  have hX2_div_XJ : Xs 2 / Xs J < 65 / 72 := by
    rw [div_lt_div_iff₀ (by linarith only [hJ_gt]) (by norm_num)]; nlinarith only [hX2_le, hJ_gt]
  linarith only [hrat, hsum_lt, hX2_div_XJ]

/-- **Entry Recovery Theorem (`t = 0 → t ≥ 2`)**:
    For any quasiperfect `N` with `k = N.primeFactors.card ≥ 3`, there exists
    `V ⊆ N.primeFactors` with `2 ≤ V.card`, `X(∅, V) < 2`, and `M(∅, V) ≤ 2 ^ (2 ^ (V.card + 1))`. -/
lemma nielsen_entry_recover {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hk3 : 3 ≤ N.primeFactors.card) :
    ∃ V ⊆ N.primeFactors, 2 ≤ V.card ∧
      (∏ p ∈ V, p < 2 * ∏ p ∈ V, (p - 1)) ∧
      ((2 * ∏ p ∈ V, (p - 1) : ℕ) : ℚ) ^ 2 /
        ((2 * ∏ p ∈ V, (p - 1) - ∏ p ∈ V, p : ℕ) : ℚ) ≤ (2 : ℚ) ^ (2 ^ (V.card + 1)) := by
  set W := N.primeFactors
  set L := W.sort (· ≤ ·)
  have hlen : L.length = W.card := Finset.length_sort (· ≤ ·)
  have h0_len : 0 < L.length := by rw [hlen]; omega
  have h1_len : 1 < L.length := by rw [hlen]; omega
  set p0 := L[0]'h0_len
  set p1 := L[1]'h1_len
  have hp0_mem : p0 ∈ N.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_len)
  have hp1_mem : p1 ∈ N.primeFactors := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1_len)
  obtain ⟨⟨k0, hk0⟩, hp0_ge3⟩ := qpn_prime_odd_ge3 h_qpn hp0_mem
  obtain ⟨⟨k1, hk1⟩, hp1_ge3⟩ := qpn_prime_odd_ge3 h_qpn hp1_mem
  have hp0_lt_p1 : p0 < p1 := by
    have hle := List.pairwise_iff_getElem.mp (Finset.pairwise_sort W (· ≤ ·)) 0 1 h0_len h1_len (by decide)
    have hne : p0 ≠ p1 := fun h =>
      absurd ((List.Nodup.getElem_inj_iff (Finset.sort_nodup W (· ≤ ·))).mp h) (by decide)
    change p0 ≤ p1 at hle; omega
  have hp0_prime : p0.Prime := Nat.prime_of_mem_primeFactors hp0_mem
  have hp1_prime : p1.Prime := Nat.prime_of_mem_primeFactors hp1_mem
  by_cases hp0_eq3 : p0 = 3
  · by_cases hp1_le13 : p1 ≤ 13
    · refine ⟨{3, p1}, ?_, ?_, ?_, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp0_eq3 ▸ hp0_mem
        · exact hp1_mem
      · rw [Finset.card_pair (by omega : (3 : ℕ) ≠ p1)]
      · have hne : (3 : ℕ) ≠ p1 := by omega
        rw [Finset.prod_pair hne, Finset.prod_pair hne]; omega
      · have hne : (3 : ℕ) ≠ p1 := by omega
        rw [Finset.card_pair hne, Finset.prod_pair hne, Finset.prod_pair hne]
        have hcases : p1 = 5 ∨ p1 = 7 ∨ p1 = 11 ∨ p1 = 13 := by
          have : p1 = 5 ∨ p1 = 7 ∨ p1 = 9 ∨ p1 = 11 ∨ p1 = 13 := by omega
          rcases this with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · rw [h] at hp1_prime; norm_num at hp1_prime
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        rcases hcases with h | h | h | h <;> rw [h] <;> norm_num
    · have hp1_17 : 17 ≤ p1 := by
        by_contra hlt17
        have : p1 = 15 := by omega
        rw [this] at hp1_prime; norm_num at hp1_prime
      obtain ⟨s, hs2, hs_le, hlt, hM⟩ := nielsen_entry_p3_ge17 h_qpn hk3 hp0_eq3 hp1_17
      exact ⟨prefixTake N.primeFactors s, prefixTake_subset _ hs_le,
        by rw [prefixTake_card _ hs_le]; exact hs2, hlt, by rw [prefixTake_card _ hs_le]; exact hM⟩
  · have hp0_5 : 5 ≤ p0 := by omega
    by_cases h5_small : p0 = 5 ∧ p1 ≤ 11
    · rcases h5_small with ⟨hp0_eq5, hp1_le11⟩
      refine ⟨{5, p1}, ?_, ?_, ?_, ?_⟩
      · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp0_eq5 ▸ hp0_mem
        · exact hp1_mem
      · rw [Finset.card_pair (by omega : (5 : ℕ) ≠ p1)]
      · have hne : (5 : ℕ) ≠ p1 := by omega
        rw [Finset.prod_pair hne, Finset.prod_pair hne]; omega
      · have hne : (5 : ℕ) ≠ p1 := by omega
        rw [Finset.card_pair hne, Finset.prod_pair hne, Finset.prod_pair hne]
        have hcases : p1 = 7 ∨ p1 = 11 := by
          have : p1 = 7 ∨ p1 = 9 ∨ p1 = 11 := by omega
          rcases this with h | h | h
          · exact Or.inl h
          · rw [h] at hp1_prime; norm_num at hp1_prime
          · exact Or.inr h
        rcases hcases with h | h <;> rw [h] <;> norm_num
    · have hcase : (5 = p0 ∧ 13 ≤ p1) ∨ 7 ≤ p0 := by
        by_cases h5 : p0 = 5
        · left; exact ⟨h5.symm, by omega⟩
        · right; omega
      obtain ⟨s, hs2, hs_le, hlt, hM⟩ := nielsen_entry_p5_large h_qpn hk3 hp0_5 hcase
      exact ⟨prefixTake N.primeFactors s, prefixTake_subset _ hs_le,
        by rw [prefixTake_card _ hs_le]; exact hs2, hlt, by rw [prefixTake_card _ hs_le]; exact hM⟩

end UALBF.QPN.UpperBoundByOmega
