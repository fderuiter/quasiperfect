import Quasiperfect.UpperBoundByOmega.NielsenEntry

/-!
# Uniform All-`k` Nielsen Bound (`N < 2 ^ (4 ^ k)`)

Proves `qpn_nielsen_all_k`: for every quasiperfect number `N` with `k = N.primeFactors.card ≥ 1`,
`N < 2 ^ (4 ^ k)`.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

/-- Exponent identity `((2 : ℚ) ^ (2 ^ (t + 1))) ^ (2 ^ (phi - 1)) = (2 : ℚ) ^ (4 ^ k)`
    whenever `phi + t = 2 * k` and `1 ≤ phi`. -/
private lemma pow_two_lt_eq_four_pow {k t phi : ℕ} (hphi : 1 ≤ phi) (hsum : phi + t = 2 * k) :
    ((2 : ℚ) ^ (2 ^ (t + 1))) ^ (2 ^ (phi - 1)) = (2 : ℚ) ^ (4 ^ k) := by
  rw [← pow_mul, ← pow_add, show t + 1 + (phi - 1) = 2 * k by omega]
  rw [show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]]

/-- Exponent identity `((2 : ℚ) ^ (2 ^ t)) ^ (2 ^ phi) = (2 : ℚ) ^ (4 ^ k)`
    whenever `phi + t = 2 * k`. -/
private lemma pow_two_gt_eq_four_pow {k t phi : ℕ} (hsum : phi + t = 2 * k) :
    ((2 : ℚ) ^ (2 ^ t)) ^ (2 ^ phi) = (2 : ℚ) ^ (4 ^ k) := by
  rw [← pow_mul, ← pow_add, show t + phi = 2 * k by omega]
  rw [show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]]

set_option maxHeartbeats 800000 in
/-- Core all-`k` Nielsen strong induction on `phi = 2 * W.card + V.card` for `t = 2 * U.card + V.card ≥ 2`. -/
private lemma qpn_nielsen_all_k_aux {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∀ phi (U V : Finset ℕ),
      U ⊆ N.primeFactors → V ⊆ N.primeFactors → Disjoint U V →
      2 * (N.primeFactors \ (U ∪ V)).card + V.card = phi →
      1 ≤ (N.primeFactors \ (U ∪ V)).card + V.card →
      2 ≤ 2 * U.card + V.card →
      (let A := ∏ p ∈ U, p ^ N.factorization p
       let num := sigma A * ∏ p ∈ V, p
       let den := A * ∏ p ∈ V, (p - 1)
       let t := 2 * U.card + V.card
       (num < 2 * den ∧ ((2 * den : ℕ) : ℚ) ^ 2 / ((2 * den - num : ℕ) : ℚ) ≤ (2 : ℚ) ^ (2 ^ (t + 1))) ∨
       (2 * den < num ∧ (num : ℚ) ≤ (2 : ℚ) ^ (2 ^ t))) →
      (N : ℚ) < (2 : ℚ) ^ (4 ^ N.primeFactors.card) := by
  intro phi
  induction phi using Nat.strong_induction_on with
  | h phi ih =>
    intro U V hU hV hdisj hphi hwv ht2 hbudget
    set W := N.primeFactors \ (U ∪ V)
    set w := W.card
    set v := V.card
    set t := 2 * U.card + V.card
    set A := ∏ p ∈ U, p ^ N.factorization p
    set num := sigma A * ∏ p ∈ V, p
    set den := A * ∏ p ∈ V, (p - 1)
    set b := 2 * den
    have hUV_sub : U ∪ V ⊆ N.primeFactors := Finset.union_subset hU hV
    have hcard_sum : w + v + U.card = N.primeFactors.card := by
      have h1 : w + (U ∪ V).card = N.primeFactors.card := Finset.card_sdiff_add_card_eq_card hUV_sub
      have h2 : (U ∪ V).card = U.card + v := Finset.card_union_of_disjoint hdisj
      omega
    have hsum_2k : phi + t = 2 * N.primeFactors.card := by omega
    have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
    have hden_pos : 0 < den := Nat.mul_pos hA_pos (Finset.prod_pos fun p hp => by
      have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega)
    have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) (Finset.prod_pos fun p hp => by
      have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega)
    -- Base case: `w + v = 1`
    by_cases hbase : w + v = 1
    · have hbase_bound := qpn_uv_base h_qpn (by decide : 1 ≤ 1) hU hV hdisj hbase
      rcases hbudget with ⟨hlt, hM⟩ | ⟨hgt, hnum_le⟩
      · have h1 := hbase_bound.1 hlt
        simp only [Nat.cast_one, one_mul] at h1
        have hpow : (((b : ℕ) : ℚ) ^ 2 / ((b - num : ℕ) : ℚ)) ^ (2 ^ (2 * w + v - 1)) ≤
            ((2 : ℚ) ^ (2 ^ (t + 1))) ^ (2 ^ (phi - 1)) := by
          rw [hphi]; exact pow_le_pow_left₀ (by positivity) hM _
        rw [pow_two_lt_eq_four_pow (by omega) hsum_2k] at hpow
        exact lt_of_lt_of_le h1 hpow
      · have h1 := hbase_bound.2 hgt
        simp only [Nat.cast_one, one_mul] at h1
        have hpow : (num : ℚ) ^ (2 ^ (2 * w + v)) ≤ ((2 : ℚ) ^ (2 ^ t)) ^ (2 ^ phi) := by
          rw [hphi]; exact pow_le_pow_left₀ (by positivity) hnum_le _
        rw [pow_two_gt_eq_four_pow hsum_2k] at hpow
        exact lt_of_lt_of_le h1 hpow
    -- Inductive step: `w + v ≥ 2`
    have hwv2 : 2 ≤ w + v := by omega
    rcases hbudget with ⟨hlt, hM⟩ | ⟨hgt, hnum_le⟩
    · -- Case 1: `X < 2` (`num < b`)
      have hw_pos : 1 ≤ w := by
        by_contra hw0
        have hw_eq0 : w = 0 := by omega
        have hgt_uv : 2 * den < num := two_den_lt_num_of_W_empty h_qpn hU hV hdisj hw_eq0
        omega
      set L := W.sort (· ≤ ·)
      have hlen : L.length = w := Finset.length_sort (· ≤ ·)
      have h0_len : 0 < L.length := by rw [hlen]; omega
      set p := L[0]'h0_len
      have hp_mem_W : p ∈ W := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_len)
      have hp_mem_N : p ∈ N.primeFactors := Finset.sdiff_subset hp_mem_W
      have hp_not_UV : p ∉ U ∪ V := (Finset.mem_sdiff.mp hp_mem_W).2
      have hp_not_U : p ∉ U := fun h => hp_not_UV (Finset.mem_union_left V h)
      have hp_not_V : p ∉ V := fun h => hp_not_UV (Finset.mem_union_right U h)
      have hp3 : 3 ≤ p := (qpn_prime_odd_ge3 h_qpn hp_mem_N).2
      set V' := insert p V
      have hV' : V' ⊆ N.primeFactors := Finset.insert_subset hp_mem_N hV
      have hdisj' : Disjoint U V' := Finset.disjoint_insert_right.mpr ⟨hp_not_U, hdisj⟩
      have hW'_eq : N.primeFactors \ (U ∪ V') = W.erase p := by
        ext x; simp only [W, V', Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
          Finset.mem_erase]; tauto
      have hw'_card : (N.primeFactors \ (U ∪ V')).card = w - 1 := by
        rw [hW'_eq, Finset.card_erase_of_mem hp_mem_W]
      have hv'_card : V'.card = v + 1 := Finset.card_insert_of_notMem hp_not_V
      have hnum'_eq : sigma A * ∏ q ∈ V', q = num * p := by
        dsimp only [V', num]; rw [Finset.prod_insert hp_not_V]; ring
      have hden'_eq : A * ∏ q ∈ V', (q - 1) = den * (p - 1) := by
        dsimp only [V', den]; rw [Finset.prod_insert hp_not_V]; ring
      have hne' : sigma A * ∏ q ∈ V', q ≠ 2 * (A * ∏ q ∈ V', (q - 1)) := by
        have hodd : Odd (sigma A * ∏ q ∈ V', q) :=
          Odd.mul (unitary_split_props h_qpn hU).2.2.2.2.1 (odd_prod_of_mem h_qpn hV')
        obtain ⟨k, hk⟩ := hodd; omega
      rcases lt_or_gt_of_ne hne' with hlt' | hgt'
      · -- Subcase 1a: `X' < 2`
        set g := b - num
        set g' := 2 * (den * (p - 1)) - num * p
        have hg_pos : 1 ≤ g := by omega
        have hg'_pos : 1 ≤ g' := by rw [hnum'_eq, hden'_eq] at hlt'; omega
        have hgp_eq : g * (p - 1) = num + g' := by
          have hlt0 : num < 2 * den := hlt
          have hlt1 : num * p < 2 * (den * (p - 1)) := by rwa [hnum'_eq, hden'_eq] at hlt'
          dsimp only [g, g', b]
          zify [le_of_lt hlt0, le_of_lt hlt1, (by omega : 1 ≤ p)]; ring
        by_cases hg'_le : g' ≤ num ^ 2
        · -- Subcase 1a-good: `g' ≤ num^2`, direct squaring!
          have hb_ge : num + 1 ≤ b := by omega
          have hgap_step : (num + g') ^ 2 ≤ g' * b ^ 2 := by
            simpa only [one_mul] using
              sylvester_gap_step_le (C := 1) (w := 1) hnum_pos hb_ge hg'_pos le_rfl (Or.inl hg'_le)
          have hM'_le_sq : ((2 * (den * (p - 1)) : ℕ) : ℚ) ^ 2 / ((g' : ℕ) : ℚ) ≤
              (((b : ℕ) : ℚ) ^ 2 / ((g : ℕ) : ℚ)) ^ 2 := by
            have hg_q : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg_pos
            have hg'_q : (0 : ℚ) < (g' : ℚ) := by exact_mod_cast hg'_pos
            have hstep_q : ((num + g' : ℕ) : ℚ) ^ 2 ≤ (g' : ℚ) * (b : ℚ) ^ 2 := by
              exact_mod_cast hgap_step
            have hgb' : (g : ℚ) * ((2 * (den * (p - 1)) : ℕ) : ℚ) = (b : ℚ) * ((num + g' : ℕ) : ℚ) := by
              have : g * (2 * (den * (p - 1))) = b * (num + g') := by rw [← hgp_eq]; dsimp only [b]; ring
              exact_mod_cast this
            rw [div_pow, div_le_div_iff₀ hg'_q (pow_pos hg_q 2)]
            have h1 : ((2 * (den * (p - 1)) : ℕ) : ℚ) ^ 2 * (g : ℚ) ^ 2 =
                ((g : ℚ) * ((2 * (den * (p - 1)) : ℕ) : ℚ)) ^ 2 := by ring
            rw [h1, hgb', mul_pow]
            have h2 : (b : ℚ) ^ 2 * ((num + g' : ℕ) : ℚ) ^ 2 ≤ (b : ℚ) ^ 2 * ((g' : ℚ) * (b : ℚ) ^ 2) :=
              mul_le_mul_of_nonneg_left hstep_q (sq_nonneg _)
            linarith only [h2]
          have hM'_le : ((2 * (A * ∏ q ∈ V', (q - 1)) : ℕ) : ℚ) ^ 2 /
              ((2 * (A * ∏ q ∈ V', (q - 1)) - sigma A * ∏ q ∈ V', q : ℕ) : ℚ) ≤
              (2 : ℚ) ^ (2 ^ (2 * U.card + V'.card + 1)) := by
            rw [hnum'_eq, hden'_eq]
            have hsq : (((b : ℕ) : ℚ) ^ 2 / ((g : ℕ) : ℚ)) ^ 2 ≤ ((2 : ℚ) ^ (2 ^ (t + 1))) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hM 2
            have hexp : 2 ^ (t + 1) * 2 = 2 ^ (2 * U.card + V'.card + 1) := by
              rw [hv'_card, show 2 * U.card + (v + 1) + 1 = (t + 1) + 1 by omega]
              exact (pow_succ 2 (t + 1)).symm
            rw [← pow_mul, hexp] at hsq
            exact le_trans hM'_le_sq hsq
          exact ih (phi - 1) (by omega) U V' hU hV' hdisj' (by omega) (by omega) (by omega)
            (Or.inl ⟨hlt', hM'_le⟩)
        · -- Subcase 1a-bad: `g' > num^2`, call `nielsen_t_ge_two_recover`!
          have hg1_gt : num ^ 2 < g * (p - 1) - num := by omega
          obtain ⟨s, hs1, hs_le, hlt_s, hM_s⟩ :=
            nielsen_t_ge_two_recover h_qpn hU hV hdisj ht2 hw_pos hlt hM hg1_gt
          have hs_le' : s ≤ w := hs_le
          set Vs := V ∪ prefixTake W s
          have hVs_sub : Vs ⊆ N.primeFactors := Finset.union_subset hV (Subset.trans (prefixTake_subset W hs_le) Finset.sdiff_subset)
          have hdisj_UVs : Disjoint U Vs :=
            Finset.disjoint_union_right.mpr ⟨hdisj, Disjoint.mono_right (prefixTake_subset W hs_le)
              (Disjoint.mono_left Finset.subset_union_left disjoint_sdiff)⟩
          have hdisj_V_pref : Disjoint V (prefixTake W s) :=
            Disjoint.mono_right (prefixTake_subset W hs_le)
              (Disjoint.mono_left Finset.subset_union_right disjoint_sdiff)
          have hVs_card : Vs.card = v + s := by
            rw [Finset.card_union_of_disjoint hdisj_V_pref, prefixTake_card W hs_le]
          have hWs_eq : N.primeFactors \ (U ∪ Vs) = W \ prefixTake W s := by
            ext x; simp only [W, Vs, Finset.mem_sdiff, Finset.mem_union]; tauto
          have hWs_card : (N.primeFactors \ (U ∪ Vs)).card = w - s := by
            rw [hWs_eq, Finset.card_sdiff_of_subset (prefixTake_subset W hs_le), prefixTake_card W hs_le]
          exact ih (phi - s) (by omega) U Vs hU hVs_sub hdisj_UVs (by omega) (by omega) (by omega)
            (Or.inl ⟨hlt_s, by rwa [show 2 * U.card + Vs.card + 1 = t + s + 1 by omega]⟩)
      · -- Subcase 1b: `X' > 2`
        have hstep := uv_subcase1b_step (C := 1) hlt (by omega) (rfl : b - num = b - num)
          (rfl : num * p = num * p) (by rw [hnum'_eq, hden'_eq] at hgt'; change 2 * den * (p - 1) < num * p; linarith)
        simp only [Nat.cast_one, one_mul] at hstep
        have hnum'_le : ((sigma A * ∏ q ∈ V', q : ℕ) : ℚ) ≤ (2 : ℚ) ^ (2 ^ (2 * U.card + V'.card)) := by
          rw [hnum'_eq, hv'_card]
          exact le_trans hstep (by simpa [t, show 2 * U.card + (v + 1) = 2 * U.card + v + 1 by omega] using hM)
        exact ih (phi - 1) (by omega) U V' hU hV' hdisj' (by omega) (by omega) (by omega)
          (Or.inr ⟨hgt', hnum'_le⟩)
    · -- Case 2: `X > 2` (`b < num`), extract `q ∈ V` from `V` to `U`
      have hv_pos : 1 ≤ v := by
        by_contra hv0
        have hV_emp : V = ∅ := Finset.card_eq_zero.mp (by omega)
        have hlt_emp : sigma A < 2 * A := num_lt_two_den_of_V_empty h_qpn hU
          (by rw [← Finset.union_empty U, ← hV_emp]; change 1 ≤ w; omega)
        rw [hV_emp] at hgt; simp only [Finset.prod_empty, mul_one] at hgt
        omega
      obtain ⟨q, hq_mem_V, hpow_lt⟩ := uv_extract_gt h_qpn hU hV hdisj hv_pos hgt
      set U' := insert q U
      set V' := V.erase q
      have hq_mem_N : q ∈ N.primeFactors := hV hq_mem_V
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem_N
      have hq_not_U : q ∉ U := Finset.disjoint_right.mp hdisj hq_mem_V
      have hU' : U' ⊆ N.primeFactors := Finset.insert_subset hq_mem_N hU
      have hV' : V' ⊆ N.primeFactors := Subset.trans (Finset.erase_subset q V) hV
      have hdisj' : Disjoint U' V' :=
        Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase q V,
          Disjoint.mono_right (Finset.erase_subset q V) hdisj⟩
      have hUV'_eq : U' ∪ V' = U ∪ V := by
        ext x; simp only [U', V', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hxq : x = q
        · subst hxq; simp [hq_mem_V]
        · simp [hxq]
      have hW'_card : (N.primeFactors \ (U' ∪ V')).card = w := by rw [hUV'_eq]
      have hU'_card : U'.card = U.card + 1 := Finset.card_insert_of_notMem hq_not_U
      have hV'_card : V'.card = v - 1 := Finset.card_erase_of_mem hq_mem_V
      set A' := ∏ p ∈ U', p ^ N.factorization p
      set num' := sigma A' * ∏ p ∈ V', p
      set den' := A' * ∏ p ∈ V', (p - 1)
      have hA'_eq : A' = q ^ N.factorization q * A := Finset.prod_insert hq_not_U
      have hcop_Aq : Nat.Coprime (q ^ N.factorization q) A := by
        refine Nat.Coprime.pow_left _ (Nat.Coprime.prod_right fun r hr =>
          Nat.Coprime.pow_right _ ?_)
        have hr_p : r.Prime := Nat.prime_of_mem_primeFactors (hU hr)
        have hne : q ≠ r := fun h => hq_not_U (h ▸ hr)
        exact (Nat.coprime_primes hq_prime hr_p).mpr hne
      have hsigA'_eq : sigma A' = sigma (q ^ N.factorization q) * sigma A := by
        rw [hA'_eq]; unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop_Aq
      have hQ_eq : ∏ p ∈ V, p = q * ∏ p ∈ V', p := (Finset.mul_prod_erase V _ hq_mem_V).symm
      have hpred_eq : ∏ p ∈ V, (p - 1) = (q - 1) * ∏ p ∈ V', (p - 1) :=
        (Finset.mul_prod_erase V _ hq_mem_V).symm
      have hnum'_le_sq : num' ≤ num ^ 2 := by
        have hgeom := pred_mul_sigma_prime_pow_add_one hq_prime (N.factorization q)
        have hsig_lt : (q - 1) * sigma (q ^ N.factorization q) < q * q ^ N.factorization q := by
          rw [pow_succ'] at hgeom; omega
        have hmul_lt : q * (q - 1) * (2 * num') < q * (q - 1) * num ^ 2 := by
          have h1 : q * (q - 1) * (2 * num') =
              2 * num * ((q - 1) * sigma (q ^ N.factorization q)) := by
            dsimp only [num', num]; rw [hsigA'_eq, hQ_eq]; ring
          rw [h1]
          calc 2 * num * ((q - 1) * sigma (q ^ N.factorization q))
              < 2 * num * (q * q ^ N.factorization q) := Nat.mul_lt_mul_of_pos_left hsig_lt (by omega)
            _ = q * num * (2 * q ^ N.factorization q) := by ring
            _ < q * num * (num * (q - 1)) :=
                Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.mul_pos hq_prime.pos hnum_pos)
            _ = q * (q - 1) * num ^ 2 := by ring
        have := Nat.lt_of_mul_lt_mul_left hmul_lt; omega
      have hb'_lt_sq : 2 * den' < num ^ 2 := by
        have hrel : (q - 1) * den' = q ^ N.factorization q * den := by
          dsimp only [den', den]; rw [hA'_eq, hpred_eq]; ring
        have h2den'_lt : 2 * den' < num * den := by
          have hmul : (q - 1) * (2 * den') < (q - 1) * (num * den) := by
            calc (q - 1) * (2 * den') = 2 * ((q - 1) * den') := by ring
              _ = (2 * q ^ N.factorization q) * den := by rw [hrel]; ring
              _ < (num * (q - 1)) * den := Nat.mul_lt_mul_of_pos_right hpow_lt hden_pos
              _ = (q - 1) * (num * den) := by ring
          exact Nat.lt_of_mul_lt_mul_left hmul
        calc 2 * den' < num * den := h2den'_lt
          _ ≤ num * (2 * den) := Nat.mul_le_mul_left num (by omega)
          _ < num * num := Nat.mul_lt_mul_of_pos_left hgt hnum_pos
          _ = num ^ 2 := by ring
      have hne' : num' ≠ 2 * den' := by
        have hodd : Odd num' :=
          Odd.mul (unitary_split_props h_qpn hU').2.2.2.2.1 (odd_prod_of_mem h_qpn hV')
        obtain ⟨k, hk⟩ := hodd; omega
      rcases lt_or_gt_of_ne hne' with hlt' | hgt'
      · -- Subcase 2b: `X' < 2`
        have hg'_pos : 1 ≤ 2 * den' - num' := by omega
        have hstep := uv_subcase2b_step (C := 1) le_rfl hg'_pos hb'_lt_sq
        simp only [Nat.cast_one, one_mul] at hstep
        have hM'_le : ((2 * den' : ℕ) : ℚ) ^ 2 / ((2 * den' - num' : ℕ) : ℚ) ≤
            (2 : ℚ) ^ (2 ^ (2 * U'.card + V'.card + 1)) := by
          have hpow4 : (num : ℚ) ^ 4 ≤ ((2 : ℚ) ^ (2 ^ t)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hnum_le 4
          have hexp : 2 ^ t * 4 = 2 ^ (2 * U'.card + V'.card + 1) := by
            rw [hU'_card, hV'_card, show 2 * (U.card + 1) + (v - 1) + 1 = t + 2 by omega]
            exact (pow_add 2 t 2).symm
          rw [← pow_mul, hexp] at hpow4
          exact le_trans hstep hpow4
        exact ih (phi - 1) (by omega) U' V' hU' hV' hdisj' (by omega) (by omega) (by omega)
          (Or.inl ⟨hlt', hM'_le⟩)
      · -- Subcase 2a: `X' > 2`
        have hstep := uv_subcase2a_step (C := 1) le_rfl hnum'_le_sq
        simp only [Nat.cast_one, one_mul] at hstep
        have hnum'_le : (num' : ℚ) ≤ (2 : ℚ) ^ (2 ^ (2 * U'.card + V'.card)) := by
          have hpow2 : (num : ℚ) ^ 2 ≤ ((2 : ℚ) ^ (2 ^ t)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hnum_le 2
          have hexp : 2 ^ t * 2 = 2 ^ (2 * U'.card + V'.card) := by
            rw [hU'_card, hV'_card, show 2 * (U.card + 1) + (v - 1) = t + 1 by omega]
            exact (pow_succ 2 t).symm
          rw [← pow_mul, hexp] at hpow2
          exact le_trans hstep hpow2
        exact ih (phi - 1) (by omega) U' V' hU' hV' hdisj' (by omega) (by omega) (by omega)
          (Or.inr ⟨hgt', hnum'_le⟩)

/-- **Uniform All-`k` Nielsen Upper Bound**:
    Every quasiperfect number `N` with `k = N.primeFactors.card ≥ 1` satisfies `N < 2 ^ (4 ^ k)`. -/
theorem qpn_nielsen_all_k {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hk1 : 1 ≤ N.primeFactors.card) : N < 2 ^ (4 ^ N.primeFactors.card) := by
  have hsig1 : sigma 1 = 1 := by decide
  have hq : (N : ℚ) < (2 : ℚ) ^ (4 ^ N.primeFactors.card) := by
    by_cases hk1_eq : N.primeFactors.card = 1
    · have hbase := qpn_prefix_base_case h_qpn (S := ∅) (Finset.empty_subset _) (by simpa using hk1_eq)
      simp only [Finset.prod_empty, hsig1] at hbase
      rw [hk1_eq]; norm_num at hbase ⊢; exact_mod_cast (by omega : N < 16)
    · by_cases hk2_eq : N.primeFactors.card = 2
      · have huv := qpn_uv_upper_bound h_qpn 1 le_rfl (2 * N.primeFactors.card) ∅ ∅
          (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
          (by simp) (by simp [hk2_eq]) (Or.inl (by simp [hk2_eq, hsig1]))
        have h1 := huv.1 (by simp [hsig1])
        simp only [Finset.prod_empty, hsig1, Finset.union_empty, Finset.sdiff_empty,
          Finset.card_empty, hk2_eq] at h1
        rw [hk2_eq]; norm_num at h1 ⊢; linarith only [h1]
      · have hk3 : 3 ≤ N.primeFactors.card := by omega
        obtain ⟨V, hV, hV2, hlt, hM⟩ := nielsen_entry_recover h_qpn hk3
        have hphi_pos : 1 ≤ (N.primeFactors \ (∅ ∪ V)).card + V.card := by omega
        exact qpn_nielsen_all_k_aux h_qpn
          (2 * (N.primeFactors \ (∅ ∪ V)).card + V.card) ∅ V
          (Finset.empty_subset _) hV (Finset.disjoint_empty_left _) rfl hphi_pos
          (by simpa using hV2)
          (Or.inl ⟨by simpa [hsig1] using hlt, by simpa [hsig1] using hM⟩)
  exact_mod_cast hq

end UALBF.QPN.UpperBoundByOmega
