import Quasiperfect.AbundancyBound.SubPartitionCoprime

/-!
# Static Suffix Euler Product Soundness
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-! ### Starvation Pruning -/

/-- The i-th odd prime (0-indexed: 3, 5, 7, 11, ...), defined as `Nat.nth Nat.Prime (i + 1)`. -/
noncomputable def oddPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 1)

/-- Exact mathematical static upper bound for the abundancy index of any odd integer
    with at most `k` distinct odd prime factors: `∏_{i < k} p_i / (p_i - 1)`,
    where `p_0 < p_1 < ...` are the odd primes `3, 5, 7, 11, ...`. -/
noncomputable def static_suffix_bound (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1))

/-- Offset-indexed static upper bound for the abundancy index of any odd integer
    whose prime factors are all at least `oddPrime offset` and has at most `k`
    distinct prime factors: `∏_{i < k} p_{offset + i} / (p_{offset + i} - 1)`. -/
noncomputable def static_suffix_bound_from (offset k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1))

lemma oddPrime_prime (i : ℕ) : (oddPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (i + 1)

lemma oddPrime_strictMono : StrictMono oddPrime := by
  intro a b hab
  exact Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.add_lt_add_right hab 1)

lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have h0 : Nat.Prime (Nat.nth Nat.Prime 0) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime 0
  have hle : Nat.nth Nat.Prime 0 ≤ 2 := by
    have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime 2) = 2 := Nat.nth_count Nat.prime_two
    have hcount : Nat.count Nat.Prime 2 = 0 := by decide
    rw [hcount] at hc
    exact le_of_eq hc
  exact le_antisymm hle h0.two_le

lemma oddPrime_ge_three (i : ℕ) : 3 ≤ oddPrime i := by
  have hgt : Nat.nth Nat.Prime 0 < oddPrime i :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_pos i)
  rw [nth_prime_zero] at hgt
  omega

lemma euler_factor_ge_one {p : ℕ} (hp : p.Prime) :
    (1 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma euler_factor_pos {p : ℕ} (hp : p.Prime) :
    (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  exact div_pos (by linarith) (by linarith)

export NumberTheory.EulerProduct (abundancy_index_le_euler_prod)

/-- Every quasiperfect number `N` satisfies strict Euler-product abundancy:
    `2 < ∏ p ∈ N.primeFactors, p / (p - 1)`. -/
theorem qpn_two_lt_euler_prod {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (2 : ℚ) < ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
  have h_inv_pos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hN_pos
  calc (2 : ℚ)
      < 2 + 1 / (N : ℚ) := by linarith
    _ = abundancy_index N := (qpn_abundancy_target h_qpn).symm
    _ ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
        abundancy_index_le_euler_prod h_qpn.1

/-- For any strictly increasing list `ps` of odd primes, the `i`-th element is at least
    the `i`-th odd prime `oddPrime i`. -/
lemma oddPrime_le_getElem_of_strictly_sorted (ps : List ℕ)
    (h_sorted : ps.Pairwise (· < ·))
    (h_prime : ∀ p ∈ ps, p.Prime)
    (h_ge3 : ∀ p ∈ ps, 3 ≤ p) :
    ∀ i (hi : i < ps.length), oddPrime i ≤ ps[i] := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h_mem : ps[0] ∈ ps := List.getElem_mem hi
    have h3 : 3 ≤ ps[0] := h_ge3 _ h_mem
    have h_odd0 : oddPrime 0 = 3 := by
      unfold oddPrime
      have hcount : Nat.count Nat.Prime 3 = 1 := by
        decide
      have hc := Nat.nth_count (show Nat.Prime 3 by decide)
      rw [hcount] at hc
      exact hc
    omega
  | succ j ih =>
    intro hi
    have hj : j < ps.length := Nat.lt_of_succ_lt hi
    have h_prev : oddPrime j ≤ ps[j] := ih hj
    have h_lt : ps[j] < ps[j + 1] := List.pairwise_iff_getElem.mp h_sorted j (j + 1) hj hi (Nat.lt_succ_self j)
    have h_gt : Nat.nth Nat.Prime (j + 1) < ps[j + 1] := lt_of_le_of_lt h_prev h_lt
    have h_p : (ps[j + 1]).Prime := h_prime _ (List.getElem_mem hi)
    have h_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime ps[j + 1]) = ps[j + 1] :=
      Nat.nth_count h_p
    rw [← h_eq] at h_gt
    have h_idx_lt : j + 1 < Nat.count Nat.Prime ps[j + 1] :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime).lt_iff_lt.mp h_gt
    have h_idx_le : j + 2 ≤ Nat.count Nat.Prime ps[j + 1] := h_idx_lt
    unfold oddPrime
    calc Nat.nth Nat.Prime (j + 1 + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime ps[j + 1]) :=
          (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone h_idx_le
      _ = ps[j + 1] := h_eq

/-- Soundness of the static suffix abundancy bound:
    for every positive odd integer `N_R` with at most `k` distinct odd prime factors,
    `abundancy_index N_R ≤ static_suffix_bound k`. -/
theorem static_suffix_bound_sound (N_R : ℕ) (k : ℕ)
    (h_pos : N_R > 0)
    (h_odd : Odd N_R)
    (h_card : N_R.primeFactors.card ≤ k) :
    abundancy_index N_R ≤ static_suffix_bound k := by
  let ps := N_R.primeFactors.sort (· ≤ ·)
  have h_len : ps.length = N_R.primeFactors.card := Finset.length_sort (· ≤ ·)
  have h_nodup : ps.Nodup := Finset.sort_nodup N_R.primeFactors (· ≤ ·)
  have h_le_sorted : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort N_R.primeFactors (· ≤ ·)
  have h_lt_sorted : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at h_le_sorted ⊢
    intro i j hi hj hij
    have hle := h_le_sorted i j hi hj hij
    have hne : ps[i] ≠ ps[j] := by
      intro heq
      have hfin : (⟨i, hi⟩ : Fin ps.length) = ⟨j, hj⟩ :=
        List.nodup_iff_injective_getElem.mp h_nodup heq
      have : i = j := congrArg Fin.val hfin
      omega
    omega
  have h_prime_ps : ∀ p ∈ ps, p.Prime := by
    intro p hp
    have hp_mem : p ∈ N_R.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact (Nat.mem_primeFactors.mp hp_mem).1
  have h_ge3_ps : ∀ p ∈ ps, 3 ≤ p := by
    intro p hp
    have hp_mem : p ∈ N_R.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_dvd := (Nat.mem_primeFactors.mp hp_mem).2.1
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      rcases h_odd with ⟨m, hm⟩
      rcases hp_dvd with ⟨q, hq⟩
      omega
    have := hp_prime.two_le
    omega
  have h_dom := oddPrime_le_getElem_of_strictly_sorted ps h_lt_sorted h_prime_ps h_ge3_ps
  -- Rewrite Finset product as product over Finset.range ps.length via bijection i ↦ ps[i]
  have h_prod_eq : ∏ p ∈ N_R.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
      ∏ i ∈ Finset.range ps.length,
        ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) := by
    symm
    refine Finset.prod_bij (fun i hi => ps[i]'(Finset.mem_range.mp hi)) ?_ ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (Finset.mem_range.mp hi))
    · intro i hi j hj hij
      have hfin : (⟨i, Finset.mem_range.mp hi⟩ : Fin ps.length) =
          ⟨j, Finset.mem_range.mp hj⟩ :=
        List.nodup_iff_injective_getElem.mp h_nodup hij
      exact congrArg Fin.val hfin
    · intro p hp
      have hp_ps : p ∈ ps := (Finset.mem_sort (· ≤ ·)).mpr hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp_ps
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
  -- Each factor ps[i] / (ps[i] - 1) ≤ oddPrime i / (oddPrime i - 1)
  have h_le_len : ∏ i ∈ Finset.range ps.length,
        ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) ≤
      ∏ i ∈ Finset.range ps.length,
        ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := by
    apply Finset.prod_le_prod
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
      exact le_of_lt (euler_factor_pos (h_prime_ps _ (List.getElem_mem hi')))
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
      have h_op3 : (1 : ℚ) < (oddPrime i : ℚ) := by
        have := oddPrime_ge_three i
        exact_mod_cast (show 1 < oddPrime i by omega)
      have h_le : (oddPrime i : ℚ) ≤ (ps[i] : ℚ) := by exact_mod_cast h_dom i hi'
      exact div_pred_antitone h_op3 h_le
  -- Extend product from Finset.range ps.length to Finset.range k since extra factors ≥ 1
  have h_sub : Finset.range ps.length ⊆ Finset.range k := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  have h_ext : ∏ i ∈ Finset.range ps.length, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) ≤
      ∏ i ∈ Finset.range k, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := by
    have h_split := (Finset.prod_sdiff h_sub
      (f := fun i => (oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1))).symm
    have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ i ∈ Finset.range k \ Finset.range ps.length,
        ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := by
      have h1 : (1 : ℚ) = ∏ _i ∈ Finset.range k \ Finset.range ps.length, (1 : ℚ) :=
        Finset.prod_const_one.symm
      conv_lhs => rw [h1]
      apply Finset.prod_le_prod
      · intro _ _; norm_num
      · intro i _; exact euler_factor_ge_one (oddPrime_prime i)
    have h_pos_prod : (0 : ℚ) ≤ ∏ i ∈ Finset.range ps.length,
        ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro i _
      exact le_of_lt (euler_factor_pos (oddPrime_prime i))
    calc ∏ i ∈ Finset.range ps.length, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1))
        = 1 * ∏ i ∈ Finset.range ps.length, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := by ring
      _ ≤ (∏ i ∈ Finset.range k \ Finset.range ps.length,
            ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1))) *
          ∏ i ∈ Finset.range ps.length, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right h_sdiff_ge1 h_pos_prod
      _ = ∏ i ∈ Finset.range k, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := h_split.symm
  unfold static_suffix_bound
  calc abundancy_index N_R
      ≤ ∏ p ∈ N_R.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := abundancy_index_le_euler_prod h_pos
    _ = ∏ i ∈ Finset.range ps.length,
          ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) := h_prod_eq
    _ ≤ ∏ i ∈ Finset.range ps.length,
          ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := h_le_len
    _ ≤ ∏ i ∈ Finset.range k, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := h_ext

/-- For any strictly increasing list `ps` of primes all at least `oddPrime offset`,
    the `i`-th element is at least `oddPrime (offset + i)`. -/
lemma oddPrime_from_le_getElem_of_strictly_sorted (offset : ℕ) (ps : List ℕ)
    (h_sorted : ps.Pairwise (· < ·))
    (h_prime : ∀ p ∈ ps, p.Prime)
    (h_ge_offset : ∀ p ∈ ps, oddPrime offset ≤ p) :
    ∀ i (hi : i < ps.length), oddPrime (offset + i) ≤ ps[i] := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h_mem : ps[0] ∈ ps := List.getElem_mem hi
    simpa using h_ge_offset _ h_mem
  | succ j ih =>
    intro hi
    have hj : j < ps.length := Nat.lt_of_succ_lt hi
    have h_prev : oddPrime (offset + j) ≤ ps[j] := ih hj
    have h_lt : ps[j] < ps[j + 1] :=
      List.pairwise_iff_getElem.mp h_sorted j (j + 1) hj hi (Nat.lt_succ_self j)
    have h_gt : Nat.nth Nat.Prime (offset + j + 1) < ps[j + 1] := lt_of_le_of_lt h_prev h_lt
    have h_p : (ps[j + 1]).Prime := h_prime _ (List.getElem_mem hi)
    have h_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime ps[j + 1]) = ps[j + 1] :=
      Nat.nth_count h_p
    rw [← h_eq] at h_gt
    have h_idx_lt : offset + j + 1 < Nat.count Nat.Prime ps[j + 1] :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime).lt_iff_lt.mp h_gt
    have h_idx_le : offset + (j + 1) + 1 ≤ Nat.count Nat.Prime ps[j + 1] := by omega
    unfold oddPrime
    calc Nat.nth Nat.Prime (offset + (j + 1) + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime ps[j + 1]) :=
          (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone h_idx_le
      _ = ps[j + 1] := h_eq

/-- Soundness of the offset-indexed static suffix abundancy bound:
    for every positive odd integer `N_R` whose prime factors are all at least `oddPrime offset`
    and with at most `k` distinct prime factors, `abundancy_index N_R ≤ static_suffix_bound_from offset k`. -/
theorem static_suffix_bound_from_sound (N_R offset k : ℕ)
    (h_pos : N_R > 0)
    (_h_odd : Odd N_R)
    (h_ge : ∀ q ∈ N_R.primeFactors, oddPrime offset ≤ q)
    (h_card : N_R.primeFactors.card ≤ k) :
    abundancy_index N_R ≤ static_suffix_bound_from offset k := by
  let ps := N_R.primeFactors.sort (· ≤ ·)
  have h_len : ps.length = N_R.primeFactors.card := Finset.length_sort (· ≤ ·)
  have h_nodup : ps.Nodup := Finset.sort_nodup N_R.primeFactors (· ≤ ·)
  have h_le_sorted : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort N_R.primeFactors (· ≤ ·)
  have h_lt_sorted : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at h_le_sorted ⊢
    intro i j hi hj hij
    have hle := h_le_sorted i j hi hj hij
    have hne : ps[i] ≠ ps[j] := by
      intro heq
      have hfin : (⟨i, hi⟩ : Fin ps.length) = ⟨j, hj⟩ :=
        List.nodup_iff_injective_getElem.mp h_nodup heq
      have : i = j := congrArg Fin.val hfin
      omega
    omega
  have h_prime_ps : ∀ p ∈ ps, p.Prime := by
    intro p hp
    have hp_mem : p ∈ N_R.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact (Nat.mem_primeFactors.mp hp_mem).1
  have h_ge_ps : ∀ p ∈ ps, oddPrime offset ≤ p := by
    intro p hp
    have hp_mem : p ∈ N_R.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact h_ge p hp_mem
  have h_dom :=
    oddPrime_from_le_getElem_of_strictly_sorted offset ps h_lt_sorted h_prime_ps h_ge_ps
  have h_prod_eq : ∏ p ∈ N_R.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
      ∏ i ∈ Finset.range ps.length,
        ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) := by
    symm
    refine Finset.prod_bij (fun i hi => ps[i]'(Finset.mem_range.mp hi)) ?_ ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (Finset.mem_range.mp hi))
    · intro i hi j hj hij
      have hfin : (⟨i, Finset.mem_range.mp hi⟩ : Fin ps.length) =
          ⟨j, Finset.mem_range.mp hj⟩ :=
        List.nodup_iff_injective_getElem.mp h_nodup hij
      exact congrArg Fin.val hfin
    · intro p hp
      have hp_ps : p ∈ ps := (Finset.mem_sort (· ≤ ·)).mpr hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp_ps
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
  have h_le_len : ∏ i ∈ Finset.range ps.length,
        ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) ≤
      ∏ i ∈ Finset.range ps.length,
        ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := by
    apply Finset.prod_le_prod
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
      exact le_of_lt (euler_factor_pos (h_prime_ps _ (List.getElem_mem hi')))
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
      have h_op3 : (1 : ℚ) < (oddPrime (offset + i) : ℚ) := by
        have := oddPrime_ge_three (offset + i)
        exact_mod_cast (show 1 < oddPrime (offset + i) by omega)
      have h_le : (oddPrime (offset + i) : ℚ) ≤ (ps[i] : ℚ) := by exact_mod_cast h_dom i hi'
      exact div_pred_antitone h_op3 h_le
  have h_sub : Finset.range ps.length ⊆ Finset.range k := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  have h_ext : ∏ i ∈ Finset.range ps.length,
        ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) ≤
      ∏ i ∈ Finset.range k,
        ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := by
    have h_split := (Finset.prod_sdiff h_sub
      (f := fun i => (oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1))).symm
    have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ i ∈ Finset.range k \ Finset.range ps.length,
        ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := by
      have h1 : (1 : ℚ) = ∏ _i ∈ Finset.range k \ Finset.range ps.length, (1 : ℚ) :=
        Finset.prod_const_one.symm
      conv_lhs => rw [h1]
      apply Finset.prod_le_prod
      · intro _ _; norm_num
      · intro i _; exact euler_factor_ge_one (oddPrime_prime (offset + i))
    have h_pos_prod : (0 : ℚ) ≤ ∏ i ∈ Finset.range ps.length,
        ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro i _
      exact le_of_lt (euler_factor_pos (oddPrime_prime (offset + i)))
    calc ∏ i ∈ Finset.range ps.length,
            ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1))
        = 1 * ∏ i ∈ Finset.range ps.length,
            ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := by ring
      _ ≤ (∏ i ∈ Finset.range k \ Finset.range ps.length,
            ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1))) *
          ∏ i ∈ Finset.range ps.length,
            ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right h_sdiff_ge1 h_pos_prod
      _ = ∏ i ∈ Finset.range k,
            ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := h_split.symm
  unfold static_suffix_bound_from
  calc abundancy_index N_R
      ≤ ∏ p ∈ N_R.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := abundancy_index_le_euler_prod h_pos
    _ = ∏ i ∈ Finset.range ps.length,
          ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) := h_prod_eq
    _ ≤ ∏ i ∈ Finset.range ps.length,
          ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := h_le_len
    _ ≤ ∏ i ∈ Finset.range k,
          ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := h_ext


end UALBF.QPN.AbundancyBound
