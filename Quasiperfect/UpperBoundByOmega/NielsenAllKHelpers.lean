import Quasiperfect.UpperBoundByOmega.UVInduction

/-!
# Helpers for the Uniform All-`k` Nielsen Bound `N < 2 ^ (4 ^ k)`

Provides pure `ℕ`/`ℚ` exponent inequalities, sorted-prefix finset helpers
`prefixTake W s`, and the exact ratio/gap extraction lemmas used in
`NielsenRecover.lean` and `NielsenAllK.lean`.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct UALBF.Pure.DivisorSum
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

/-! ### Part 1: Pure Arithmetic & Geometric-Sum Helpers -/

lemma list_getD_eq_getElem (L : List ℕ) {i : ℕ} (hi : i < L.length) :
    L.getD i 0 = L[i]'hi := by
  simp [List.getD, List.getElem?_eq_getElem hi]

lemma sum_inv_pow_two_lt (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℚ) / (2 : ℚ) ^ (i + 1) < 1 := by
  have hclosed : ∑ i ∈ Finset.range n, (1 : ℚ) / (2 : ℚ) ^ (i + 1) =
      1 - 1 / (2 : ℚ) ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hclosed]
  have hpos : (0 : ℚ) < 1 / (2 : ℚ) ^ n := by positivity
  linarith

lemma exp_step_ge_three {B s : ℕ} (hB : 8 ≤ B) (hs : 3 ≤ s) :
    s * (B + s + 2) ≤ (2 ^ s - 1) * B - 1 := by
  induction s, hs using Nat.le_induction with
  | base => omega
  | succ k hk ih =>
    have h2k : k + 2 ≤ 2 ^ k := by
      clear ih hB
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ m hm ihm => rw [pow_succ]; omega
    have h2k_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    have h2k_B : B + 2 * k + 3 ≤ 2 ^ k * B := by
      have : (k + 2) * B ≤ 2 ^ k * B := Nat.mul_le_mul_right B h2k
      nlinarith
    have hpow : (2 ^ (k + 1) - 1) * B = (2 ^ k - 1) * B + 2 ^ k * B := by
      rw [pow_succ]
      have h1 : 2 ^ k * 2 - 1 = (2 ^ k - 1) + 2 ^ k := by omega
      rw [h1, Nat.add_mul]
    have hmul : (k + 1) * (B + (k + 1) + 2) = k * (B + k + 2) + (B + 2 * k + 3) := by ring
    have hpos : 1 ≤ (2 ^ k - 1) * B := by
      have : 1 ≤ 2 ^ k - 1 := by omega
      nlinarith
    omega

lemma num_ge_three_pow_t {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors) :
    3 ^ (2 * U.card + V.card) ≤
      sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p := by
  have hU_sig : 3 ^ (2 * U.card) ≤ sigma (∏ p ∈ U, p ^ N.factorization p) := by
    induction U using Finset.induction_on with
    | empty => simp [sigma]
    | @insert p U' hpU ih =>
      have hU'_sub : U' ⊆ N.primeFactors := Finset.Subset.trans (Finset.subset_insert p U') hU
      have hp_mem : p ∈ N.primeFactors := hU (Finset.mem_insert_self p U')
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp3 := (qpn_prime_odd_ge3 h_qpn hp_mem).2
      have hvp := qpn_factorization_ge_two h_qpn hp_mem
      have hcop : Nat.Coprime (p ^ N.factorization p) (∏ q ∈ U', q ^ N.factorization q) :=
        Nat.Coprime.prod_right fun q hq =>
          ((Nat.coprime_primes hp_prime (Nat.prime_of_mem_primeFactors (hU'_sub hq))).mpr
            (fun heq => hpU (heq ▸ hq))).pow _ _
      rw [Finset.prod_insert hpU, Finset.card_insert_of_notMem hpU]
      have hsig_mul : sigma (p ^ N.factorization p * ∏ q ∈ U', q ^ N.factorization q) =
          sigma (p ^ N.factorization p) * sigma (∏ q ∈ U', q ^ N.factorization q) := by
        unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop
      rw [hsig_mul]
      have hp_sig : 3 ^ 2 ≤ sigma (p ^ N.factorization p) := by
        calc 3 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
          _ ≤ p ^ N.factorization p := Nat.pow_le_pow_right hp_prime.pos hvp
          _ ≤ sigma (p ^ N.factorization p) := self_le_sigma (Nat.pow_pos hp_prime.pos)
      calc 3 ^ (2 * (U'.card + 1)) = 3 ^ 2 * 3 ^ (2 * U'.card) := by
            rw [← pow_add]; congr 1; omega
        _ ≤ sigma (p ^ N.factorization p) * sigma (∏ q ∈ U', q ^ N.factorization q) :=
            Nat.mul_le_mul hp_sig (ih hU'_sub)
  have hV_prod : 3 ^ V.card ≤ ∏ p ∈ V, p := by
    calc 3 ^ V.card = ∏ _p ∈ V, 3 := by simp
      _ ≤ ∏ p ∈ V, p := Finset.prod_le_prod' fun p hp => (qpn_prime_odd_ge3 h_qpn (hV hp)).2
  rw [pow_add]
  exact Nat.mul_le_mul hU_sig hV_prod

lemma den_le_num {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) :
    (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1) ≤
      sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p :=
  Nat.mul_le_mul (self_le_sigma (unitary_split_props h_qpn hU).2.2.1)
    (Finset.prod_le_prod' fun p _ => Nat.sub_le p 1)

/-! ### Part 2: Sorted-Prefix Finset Helpers -/

/-- The `s` smallest elements of `W` (with respect to `≤`). -/
def prefixTake (W : Finset ℕ) (s : ℕ) : Finset ℕ :=
  (Finset.range s).image fun i => (W.sort (· ≤ ·)).getD i 0

lemma prefixTake_zero (W : Finset ℕ) : prefixTake W 0 = ∅ := by
  simp [prefixTake]

lemma prefixTake_succ (W : Finset ℕ) {s : ℕ} (hs : s < W.card) :
    let L := W.sort (· ≤ ·)
    prefixTake W (s + 1) = insert (L[s]'(by rw [Finset.length_sort]; exact hs)) (prefixTake W s) ∧
      (L[s]'(by rw [Finset.length_sort]; exact hs)) ∉ prefixTake W s := by
  intro L
  have hlen : L.length = W.card := Finset.length_sort (· ≤ ·)
  have hs_len : s < L.length := by rw [hlen]; exact hs
  have hnodup : L.Nodup := Finset.sort_nodup W (· ≤ ·)
  have hget : L.getD s 0 = L[s]'hs_len := list_getD_eq_getElem L hs_len
  constructor
  · simp only [prefixTake, Finset.range_add_one, Finset.image_insert]
    rw [show (W.sort (· ≤ ·)).getD s 0 = L[s]'hs_len from hget]
  · intro hmem
    simp only [prefixTake, Finset.mem_image, Finset.mem_range] at hmem
    rcases hmem with ⟨i, hi, heq⟩
    have hi_len : i < L.length := by rw [hlen]; omega
    change L.getD i 0 = L[s]'hs_len at heq
    rw [list_getD_eq_getElem L hi_len] at heq
    have := (List.Nodup.getElem_inj_iff hnodup).mp heq
    omega

lemma prefixTake_subset (W : Finset ℕ) {s : ℕ} (hs : s ≤ W.card) :
    prefixTake W s ⊆ W := by
  intro x hx
  simp only [prefixTake, Finset.mem_image, Finset.mem_range] at hx
  rcases hx with ⟨i, hi, rfl⟩
  have hlen : (W.sort (· ≤ ·)).length = W.card := Finset.length_sort (· ≤ ·)
  have hi_len : i < (W.sort (· ≤ ·)).length := by rw [hlen]; omega
  rw [list_getD_eq_getElem _ hi_len]
  exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi_len)

lemma prefixTake_card (W : Finset ℕ) {s : ℕ} (hs : s ≤ W.card) :
    (prefixTake W s).card = s := by
  induction s with
  | zero => simp [prefixTake_zero]
  | succ k ih =>
    obtain ⟨heq, hnot⟩ := prefixTake_succ W (by omega : k < W.card)
    rw [heq, Finset.card_insert_of_notMem hnot, ih (by omega)]

lemma prefixTake_full (W : Finset ℕ) : prefixTake W W.card = W :=
  Finset.eq_of_subset_of_card_le (prefixTake_subset W le_rfl)
    (by rw [prefixTake_card W le_rfl])

lemma prefixTake_prod (W : Finset ℕ) (f : ℕ → ℕ) {s : ℕ} (hs : s ≤ W.card) :
    ∏ p ∈ prefixTake W s, f p =
      ∏ i ∈ Finset.range s, f ((W.sort (· ≤ ·)).getD i 0) := by
  induction s with
  | zero => simp [prefixTake_zero]
  | succ k ih =>
    obtain ⟨heq, hnot⟩ := prefixTake_succ W (by omega : k < W.card)
    have hlen : (W.sort (· ≤ ·)).length = W.card := Finset.length_sort (· ≤ ·)
    have hk_len : k < (W.sort (· ≤ ·)).length := by rw [hlen]; omega
    rw [heq, Finset.prod_insert hnot, Finset.prod_range_succ, ih (by omega),
      list_getD_eq_getElem _ hk_len, mul_comm]

lemma prefixTake_prod_pred_le_pow (W : Finset ℕ) {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ W.card) :
    ∏ p ∈ prefixTake W s, (p - 1) ≤
      ((W.sort (· ≤ ·))[s - 1]'(by rw [Finset.length_sort]; omega) - 1) ^ s := by
  rw [prefixTake_prod W (fun p => p - 1) hs]
  have hlen : (W.sort (· ≤ ·)).length = W.card := Finset.length_sort (· ≤ ·)
  have hpair := Finset.pairwise_sort W (· ≤ ·)
  calc ∏ i ∈ Finset.range s, ((W.sort (· ≤ ·)).getD i 0 - 1)
      ≤ ∏ _i ∈ Finset.range s, ((W.sort (· ≤ ·))[s - 1]'(by rw [hlen]; omega) - 1) := by
        refine Finset.prod_le_prod' fun i hi => ?_
        have hi_lt : i < s := Finset.mem_range.mp hi
        have hi_len : i < (W.sort (· ≤ ·)).length := by rw [hlen]; omega
        rw [list_getD_eq_getElem _ hi_len]
        by_cases heq : i = s - 1
        · subst heq; exact le_rfl
        · have hle := List.pairwise_iff_getElem.mp hpair i (s - 1) hi_len (by rw [hlen]; omega)
            (by omega)
          exact Nat.sub_le_sub_right hle 1
    _ = ((W.sort (· ≤ ·))[s - 1]'(by rw [hlen]; omega) - 1) ^ s := by simp

/-- One-step Euler-product relation `X (s + 1) = X s * (q_s / (q_s - 1))`. -/
lemma prefixTake_X_step {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (_hU : U ⊆ N.primeFactors)
    {s : ℕ} (hs : s < (N.primeFactors \ (U ∪ V)).card) :
    let W := N.primeFactors \ (U ∪ V)
    let L := W.sort (· ≤ ·)
    let A := ∏ p ∈ U, p ^ N.factorization p
    let X := fun r =>
      ((sigma A * ∏ p ∈ V ∪ prefixTake W r, p : ℕ) : ℚ) /
        ((A * ∏ p ∈ V ∪ prefixTake W r, (p - 1) : ℕ) : ℚ)
    let q := L[s]'(by rw [Finset.length_sort]; exact hs)
    X (s + 1) = X s * ((q : ℚ) / ((q : ℚ) - 1)) := by
  intro W L A X q
  have hW_sub : W ⊆ N.primeFactors := Finset.sdiff_subset
  have hlen : L.length = W.card := Finset.length_sort (· ≤ ·)
  have hs_len : s < L.length := by rw [hlen]; exact hs
  obtain ⟨heq, hnot_pref⟩ := prefixTake_succ W hs
  have hq_mem_W : q ∈ W := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hs_len)
  have hq_not_V : q ∉ V := fun h => (Finset.mem_sdiff.mp hq_mem_W).2 (Finset.mem_union_right U h)
  have hq_not_Vs : q ∉ V ∪ prefixTake W s := by
    rw [Finset.mem_union]; push Not; exact ⟨hq_not_V, hnot_pref⟩
  have hVs_succ : V ∪ prefixTake W (s + 1) = insert q (V ∪ prefixTake W s) := by
    rw [heq, Finset.union_insert]
  have hq3 : 3 ≤ q := (qpn_prime_odd_ge3 h_qpn (hW_sub hq_mem_W)).2
  dsimp only [X]
  rw [hVs_succ, Finset.prod_insert hq_not_Vs, Finset.prod_insert hq_not_Vs]
  simp only [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [div_mul_div_comm]
  congr 1 <;> ring

/-- Ratio lower bound `1 - ∑_{i ∈ [a, b)} (1 / q_i) ≤ X a / X b` for `a ≤ b ≤ W.card`. -/
lemma prefixTake_X_ratio {N : ℕ} (h_qpn : IsQuasiperfect N)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ (N.primeFactors \ (U ∪ V)).card) :
    let W := N.primeFactors \ (U ∪ V)
    let L := W.sort (· ≤ ·)
    let A := ∏ p ∈ U, p ^ N.factorization p
    let X := fun s =>
      ((sigma A * ∏ p ∈ V ∪ prefixTake W s, p : ℕ) : ℚ) /
        ((A * ∏ p ∈ V ∪ prefixTake W s, (p - 1) : ℕ) : ℚ)
    1 - ∑ i ∈ Finset.Ico a b, (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ) ≤ X a / X b := by
  intro W L A X
  have hW_sub : W ⊆ N.primeFactors := Finset.sdiff_subset
  have hlen : L.length = W.card := Finset.length_sort (· ≤ ·)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hV_pos : 0 < ∏ p ∈ V, p :=
    Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega
  have hV_pred : 0 < ∏ p ∈ V, (p - 1) :=
    Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega
  have hq3 : ∀ i < W.card, 3 ≤ L.getD i 0 := fun i hi => by
    have hi_len : i < L.length := by rw [hlen]; exact hi
    rw [list_getD_eq_getElem L hi_len]
    exact (qpn_prime_odd_ge3 h_qpn (hW_sub ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi_len)))).2
  have hX_eq : ∀ s ≤ W.card,
      X s = (((sigma A * ∏ p ∈ V, p : ℕ) : ℚ) / ((A * ∏ p ∈ V, (p - 1) : ℕ) : ℚ)) *
        ∏ i ∈ Finset.range s, (((L.getD i 0 : ℕ) : ℚ) / (((L.getD i 0 : ℕ) : ℚ) - 1)) := by
    intro s hs
    have hdisj_s : Disjoint V (prefixTake W s) :=
      Disjoint.mono_right (prefixTake_subset W hs)
        (Disjoint.mono_left Finset.subset_union_right disjoint_sdiff)
    dsimp only [X]
    rw [Finset.prod_union hdisj_s, Finset.prod_union hdisj_s,
      prefixTake_prod W (fun p => p) hs, prefixTake_prod W (fun p => p - 1) hs]
    rw [Finset.prod_div_distrib, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_prod, Nat.cast_prod]
    have hpred : ∏ i ∈ Finset.range s, (((L.getD i 0 : ℕ) : ℚ) - 1) =
        ∏ i ∈ Finset.range s, ((L.getD i 0 - 1 : ℕ) : ℚ) :=
      Finset.prod_congr rfl fun i hi => by
        have h3 := hq3 i (by have := Finset.mem_range.mp hi; omega)
        rw [Nat.cast_sub (by omega : 1 ≤ L.getD i 0), Nat.cast_one]
    rw [hpred]
    have h1 : (sigma A : ℚ) * ((∏ p ∈ V, (p : ℚ)) * ∏ i ∈ Finset.range s, (L.getD i 0 : ℚ)) =
        ((sigma A : ℚ) * ∏ p ∈ V, (p : ℚ)) * ∏ i ∈ Finset.range s, (L.getD i 0 : ℚ) := by ring
    have h2 : (A : ℚ) * ((∏ p ∈ V, ((p - 1 : ℕ) : ℚ)) *
        ∏ i ∈ Finset.range s, ((L.getD i 0 - 1 : ℕ) : ℚ)) =
        ((A : ℚ) * ∏ p ∈ V, ((p - 1 : ℕ) : ℚ)) *
        ∏ i ∈ Finset.range s, ((L.getD i 0 - 1 : ℕ) : ℚ) := by ring
    simp only [Nat.cast_mul, Nat.cast_prod]
    rw [h1, h2, mul_div_mul_comm]
  have hX0_pos : (0 : ℚ) < ((sigma A * ∏ p ∈ V, p : ℕ) : ℚ) / ((A * ∏ p ∈ V, (p - 1) : ℕ) : ℚ) :=
    div_pos (by exact_mod_cast Nat.mul_pos (one_le_sigma hA_pos) hV_pos)
      (by exact_mod_cast Nat.mul_pos hA_pos hV_pred)
  have hb' : b ≤ W.card := hb
  have hratio_eq : X a / X b =
      ∏ i ∈ Finset.Ico a b, (1 - (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ)) := by
    rw [hX_eq a (le_trans hab hb), hX_eq b hb, mul_div_mul_left _ _ (ne_of_gt hX0_pos)]
    have hsplit : ∏ i ∈ Finset.range b, (((L.getD i 0 : ℕ) : ℚ) / (((L.getD i 0 : ℕ) : ℚ) - 1)) =
        (∏ i ∈ Finset.range a, (((L.getD i 0 : ℕ) : ℚ) / (((L.getD i 0 : ℕ) : ℚ) - 1))) *
        ∏ i ∈ Finset.Ico a b, (((L.getD i 0 : ℕ) : ℚ) / (((L.getD i 0 : ℕ) : ℚ) - 1)) := by
      have hunion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdj : Disjoint (Finset.range a) (Finset.Ico a b) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
      rw [← hunion, Finset.prod_union hdj]
    rw [hsplit]
    have ha_pos : (0 : ℚ) < ∏ i ∈ Finset.range a,
        (((L.getD i 0 : ℕ) : ℚ) / (((L.getD i 0 : ℕ) : ℚ) - 1)) :=
      Finset.prod_pos fun i hi => by
        have h3 : (3 : ℚ) ≤ (L.getD i 0 : ℚ) := by
          exact_mod_cast hq3 i (by have := Finset.mem_range.mp hi; omega)
        exact div_pos (by linarith) (by linarith)
    rw [div_mul_eq_div_div, div_self (ne_of_gt ha_pos), one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have h3 : (3 : ℚ) ≤ (L.getD i 0 : ℚ) := by
      exact_mod_cast hq3 i (by have := (Finset.mem_Ico.mp hi).2; omega)
    field_simp [show (L.getD i 0 : ℚ) ≠ 0 by linarith, show (L.getD i 0 : ℚ) - 1 ≠ 0 by linarith]
  rw [hratio_eq]
  exact one_sub_sum_le_prod_one_sub_finset (Finset.Ico a b)
    (fun i => (1 : ℚ) / ((L.getD i 0 : ℕ) : ℚ)) fun i hi => by
      have h3 : (3 : ℚ) ≤ (L.getD i 0 : ℚ) := by
        exact_mod_cast hq3 i (by have := (Finset.mem_Ico.mp hi).2; omega)
      exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- Exact identity: when `X_s < 2`, `2 - X_s = 2 * b_s / M_s`, so if
    `2 - X_s ≥ c * (2 - X_0)` and `M_s > K`, then `c * (K / M_0) < q_prod`. -/
lemma prefixTake_q_pow_gt_of_M_gt {b0 g0 q_prod bs gs : ℕ} {c K : ℚ}
    (hb0 : 0 < b0) (hg0 : 0 < g0) (hgs : 0 < gs)
    (hbs_eq : bs = b0 * q_prod)
    (hK_pos : 0 < K)
    (hgap_ge : c * ((2 * (g0 : ℚ)) / (b0 : ℚ)) ≤ (2 * (gs : ℚ)) / (bs : ℚ))
    (hM_gt : K < ((bs : ℚ) ^ 2 / (gs : ℚ))) :
    c * (K / ((b0 : ℚ) ^ 2 / (g0 : ℚ))) < (q_prod : ℚ) := by
  have hb0_q : (0 : ℚ) < (b0 : ℚ) := by exact_mod_cast hb0
  have hg0_q : (0 : ℚ) < (g0 : ℚ) := by exact_mod_cast hg0
  have hgs_q : (0 : ℚ) < (gs : ℚ) := by exact_mod_cast hgs
  have hq_pos : 0 < q_prod := by
    by_contra h0
    have hq0 : q_prod = 0 := by omega
    rw [hq0, mul_zero] at hbs_eq
    have : (bs : ℚ) = 0 := by exact_mod_cast hbs_eq
    rw [this] at hM_gt; simp at hM_gt; linarith
  have hbs_q : (bs : ℚ) = (b0 : ℚ) * (q_prod : ℚ) := by exact_mod_cast hbs_eq
  have hbs_pos : (0 : ℚ) < (bs : ℚ) := by rw [hbs_q]; positivity
  have h1 : (2 * (gs : ℚ)) / (bs : ℚ) < 2 * (bs : ℚ) / K := by
    rw [div_lt_div_iff₀ hbs_pos hK_pos]
    have hM_mul : K * (gs : ℚ) < (bs : ℚ) ^ 2 := (lt_div_iff₀ hgs_q).mp hM_gt
    nlinarith
  have h2 : c * ((2 * (g0 : ℚ)) / (b0 : ℚ)) < 2 * (bs : ℚ) / K := lt_of_le_of_lt hgap_ge h1
  have hM0_pos : (0 : ℚ) < (b0 : ℚ) ^ 2 / (g0 : ℚ) := div_pos (pow_pos hb0_q 2) hg0_q
  rw [hbs_q] at h2
  have h3 : c * (2 * (g0 : ℚ)) * K < 2 * (b0 : ℚ) * (q_prod : ℚ) * (b0 : ℚ) := by
    have := (div_lt_div_iff₀ hb0_q hK_pos).mp (by
      calc (c * (2 * (g0 : ℚ))) / (b0 : ℚ) = c * ((2 * (g0 : ℚ)) / (b0 : ℚ)) := by ring
        _ < (2 * ((b0 : ℚ) * (q_prod : ℚ))) / K := h2)
    linarith
  have h4 : c * K < (q_prod : ℚ) * ((b0 : ℚ) ^ 2 / (g0 : ℚ)) := by
    rw [← mul_div_assoc, lt_div_iff₀ hg0_q]
    nlinarith
  rw [← mul_div_assoc, div_lt_iff₀ hM0_pos]
  linarith

end UALBF.QPN.UpperBoundByOmega
