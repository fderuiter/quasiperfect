import Quasiperfect.UpperBoundByOmega.UVHelpers

/-!
# Core Gap-Preserving `(U, V, W)` Nielsen–Sylvester Induction

Proves `qpn_uv_upper_bound`: for any disjoint `U, V ⊆ N.primeFactors` with
`W = N.primeFactors \ (U ∪ V)`, `w + v ≥ 1`, and scale `C ≥ 1` satisfying
`w ≤ num + 1 ∨ w ≤ C`, bounds `N` by the gap-preserving doubly exponential recurrence.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic NumberTheory.EulerProduct UALBF.Pure.DivisorSum
open UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity
open Finset

/-- Pure-arithmetic helper for Subcase 1a (`X < 2, X' < 2`) of the `(U, V, W)` induction. -/
lemma uv_subcase1a_step {C w num b g p b' g' : ℕ}
    (hC : 1 ≤ C) (hw_pos : 1 ≤ w) (hnum_pos : 0 < num) (hb_ge : num + 1 ≤ b)
    (hg_pos : 1 ≤ g) (hg'_pos : 1 ≤ g')
    (hscale : w ≤ num + 1 ∨ w ≤ C)
    (htail : g * (p - 1) < w * num)
    (hb'_eq : b' = b * (p - 1))
    (hgp_eq : g * (p - 1) = num + g') :
    (C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ)) ≤ ((C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ))) ^ 2 := by
  have hg'_lt_wnum : g' < w * num := by omega
  have hgap_step : (num + g') ^ 2 ≤ C * g' * b ^ 2 := by
    rcases hscale with hs | hs
    · have hg'_le : g' ≤ num ^ 2 := by
        have h1 : g' < (w - 1) * num := by
          have hw_eq : w = (w - 1) + 1 := by omega
          nlinarith
        have h2 : (w - 1) * num ≤ num * num := Nat.mul_le_mul_right num (by omega)
        nlinarith
      exact sylvester_gap_step_le (w := w) hnum_pos hb_ge hg'_pos hC (Or.inl hg'_le)
    · exact sylvester_gap_step_le hnum_pos hb_ge hg'_pos hC (Or.inr ⟨hw_pos, hs, hg'_lt_wnum⟩)
  have hg_q : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg_pos
  have hg'_q : (0 : ℚ) < (g' : ℚ) := by exact_mod_cast hg'_pos
  have hstep_q : ((num + g' : ℕ) : ℚ) ^ 2 ≤ (C : ℚ) * (g' : ℚ) * (b : ℚ) ^ 2 := by
    exact_mod_cast hgap_step
  have hb'_g : (g : ℚ) * (b' : ℚ) = (b : ℚ) * ((num + g' : ℕ) : ℚ) := by
    have : g * b' = b * (num + g') := by rw [hb'_eq, ← hgp_eq]; ring
    exact_mod_cast this
  rw [mul_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ hg'_q (pow_pos hg_q 2)]
  have h1 : (C : ℚ) * (b' : ℚ) ^ 2 * (g : ℚ) ^ 2 = (C : ℚ) * ((g : ℚ) * (b' : ℚ)) ^ 2 := by ring
  have h2 : (C : ℚ) * ((b : ℚ) * ((num + g' : ℕ) : ℚ)) ^ 2 =
      (C : ℚ) * (b : ℚ) ^ 2 * ((num + g' : ℕ) : ℚ) ^ 2 := by ring
  rw [h1, hb'_g, h2]
  have h3 : (C : ℚ) * (b : ℚ) ^ 2 * ((num + g' : ℕ) : ℚ) ^ 2 ≤
      (C : ℚ) * (b : ℚ) ^ 2 * ((C : ℚ) * (g' : ℚ) * (b : ℚ) ^ 2) :=
    mul_le_mul_of_nonneg_left hstep_q (by positivity)
  linarith

/-- Pure-arithmetic helper for Subcase 1b (`X < 2, X' > 2`) of the `(U, V, W)` induction. -/
lemma uv_subcase1b_step {C num b g p num' : ℕ}
    (hlt : num < b) (hp1 : 1 ≤ p) (hg_eq : g = b - num) (hnum'_eq : num' = num * p)
    (h1 : b * (p - 1) < num * p) :
    (C : ℚ) * (num' : ℚ) ≤ (C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ)) := by
  have hg_pos : 1 ≤ g := by omega
  have hgp_lt_b : g * p < b := by
    rw [hg_eq]
    zify [hp1, le_of_lt hlt] at h1 ⊢
    nlinarith
  have hg_num'_lt : g * num' < b ^ 2 := by
    rw [hnum'_eq]
    calc g * (num * p) = num * (g * p) := by ring
      _ < b * b := Nat.mul_lt_mul_of_lt_of_lt hlt hgp_lt_b
      _ = b ^ 2 := by ring
  have hg_q : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg_pos
  have hlt_q : (num' : ℚ) < (b : ℚ) ^ 2 / (g : ℚ) := by
    rw [lt_div_iff₀ hg_q]
    have : ((g * num' : ℕ) : ℚ) < ((b ^ 2 : ℕ) : ℚ) := by exact_mod_cast hg_num'_lt
    push_cast at this; linarith
  exact mul_le_mul_of_nonneg_left (le_of_lt hlt_q) (by positivity)

/-- Pure-arithmetic helper for Subcase 2b (`X > 2, X' < 2`) of the `(U, V, W)` induction. -/
lemma uv_subcase2b_step {C num b' g' : ℕ}
    (hC : 1 ≤ C) (hg'_pos : 1 ≤ g') (hb'_lt : b' < num ^ 2) :
    (C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ)) ≤ ((C : ℚ) * (num : ℚ)) ^ 4 := by
  have hC_q : (1 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC
  have hg'_q : (1 : ℚ) ≤ (g' : ℚ) := by exact_mod_cast hg'_pos
  have hb'_q : (b' : ℚ) < (num : ℚ) ^ 2 := by exact_mod_cast hb'_lt
  have h1 : (b' : ℚ) ^ 2 / (g' : ℚ) ≤ (b' : ℚ) ^ 2 := div_le_self (by positivity) hg'_q
  have h2 : (b' : ℚ) ^ 2 ≤ ((num : ℚ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (le_of_lt hb'_q) 2
  have h3 : (C : ℚ) ≤ (C : ℚ) ^ 4 := by
    calc (C : ℚ) = (C : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (C : ℚ) ^ 4 := pow_le_pow_right₀ hC_q (by decide)
  calc (C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ))
      ≤ (C : ℚ) * (b' : ℚ) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ ≤ (C : ℚ) * ((num : ℚ) ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (C : ℚ) * (num : ℚ) ^ 4 := by ring
    _ ≤ (C : ℚ) ^ 4 * (num : ℚ) ^ 4 := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = ((C : ℚ) * (num : ℚ)) ^ 4 := by ring

/-- Pure-arithmetic helper for Subcase 2a (`X > 2, X' > 2`) of the `(U, V, W)` induction. -/
lemma uv_subcase2a_step {C num num' : ℕ}
    (hC : 1 ≤ C) (hnum'_le : num' ≤ num ^ 2) :
    (C : ℚ) * (num' : ℚ) ≤ ((C : ℚ) * (num : ℚ)) ^ 2 := by
  have hC_q : (1 : ℚ) ≤ (C : ℚ) := by exact_mod_cast hC
  have h1 : (num' : ℚ) ≤ (num : ℚ) ^ 2 := by exact_mod_cast hnum'_le
  have h2 : (C : ℚ) ≤ (C : ℚ) ^ 2 := by nlinarith
  calc (C : ℚ) * (num' : ℚ)
      ≤ (C : ℚ) * (num : ℚ) ^ 2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg C)
    _ ≤ (C : ℚ) ^ 2 * (num : ℚ) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = ((C : ℚ) * (num : ℚ)) ^ 2 := by ring

/-- Statement of the gap-preserving `(U, V, W)` bound for a given `(U, V)` partition. -/
def uvBoundProp (N C : ℕ) (U V : Finset ℕ) : Prop :=
  (sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p <
      2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) →
    (N : ℚ) <
      ((C : ℚ) *
        (((2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) : ℕ) : ℚ) ^ 2 /
          ((2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) -
            sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ))) ^
        (2 ^ (2 * (N.primeFactors \ (U ∪ V)).card + V.card - 1))) ∧
  (2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) <
      sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p →
    (N : ℚ) <
      ((C : ℚ) * ((sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ)) ^
        (2 ^ (2 * (N.primeFactors \ (U ∪ V)).card + V.card)))

/-- Case 1 (`num < 2 * den`, moving `p = min(W)` from `W` to `V`) of the `(U, V, W)` induction. -/
private lemma qpn_uv_case1 {N C : ℕ} (h_qpn : IsQuasiperfect N) (hC : 1 ≤ C)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors) (hdisj : Disjoint U V)
    (hwv : 1 ≤ (N.primeFactors \ (U ∪ V)).card + V.card)
    (hscale : (N.primeFactors \ (U ∪ V)).card ≤
        sigma (∏ p ∈ U, p ^ N.factorization p) * (∏ p ∈ V, p) + 1 ∨
      (N.primeFactors \ (U ∪ V)).card ≤ C)
    (ih : ∀ m < 2 * (N.primeFactors \ (U ∪ V)).card + V.card,
      ∀ (U₁ V₁ : Finset ℕ),
        U₁ ⊆ N.primeFactors → V₁ ⊆ N.primeFactors → Disjoint U₁ V₁ →
        2 * (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card = m →
        1 ≤ (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card →
        ((N.primeFactors \ (U₁ ∪ V₁)).card ≤
            sigma (∏ p ∈ U₁, p ^ N.factorization p) * (∏ p ∈ V₁, p) + 1 ∨
          (N.primeFactors \ (U₁ ∪ V₁)).card ≤ C) →
        uvBoundProp N C U₁ V₁)
    (hlt : sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p <
      2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1))) :
    (N : ℚ) <
      ((C : ℚ) *
        (((2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) : ℕ) : ℚ) ^ 2 /
          ((2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) -
            sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ))) ^
        (2 ^ (2 * (N.primeFactors \ (U ∪ V)).card + V.card - 1)) := by
  set W := N.primeFactors \ (U ∪ V)
  set w := W.card
  set v := V.card
  set A := ∏ p ∈ U, p ^ N.factorization p
  set num := sigma A * ∏ p ∈ V, p
  set den := A * ∏ p ∈ V, (p - 1)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hoddSigA : Odd (sigma A) := (unitary_split_props h_qpn hU).2.2.2.2.1
  have hQ_pos : 0 < ∏ p ∈ V, p :=
    Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega
  have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) hQ_pos
  have hw_pos : 1 ≤ w := by
    by_contra h0
    have hcontra : 2 * den < num :=
      two_den_lt_num_of_W_empty h_qpn hU hV hdisj (by change w = 0; omega)
    omega
  set L := W.sort (· ≤ ·)
  have hL_len : L.length = w := Finset.length_sort (· ≤ ·)
  set p := L[0]'(by rw [hL_len]; omega)
  have hpW : p ∈ W := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by rw [hL_len]; omega))
  have hpN : p ∈ N.primeFactors := Finset.sdiff_subset hpW
  have hp3 : 3 ≤ p := (qpn_prime_odd_ge3 h_qpn hpN).2
  have hp_not_U : p ∉ U := fun h => (Finset.mem_sdiff.mp hpW).2 (Finset.mem_union_left V h)
  have hp_not_V : p ∉ V := fun h => (Finset.mem_sdiff.mp hpW).2 (Finset.mem_union_right U h)
  have htail_bound : (2 * den - num) * (p - 1) < w * num :=
    uv_tail_min_bound h_qpn hU hV hdisj hw_pos hlt
  set V' := insert p V
  have hV'_sub : V' ⊆ N.primeFactors := Finset.insert_subset hpN hV
  have hdisj' : Disjoint U V' := Finset.disjoint_insert_right.mpr ⟨hp_not_U, hdisj⟩
  have hW'_eq : N.primeFactors \ (U ∪ V') = W.erase p := by
    ext q; simp only [W, V', Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_erase]; tauto
  have hw' : (N.primeFactors \ (U ∪ V')).card = w - 1 := by
    rw [hW'_eq, Finset.card_erase_of_mem hpW]
  have hv' : V'.card = v + 1 := Finset.card_insert_of_notMem hp_not_V
  set num' := sigma A * ∏ q ∈ V', q
  set den' := A * ∏ q ∈ V', (q - 1)
  have hnum'_eq : num' = num * p := by
    dsimp only [num', num, V']; rw [Finset.prod_insert hp_not_V]; ring
  have hden'_eq : den' = den * (p - 1) := by
    dsimp only [den', den, V']; rw [Finset.prod_insert hp_not_V]; ring
  have hscale' : (N.primeFactors \ (U ∪ V')).card ≤ num' + 1 ∨
      (N.primeFactors \ (U ∪ V')).card ≤ C := by
    rcases hscale with hs | hs
    · left; have : num ≤ num' := by rw [hnum'_eq]; exact Nat.le_mul_of_pos_right num (by omega)
      omega
    · right; omega
  have hih := ih (2 * (N.primeFactors \ (U ∪ V')).card + V'.card) (by omega)
    U V' hU hV'_sub hdisj' rfl (by omega) hscale'
  have hnum'_odd : Odd num' := Odd.mul hoddSigA (odd_prod_of_mem h_qpn hV'_sub)
  have hne' : num' ≠ 2 * den' := by obtain ⟨k, hk⟩ := hnum'_odd; omega
  set b := 2 * den
  set g := 2 * den - num
  have hg_pos : 1 ≤ g := by omega
  have hb_ge : num + 1 ≤ b := by omega
  rcases lt_or_gt_of_ne hne' with hlt' | hgt'
  · have hN_lt := hih.1 hlt'
    set b' := 2 * den'
    set g' := 2 * den' - num'
    have hb'_eq : b' = b * (p - 1) := by dsimp only [b', b]; rw [hden'_eq]; ring
    have hg'_pos : 1 ≤ g' := by omega
    have hgp_eq : g * (p - 1) = num + g' := by
      have hp1 : 1 ≤ p := by omega
      have : b' = g' + num' := by omega
      have : b = g + num := by omega
      zify [hp1] at hb'_eq ⊢; nlinarith
    have hM'_le :
        (C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ)) ≤ ((C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ))) ^ 2 :=
      uv_subcase1a_step hC hw_pos hnum_pos hb_ge hg_pos hg'_pos hscale htail_bound hb'_eq hgp_eq
    have hexp_eq : 2 * (2 ^ (2 * (N.primeFactors \ (U ∪ V')).card + V'.card - 1)) =
        2 ^ (2 * w + v - 1) := by
      have : 2 * w + v - 1 = (2 * (N.primeFactors \ (U ∪ V')).card + V'.card - 1) + 1 := by omega
      rw [this, pow_succ']
    calc (N : ℚ)
        < ((C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ))) ^
            (2 ^ (2 * (N.primeFactors \ (U ∪ V')).card + V'.card - 1)) := hN_lt
      _ ≤ (((C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ))) ^ 2) ^
            (2 ^ (2 * (N.primeFactors \ (U ∪ V')).card + V'.card - 1)) :=
          pow_le_pow_left₀
            (mul_nonneg (Nat.cast_nonneg C) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
            hM'_le _
      _ = ((C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ))) ^ (2 ^ (2 * w + v - 1)) := by
          rw [← pow_mul, hexp_eq]
  · have hN_lt := hih.2 hgt'
    have h1 : b * (p - 1) < num * p := by
      rw [← hnum'_eq]; dsimp only [b]; rw [mul_assoc, ← hden'_eq]; exact hgt'
    have hK'_le : (C : ℚ) * (num' : ℚ) ≤ (C : ℚ) * ((b : ℚ) ^ 2 / (g : ℚ)) :=
      uv_subcase1b_step hlt (by omega) rfl hnum'_eq h1
    have hexp_eq : 2 * (N.primeFactors \ (U ∪ V')).card + V'.card = 2 * w + v - 1 := by omega
    rw [hexp_eq] at hN_lt
    exact lt_of_lt_of_le hN_lt
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg _)) hK'_le _)

/-- Case 2 (`2 * den < num`, moving a weighted-pigeonhole prime `p ∈ V` to `U`) of the `(U, V, W)` induction. -/
private lemma qpn_uv_case2 {N C : ℕ} (h_qpn : IsQuasiperfect N) (hC : 1 ≤ C)
    {U V : Finset ℕ} (hU : U ⊆ N.primeFactors) (hV : V ⊆ N.primeFactors) (hdisj : Disjoint U V)
    (hwv : 1 ≤ (N.primeFactors \ (U ∪ V)).card + V.card)
    (hwv1 : (N.primeFactors \ (U ∪ V)).card + V.card ≠ 1)
    (hscale : (N.primeFactors \ (U ∪ V)).card ≤
        sigma (∏ p ∈ U, p ^ N.factorization p) * (∏ p ∈ V, p) + 1 ∨
      (N.primeFactors \ (U ∪ V)).card ≤ C)
    (ih : ∀ m < 2 * (N.primeFactors \ (U ∪ V)).card + V.card,
      ∀ (U₁ V₁ : Finset ℕ),
        U₁ ⊆ N.primeFactors → V₁ ⊆ N.primeFactors → Disjoint U₁ V₁ →
        2 * (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card = m →
        1 ≤ (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card →
        ((N.primeFactors \ (U₁ ∪ V₁)).card ≤
            sigma (∏ p ∈ U₁, p ^ N.factorization p) * (∏ p ∈ V₁, p) + 1 ∨
          (N.primeFactors \ (U₁ ∪ V₁)).card ≤ C) →
        uvBoundProp N C U₁ V₁)
    (hgt : 2 * ((∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, (p - 1)) <
      sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p) :
    (N : ℚ) <
      ((C : ℚ) * ((sigma (∏ p ∈ U, p ^ N.factorization p) * ∏ p ∈ V, p : ℕ) : ℚ)) ^
        (2 ^ (2 * (N.primeFactors \ (U ∪ V)).card + V.card)) := by
  set W := N.primeFactors \ (U ∪ V)
  set w := W.card
  set v := V.card
  set A := ∏ p ∈ U, p ^ N.factorization p
  set num := sigma A * ∏ p ∈ V, p
  set den := A * ∏ p ∈ V, (p - 1)
  have hA_pos : 0 < A := (unitary_split_props h_qpn hU).2.2.1
  have hQ_pos : 0 < ∏ p ∈ V, p :=
    Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega
  have hnum_pos : 0 < num := Nat.mul_pos (one_le_sigma hA_pos) hQ_pos
  have hden_pos : 0 < den :=
    Nat.mul_pos hA_pos (Finset.prod_pos fun p hp => by have := (qpn_prime_odd_ge3 h_qpn (hV hp)).2; omega)
  have hv_pos : 1 ≤ v := by
    by_contra h0
    have hV_emp : V = ∅ := Finset.card_eq_zero.mp (by omega)
    have hden_eq_A : den = A := by dsimp only [den]; rw [hV_emp, Finset.prod_empty, mul_one]
    have hnum_eq_sig : num = sigma A := by dsimp only [num]; rw [hV_emp, Finset.prod_empty, mul_one]
    have hw_U : 1 ≤ (N.primeFactors \ U).card := by
      have hW_eq_U : W = N.primeFactors \ U := by dsimp only [W]; rw [hV_emp, Finset.union_empty]
      rw [← hW_eq_U]; change 1 ≤ w; omega
    have hcontra : sigma A < 2 * A := num_lt_two_den_of_V_empty h_qpn hU hw_U
    omega
  obtain ⟨p, hpV, hpow_lt⟩ := uv_extract_gt h_qpn hU hV hdisj hv_pos hgt
  have hpN : p ∈ N.primeFactors := hV hpV
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hpN
  have hp3 : 3 ≤ p := (qpn_prime_odd_ge3 h_qpn hpN).2
  have hp_not_U : p ∉ U := fun h => (Finset.disjoint_left.mp hdisj) h hpV
  set U' := insert p U
  set V' := V.erase p
  have hU'_sub : U' ⊆ N.primeFactors := Finset.insert_subset hpN hU
  have hV'_sub : V' ⊆ N.primeFactors := Finset.Subset.trans (Finset.erase_subset p V) hV
  have hdisj' : Disjoint U' V' :=
    Finset.disjoint_insert_left.mpr ⟨Finset.notMem_erase p V,
      Disjoint.mono_right (Finset.erase_subset p V) hdisj⟩
  have hUV'_eq : U' ∪ V' = U ∪ V := by
    ext q; simp only [U', V', Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases hqp : q = p
    · subst hqp; simp [hpV]
    · simp [hqp]
  have hw' : (N.primeFactors \ (U' ∪ V')).card = w := by rw [hUV'_eq]
  have hv' : V'.card = v - 1 := Finset.card_erase_of_mem hpV
  set A' := ∏ q ∈ U', q ^ N.factorization q
  set num' := sigma A' * ∏ q ∈ V', q
  set den' := A' * ∏ q ∈ V', (q - 1)
  have hA'_eq : A' = A * p ^ N.factorization p := by
    dsimp only [A', A, U']; rw [Finset.prod_insert hp_not_U, Nat.mul_comm]
  have hcop_Ap : Nat.Coprime A (p ^ N.factorization p) :=
    Nat.Coprime.prod_left fun q hq =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hU hq)) hp_prime).mpr
        (fun heq => hp_not_U (heq ▸ hq))).pow _ _
  have hsigA'_eq : sigma A' = sigma A * sigma (p ^ N.factorization p) := by
    rw [hA'_eq]; unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop_Ap
  have hQ_eq : ∏ q ∈ V, q = p * ∏ q ∈ V', q := (Finset.mul_prod_erase V _ hpV).symm
  have hpred_eq : ∏ q ∈ V, (q - 1) = (p - 1) * ∏ q ∈ V', (q - 1) :=
    (Finset.mul_prod_erase V _ hpV).symm
  have hnum_le_num' : num ≤ num' := by
    have hp_lt_sig : p ≤ sigma (p ^ N.factorization p) := by
      have hv2 := qpn_factorization_ge_two h_qpn hpN
      exact le_trans (by calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ N.factorization p := Nat.pow_le_pow_right hp_prime.pos (by omega))
        (self_le_sigma (Nat.pow_pos hp_prime.pos))
    calc num = sigma A * (p * ∏ q ∈ V', q) := by dsimp only [num]; rw [hQ_eq]
      _ ≤ sigma A * (sigma (p ^ N.factorization p) * ∏ q ∈ V', q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hp_lt_sig)
      _ = num' := by dsimp only [num']; rw [hsigA'_eq]; ring
  have hscale' : (N.primeFactors \ (U' ∪ V')).card ≤ num' + 1 ∨
      (N.primeFactors \ (U' ∪ V')).card ≤ C := by
    rcases hscale with hs | hs
    · left; omega
    · right; omega
  have hih := ih (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card) (by omega)
    U' V' hU'_sub hV'_sub hdisj' rfl (by omega) hscale'
  have h2num'_lt : 2 * num' < num ^ 2 := by
    have hgeom := pred_mul_sigma_prime_pow_add_one hp_prime (N.factorization p)
    have hsig_lt : (p - 1) * sigma (p ^ N.factorization p) < p * p ^ N.factorization p := by
      rw [pow_succ'] at hgeom; omega
    have hmul_lt : p * (p - 1) * (2 * num') < p * (p - 1) * num ^ 2 := by
      have h1 : p * (p - 1) * (2 * num') =
          2 * num * ((p - 1) * sigma (p ^ N.factorization p)) := by
        dsimp only [num', num]; rw [hsigA'_eq, hQ_eq]; ring
      rw [h1]
      calc 2 * num * ((p - 1) * sigma (p ^ N.factorization p))
          < 2 * num * (p * p ^ N.factorization p) := Nat.mul_lt_mul_of_pos_left hsig_lt (by omega)
        _ = p * num * (2 * p ^ N.factorization p) := by ring
        _ < p * num * (num * (p - 1)) :=
            Nat.mul_lt_mul_of_pos_left hpow_lt (Nat.mul_pos hp_prime.pos hnum_pos)
        _ = p * (p - 1) * num ^ 2 := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have h4den'_lt : 2 * (2 * den') < num ^ 2 := by
    have hrel : (p - 1) * den' = p ^ N.factorization p * den := by
      dsimp only [den', den]; rw [hA'_eq, hpred_eq]; ring
    have h2den'_lt : 2 * den' < num * den := by
      have hmul : (p - 1) * (2 * den') < (p - 1) * (num * den) := by
        calc (p - 1) * (2 * den') = 2 * ((p - 1) * den') := by ring
          _ = (2 * p ^ N.factorization p) * den := by rw [hrel]; ring
          _ < (num * (p - 1)) * den := Nat.mul_lt_mul_of_pos_right hpow_lt hden_pos
          _ = (p - 1) * (num * den) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    calc 2 * (2 * den') < 2 * (num * den) := Nat.mul_lt_mul_of_pos_left h2den'_lt (by decide)
      _ = num * (2 * den) := by ring
      _ < num * num := Nat.mul_lt_mul_of_pos_left hgt hnum_pos
      _ = num ^ 2 := by ring
  have hoddSigA' : Odd (sigma A') := (unitary_split_props h_qpn hU'_sub).2.2.2.2.1
  have hnum'_odd : Odd num' := Odd.mul hoddSigA' (odd_prod_of_mem h_qpn hV'_sub)
  have hne' : num' ≠ 2 * den' := by obtain ⟨k, hk⟩ := hnum'_odd; omega
  rcases lt_or_gt_of_ne hne' with hlt' | hgt'
  · have hN_lt := hih.1 hlt'
    set b' := 2 * den'
    set g' := 2 * den' - num'
    have hM'_le : (C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ)) ≤ ((C : ℚ) * (num : ℚ)) ^ 4 :=
      uv_subcase2b_step hC (by omega) (by omega)
    have hexp_eq : 4 * (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card - 1)) =
        2 ^ (2 * w + v) := by
      have h1 : 4 = 2 ^ 2 := by decide
      have h2 : 2 + (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card - 1) = 2 * w + v := by omega
      rw [h1, ← pow_add, h2]
    calc (N : ℚ)
        < ((C : ℚ) * ((b' : ℚ) ^ 2 / (g' : ℚ))) ^
            (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card - 1)) := hN_lt
      _ ≤ (((C : ℚ) * (num : ℚ)) ^ 4) ^
            (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card - 1)) :=
          pow_le_pow_left₀
            (mul_nonneg (Nat.cast_nonneg C) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
            hM'_le _
      _ = ((C : ℚ) * (num : ℚ)) ^ (2 ^ (2 * w + v)) := by rw [← pow_mul, hexp_eq]
  · have hN_lt := hih.2 hgt'
    have hnum'_le : (C : ℚ) * (num' : ℚ) ≤ ((C : ℚ) * (num : ℚ)) ^ 2 :=
      uv_subcase2a_step hC (by omega)
    have hexp_eq : 2 * (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card)) =
        2 ^ (2 * w + v) := by
      have : 2 * w + v = (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card) + 1 := by omega
      rw [this, pow_succ']
    calc (N : ℚ)
        < ((C : ℚ) * (num' : ℚ)) ^ (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card)) := hN_lt
      _ ≤ (((C : ℚ) * (num : ℚ)) ^ 2) ^
            (2 ^ (2 * (N.primeFactors \ (U' ∪ V')).card + V'.card)) :=
          pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg C) (Nat.cast_nonneg _)) hnum'_le _
      _ = ((C : ℚ) * (num : ℚ)) ^ (2 ^ (2 * w + v)) := by rw [← pow_mul, hexp_eq]

/-- **Gap-Preserving `(U, V, W)` Nielsen–Sylvester Induction**:
    for any disjoint `U, V ⊆ N.primeFactors` with `W = N.primeFactors \ (U ∪ V)`,
    `w = W.card`, `v = V.card`, `w + v ≥ 1`, and scale `C ≥ 1` satisfying either
    `w ≤ num + 1` (sharp `C = 1` regime) or `w ≤ C` (general regime):
    - when `num < 2 * den`, `(N : ℚ) < (C * ((2 * den)^2 / (2 * den - num))) ^ (2 ^ (2 * w + v - 1))`;
    - when `2 * den < num`, `(N : ℚ) < (C * num) ^ (2 ^ (2 * w + v))`. -/
theorem qpn_uv_upper_bound {N : ℕ} (h_qpn : IsQuasiperfect N) (C : ℕ) (hC : 1 ≤ C) :
    ∀ (phi : ℕ) (U V : Finset ℕ),
      U ⊆ N.primeFactors → V ⊆ N.primeFactors → Disjoint U V →
      2 * (N.primeFactors \ (U ∪ V)).card + V.card = phi →
      1 ≤ (N.primeFactors \ (U ∪ V)).card + V.card →
      ((N.primeFactors \ (U ∪ V)).card ≤
          sigma (∏ p ∈ U, p ^ N.factorization p) * (∏ p ∈ V, p) + 1 ∨
        (N.primeFactors \ (U ∪ V)).card ≤ C) →
      uvBoundProp N C U V := by
  intro phi
  induction phi using Nat.strong_induction_on with
  | h phi ih =>
    intro U V hU hV hdisj hphi hwv hscale
    by_cases hwv1 : (N.primeFactors \ (U ∪ V)).card + V.card = 1
    · exact qpn_uv_base h_qpn hC hU hV hdisj hwv1
    · have ih' : ∀ m < 2 * (N.primeFactors \ (U ∪ V)).card + V.card,
          ∀ (U₁ V₁ : Finset ℕ),
            U₁ ⊆ N.primeFactors → V₁ ⊆ N.primeFactors → Disjoint U₁ V₁ →
            2 * (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card = m →
            1 ≤ (N.primeFactors \ (U₁ ∪ V₁)).card + V₁.card →
            ((N.primeFactors \ (U₁ ∪ V₁)).card ≤
                sigma (∏ p ∈ U₁, p ^ N.factorization p) * (∏ p ∈ V₁, p) + 1 ∨
              (N.primeFactors \ (U₁ ∪ V₁)).card ≤ C) →
            uvBoundProp N C U₁ V₁ := by
        intro m hm; exact ih m (hphi ▸ hm)
      exact ⟨qpn_uv_case1 h_qpn hC hU hV hdisj hwv hscale ih',
        qpn_uv_case2 h_qpn hC hU hV hdisj hwv hwv1 hscale ih'⟩

end UALBF.QPN.UpperBoundByOmega
