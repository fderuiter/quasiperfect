import NumberTheory.ABCConjecture.Radical
import Mathlib.Data.Rat.Floor

/-!
# Exact Rational `e`-th Root Floor Extraction & Squarefull Radical Bounds
-/

namespace NumberTheory.ABCConjecture

open Finset
open Nat

/-! ### Exact `e`-th Root Floor Extraction in `ℚ` -/

/-- Binary-search helper finding the largest `r ∈ [lo, hi)` with `(r : ℚ) ^ e ≤ B`. -/
def natRootFloorAux (e : ℕ) (B : ℚ) (lo hi : ℕ) : ℕ :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if (mid : ℚ) ^ e ≤ B then
      natRootFloorAux e B mid hi
    else
      natRootFloorAux e B lo mid
  else
    lo
termination_by hi - lo
decreasing_by all_goals omega

private lemma natRootFloorAux_spec (e : ℕ) (B : ℚ) (lo hi : ℕ)
    (hlt : lo < hi) (hlo : (lo : ℚ) ^ e ≤ B) (hhi : B < (hi : ℚ) ^ e) :
    ((natRootFloorAux e B lo hi : ℕ) : ℚ) ^ e ≤ B ∧
      B < ((natRootFloorAux e B lo hi + 1 : ℕ) : ℚ) ^ e := by
  rw [natRootFloorAux]
  by_cases h1 : lo + 1 < hi
  · rw [dif_pos h1]
    by_cases h2 : (((lo + hi) / 2 : ℕ) : ℚ) ^ e ≤ B
    · rw [if_pos h2]
      have hmid_lt : (lo + hi) / 2 < hi := by omega
      exact natRootFloorAux_spec e B ((lo + hi) / 2) hi hmid_lt h2 hhi
    · rw [if_neg h2]
      have hlo_lt : lo < (lo + hi) / 2 := by omega
      exact natRootFloorAux_spec e B lo ((lo + hi) / 2) hlo_lt hlo (lt_of_not_ge h2)
  · rw [dif_neg h1]
    have hhi_eq : hi = lo + 1 := by omega
    subst hhi_eq
    exact ⟨hlo, hhi⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Exact integer `e`-th root floor `⌊B^(1/e)⌋` for `e > 0` and `B ≥ 0` in `ℚ`,
    computed via binary search on `[0, ⌊B⌋₊ + 1)` without real logarithms. -/
def natRootFloor (e : ℕ) (B : ℚ) : ℕ :=
  if 0 < e ∧ 0 ≤ B then
    natRootFloorAux e B 0 (Nat.floor B + 1)
  else
    0

/-- For `e > 0` and `B ≥ 0`, `(natRootFloor e B) ^ e ≤ B < (natRootFloor e B + 1) ^ e`. -/
@[ualbf_core_theorem]
theorem natRootFloor_spec {e : ℕ} {B : ℚ} (he : 0 < e) (hB : 0 ≤ B) :
    ((natRootFloor e B : ℕ) : ℚ) ^ e ≤ B ∧
      B < ((natRootFloor e B + 1 : ℕ) : ℚ) ^ e := by
  unfold natRootFloor
  rw [if_pos ⟨he, hB⟩]
  have hlo : ((0 : ℕ) : ℚ) ^ e ≤ B := by
    simp only [Nat.cast_zero, zero_pow (Nat.ne_of_gt he)]
    exact hB
  have hhi_base : B < ((Nat.floor B + 1 : ℕ) : ℚ) := by
    push_cast
    exact Nat.lt_floor_add_one B
  have hhi_ge_one : (1 : ℚ) ≤ ((Nat.floor B + 1 : ℕ) : ℚ) := by
    exact_mod_cast (Nat.succ_pos (Nat.floor B))
  have hhi : B < ((Nat.floor B + 1 : ℕ) : ℚ) ^ e := by
    calc B < ((Nat.floor B + 1 : ℕ) : ℚ) := hhi_base
      _ = ((Nat.floor B + 1 : ℕ) : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ ((Nat.floor B + 1 : ℕ) : ℚ) ^ e := pow_le_pow_right₀ hhi_ge_one he
  exact natRootFloorAux_spec e B 0 (Nat.floor B + 1) (Nat.succ_pos _) hlo hhi

/-- Exact `e`-th root extraction: if `0 < e` and `(C : ℚ) ^ e ≤ B`, then `C ≤ natRootFloor e B`. -/
@[ualbf_core_theorem]
theorem le_natRootFloor_of_pow_le {C e : ℕ} {B : ℚ} (he : 0 < e) (hpow : (C : ℚ) ^ e ≤ B) :
    C ≤ natRootFloor e B := by
  have hB : 0 ≤ B := le_trans (by positivity) hpow
  have hlt := (natRootFloor_spec he hB).2
  by_contra h_not
  have hge : natRootFloor e B + 1 ≤ C := by omega
  have hge_q : ((natRootFloor e B + 1 : ℕ) : ℚ) ≤ (C : ℚ) := by exact_mod_cast hge
  have hpow_ge : ((natRootFloor e B + 1 : ℕ) : ℚ) ^ e ≤ (C : ℚ) ^ e :=
    pow_le_pow_left₀ (by positivity) hge_q e
  linarith

/-- Upper bound certification for `natRootFloor`: if `0 < e`, `0 ≤ B`, and
    `B < (M + 1 : ℚ) ^ e`, then `natRootFloor e B ≤ M`. -/
@[ualbf_core_theorem]
theorem natRootFloor_le_of_lt_pow {M e : ℕ} {B : ℚ}
    (he : 0 < e) (hB : 0 ≤ B) (hlt : B < ((M + 1 : ℕ) : ℚ) ^ e) :
    natRootFloor e B ≤ M := by
  have hle := (natRootFloor_spec he hB).1
  by_contra h_not
  have hge : M + 1 ≤ natRootFloor e B := by omega
  have hge_q : ((M + 1 : ℕ) : ℚ) ≤ (natRootFloor e B : ℚ) := by exact_mod_cast hge
  have hpow_ge : ((M + 1 : ℕ) : ℚ) ^ e ≤ (natRootFloor e B : ℚ) ^ e :=
    pow_le_pow_left₀ (by positivity) hge_q e
  linarith

/-! ### General Radical Bounds and Squarefull Numbers -/

/-- Submultiplicativity of `radical`: `radical (a * b) ≤ radical a * radical b` for all `a, b`. -/
lemma radical_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b := by
  by_cases ha : a = 0
  · subst ha; simp [radical]
  · by_cases hb : b = 0
    · subst hb; simp [radical]
    · have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      unfold radical
      rw [if_neg hab, if_neg ha, if_neg hb, Nat.primeFactors_mul ha hb]
      have h_eq := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
      have h_inter_pos : 1 ≤ (a.primeFactors ∩ b.primeFactors).prod id := by
        apply Finset.one_le_prod'
        intro p hp
        exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
      calc (a.primeFactors ∪ b.primeFactors).prod id
          ≤ (a.primeFactors ∪ b.primeFactors).prod id *
              (a.primeFactors ∩ b.primeFactors).prod id :=
            Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one h_inter_pos)
        _ = a.primeFactors.prod id * b.primeFactors.prod id := h_eq

/-- For a prime `p` and positive exponent `k`, `radical (p ^ k) = p`. -/
lemma radical_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    radical (p ^ k) = p := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  unfold radical
  rw [if_neg hne, Nat.primeFactors_pow p (Nat.ne_of_gt hk), Nat.Prime.primeFactors hp]
  simp

/-- Valuation-weighted radical bound: if every prime factor of `n > 0` has valuation at least `k`,
    then `(radical n) ^ k ≤ n`. -/
@[ualbf_core_theorem]
theorem radical_pow_le_of_factorization_ge {n k : ℕ} (hn : 0 < n)
    (hval : ∀ p ∈ n.primeFactors, k ≤ n.factorization p) :
    radical n ^ k ≤ n := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  unfold radical
  rw [if_neg hne, ← Finset.prod_pow]
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hne
  conv_rhs => rw [← hprod_eq]
  apply Finset.prod_le_prod'
  intro p hp
  have hp_ge : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
  exact Nat.pow_le_pow_right hp_ge (hval p hp)

/-- A positive natural number is `k`-full if every prime divisor occurs with exponent
    at least `k`. -/
def IsKFull (k n : ℕ) : Prop :=
  0 < n ∧ ∀ q ∈ n.primeFactors, k ≤ n.factorization q

/-- A positive natural number is squarefull (2-full / powerful) if every prime divisor
    occurs with exponent at least 2. -/
def IsSquarefull (n : ℕ) : Prop :=
  0 < n ∧ ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q

/-- Compatibility equivalence: `IsSquarefull n` coincides with `IsKFull 2 n`. -/
@[ualbf_core_theorem]
theorem isSquarefull_iff_isKFull_two (n : ℕ) : IsSquarefull n ↔ IsKFull 2 n :=
  Iff.rfl

/-- Every `k`-full number `n` satisfies `(radical n) ^ k ≤ n`. -/
@[ualbf_core_theorem]
theorem radical_pow_le_of_isKFull {k n : ℕ} (h : IsKFull k n) :
    radical n ^ k ≤ n :=
  radical_pow_le_of_factorization_ge h.1 h.2

/-- Every squarefull number `n` satisfies `(radical n) ^ 2 ≤ n`. -/
lemma radical_sq_le_of_isSquarefull {n : ℕ} (h : IsSquarefull n) :
    radical n ^ 2 ≤ n :=
  radical_pow_le_of_isKFull ((isSquarefull_iff_isKFull_two n).mp h)


end NumberTheory.ABCConjecture
