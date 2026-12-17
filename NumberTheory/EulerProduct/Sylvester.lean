import NumberTheory.EulerProduct.Basic
import Mathlib.Data.Finset.Sort

/-!
# Sylvester-Type Partial Euler Product Bounds

Abundancy-index prime-power bounds, partial Euler product identities, and
Sylvester extraction steps over `ℚ`.
-/

namespace NumberTheory.EulerProduct

open Nat
open Finset

/-- Union / Bernoulli lower bound: `1 - ∑ f_i ≤ ∏ (1 - f_i)` for `0 ≤ f_i ≤ 1`. -/
lemma one_sub_sum_le_prod_one_sub (n : ℕ) (f : ℕ → ℚ)
    (hf : ∀ i ∈ Finset.range n, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hf_sub : ∀ i ∈ Finset.range n, 0 ≤ f i ∧ f i ≤ 1 := fun i hi =>
      hf i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
    have hfn := hf n (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range n, f i :=
      Finset.sum_nonneg (fun i hi => (hf_sub i hi).1)
    have h1fn : (0 : ℚ) ≤ 1 - f n := by linarith [hfn.2]
    have hmul := mul_le_mul_of_nonneg_right (ih hf_sub) h1fn
    nlinarith [mul_nonneg hsum_nonneg hfn.1]

/-- Sylvester-sequence product growth bound: if `f t ≤ x₀ * ∏_{i < t} f i` for all `t < r`,
    then `∏_{i < r} f i ≤ x₀ ^ (2 ^ r - 1)`. -/
lemma sylvester_prod_bound {r x₀ : ℕ} (f : ℕ → ℕ)
    (hstep : ∀ t < r, f t ≤ x₀ * ∏ i ∈ Finset.range t, f i) :
    ∏ i ∈ Finset.range r, f i ≤ x₀ ^ (2 ^ r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ]
    have hih := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    have h1 : (∏ i ∈ Finset.range r, f i) * f r ≤ x₀ * (∏ i ∈ Finset.range r, f i) ^ 2 := by
      calc (∏ i ∈ Finset.range r, f i) * f r
          ≤ (∏ i ∈ Finset.range r, f i) * (x₀ * ∏ i ∈ Finset.range r, f i) :=
            Nat.mul_le_mul_left _ (hstep r (Nat.lt_succ_self r))
        _ = x₀ * (∏ i ∈ Finset.range r, f i) ^ 2 := by ring
    have h2 : x₀ * (∏ i ∈ Finset.range r, f i) ^ 2 ≤ x₀ * (x₀ ^ (2 ^ r - 1)) ^ 2 :=
      Nat.mul_le_mul_left x₀ (Nat.pow_le_pow_left hih 2)
    have hpow_ge1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hexp : 1 + 2 * (2 ^ r - 1) = 2 ^ (r + 1) - 1 := by rw [pow_succ]; omega
    have h3 : x₀ * (x₀ ^ (2 ^ r - 1)) ^ 2 = x₀ ^ (2 ^ (r + 1) - 1) := by
      rw [← pow_mul, ← pow_succ', Nat.mul_comm (2 ^ r - 1) 2, ← hexp, Nat.add_comm]
    exact le_trans h1 (h3 ▸ h2)

/-- Pigeonhole principle for rational sums: if `c < ∑_{i < r} f i` with `r > 0`,
    then some `i < r` satisfies `c / r < f i`. -/
lemma exists_gt_div_of_sum_gt {r : ℕ} (hr : 0 < r) (f : ℕ → ℚ) (c : ℚ)
    (hsum : c < ∑ i ∈ Finset.range r, f i) :
    ∃ i < r, c / (r : ℚ) < f i := by
  by_contra h_all
  have hle : ∀ i ∈ Finset.range r, f i ≤ c / (r : ℚ) := fun i hi => by
    by_contra hgt; exact h_all ⟨i, Finset.mem_range.mp hi, lt_of_not_ge hgt⟩
  have hsum_le := Finset.sum_le_sum hle
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_div_cancel₀ c (Nat.cast_ne_zero.mpr (by omega))] at hsum_le
  linarith

/-- Exact local abundancy factor: `abundancy_index (p^k) = (p/(p-1)) * (1 - 1/p^(k+1))`. -/
lemma abundancy_prime_pow_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    abundancy_index (p ^ k) =
      ((p : ℚ) / ((p : ℚ) - 1)) * (1 - 1 / ((p : ℚ) ^ (k + 1))) := by
  unfold abundancy_index
  have hsum : sigma (p ^ k) = ∑ x ∈ Finset.range (k + 1), p ^ x := by
    unfold sigma; exact Nat.sum_divisors_prime_pow hp
  rw [hsum, Nat.cast_sum, Nat.cast_pow]
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hp_ne1 : (p : ℚ) ≠ 1 := by linarith
  have hgeom : ∑ x ∈ Finset.range (k + 1), ((p ^ x : ℕ) : ℚ) =
      ((p : ℚ) ^ (k + 1) - 1) / ((p : ℚ) - 1) := by
    have : ∑ x ∈ Finset.range (k + 1), ((p ^ x : ℕ) : ℚ) =
        ∑ x ∈ Finset.range (k + 1), (p : ℚ) ^ x := by
      refine Finset.sum_congr rfl fun x _ => by rw [Nat.cast_pow]
    rw [this, geom_sum_eq hp_ne1]
  rw [hgeom, pow_succ]
  have hp_sub_ne : (p : ℚ) - 1 ≠ 0 := by linarith
  have hpk_ne : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (by linarith)
  have hp_ne0 : (p : ℚ) ≠ 0 := by linarith
  field_simp [hp_sub_ne, hpk_ne, hp_ne0]

lemma abundancy_prime_pow_lt_euler {p : ℕ} (hp : p.Prime) (k : ℕ) :
    abundancy_index (p ^ k) < (p : ℚ) / ((p : ℚ) - 1) := by
  rw [abundancy_prime_pow_eq hp k]
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have heul_pos : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
  have hinv_pos : (0 : ℚ) < 1 / (p : ℚ) ^ (k + 1) := by positivity
  nlinarith

lemma abundancy_prime_pow_pos {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (0 : ℚ) < abundancy_index (p ^ k) := by
  rw [abundancy_prime_pow_eq hp k]
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hpow : (2 : ℚ) ≤ (p : ℚ) ^ (k + 1) := by
    calc (2 : ℚ) ≤ (p : ℚ) := hp_q
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hinv : 1 / (p : ℚ) ^ (k + 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  exact mul_pos (div_pos (by linarith) (by linarith)) (by linarith)

lemma partialEuler_eq_div (A t : ℕ) (f : ℕ → ℕ) (hf : ∀ i < t, 1 ≤ f i) :
    abundancy_index A * ∏ i ∈ Finset.range t, ((f i : ℚ) / ((f i : ℚ) - 1)) =
      ((sigma A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) /
        ((A * ∏ i ∈ Finset.range t, (f i - 1) : ℕ) : ℚ) := by
  unfold abundancy_index
  rw [Finset.prod_div_distrib, Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, Nat.cast_prod]
  have hden : ∏ i ∈ Finset.range t, ((f i : ℚ) - 1) =
      ∏ i ∈ Finset.range t, ((f i - 1 : ℕ) : ℚ) :=
    Finset.prod_congr rfl fun i hi => by
      rw [Nat.cast_sub (hf i (Finset.mem_range.mp hi)), Nat.cast_one]
  rw [hden]; ring

lemma partialEuler_ne_two {A t : ℕ} (hA : 0 < A) (hoddSig : Odd (sigma A))
    (f : ℕ → ℕ) (hf : ∀ i < t, Odd (f i) ∧ 3 ≤ f i) :
    abundancy_index A * ∏ i ∈ Finset.range t, ((f i : ℚ) / ((f i : ℚ) - 1)) ≠ 2 := by
  intro hEq
  rw [partialEuler_eq_div A t f (fun i hi => by have := (hf i hi).2; omega)] at hEq
  have hden_pos : (0 : ℚ) < ((A * ∏ i ∈ Finset.range t, (f i - 1) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hA (Finset.prod_pos fun i hi => by
      have := (hf i (Finset.mem_range.mp hi)).2; omega))
  rw [div_eq_iff (ne_of_gt hden_pos)] at hEq
  have hnat : sigma A * ∏ i ∈ Finset.range t, f i =
      2 * (A * ∏ i ∈ Finset.range t, (f i - 1)) := by exact_mod_cast hEq
  have hnum_odd : Odd (sigma A * ∏ i ∈ Finset.range t, f i) := by
    refine Odd.mul hoddSig ?_
    clear hEq hnat hden_pos
    induction t with
    | zero => simp
    | succ t' ih =>
      rw [Finset.prod_range_succ]
      exact Odd.mul (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf t' (Nat.lt_succ_self t')).1
  obtain ⟨k, hk⟩ := hnum_odd; omega

lemma sorted_getElem_add_le {L : List ℕ} (hpair : L.Pairwise (· ≤ ·))
    (hnodup : L.Nodup) {i j : ℕ} (hij : i ≤ j) (hj : j < L.length) :
    L[i]'(Nat.lt_of_le_of_lt hij hj) + (j - i) ≤ L[j] := by
  induction hd : j - i generalizing j with
  | zero =>
    have heq : i = j := by omega
    subst heq; simp
  | succ d ih =>
    have hprev := ih (j := j - 1) (by omega) (by omega) (by omega)
    have hle := List.pairwise_iff_getElem.mp hpair (j - 1) j (by omega) hj (by omega)
    have hne : L[j - 1]'(by omega) ≠ L[j] := fun h =>
      absurd ((List.Nodup.getElem_inj_iff hnodup).mp h) (by omega)
    omega

lemma prod_finset_eq_prod_range_sort {α : Type*} [CommMonoid α]
    (T : Finset ℕ) (f : ℕ → α) :
    ∏ p ∈ T, f p = ∏ i ∈ Finset.range (T.sort (· ≤ ·)).length,
      f ((T.sort (· ≤ ·)).getD i 0) := by
  set L := T.sort (· ≤ ·)
  have h1 : ∏ p ∈ T, f p = (L.map f).prod := by
    change (T.val.map f).prod = ((↑L : Multiset ℕ).map f).prod
    rw [Finset.sort_eq]
  rw [h1]; clear h1
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]; rw [mul_comm, ih]

/-- Sylvester-sequence step: `P t < 2 < P M` with `σ(A) < 2A` gives
    `f t ≤ (2 * M * A) * ∏_{i < t} f i`. -/
lemma sylvester_step_of_partialEuler_lt_two {A M t : ℕ} {f : ℕ → ℕ}
    (hA : 0 < A) (hsigA_pos : 0 < sigma A) (hsigA : sigma A < 2 * A) (ht : t < M)
    (hf3 : ∀ i < M, 3 ≤ f i) (hf_mono : ∀ s < M - t, f t + s ≤ f (t + s))
    (hPt : abundancy_index A * ∏ i ∈ Finset.range t, ((f i : ℚ) / ((f i : ℚ) - 1)) < 2)
    (hPM : (2 : ℚ) < abundancy_index A * ∏ i ∈ Finset.range M, ((f i : ℚ) / ((f i : ℚ) - 1))) :
    f t ≤ (2 * M * A) * ∏ i ∈ Finset.range t, f i := by
  set num := sigma A * ∏ i ∈ Finset.range t, f i
  set den := A * ∏ i ∈ Finset.range t, (f i - 1)
  have hfrac := partialEuler_eq_div A t f (fun i hi => by have := hf3 i (by omega); omega)
  have hden_pos : (0 : ℚ) < (den : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hA (Finset.prod_pos fun i hi => by
      have := hf3 i (by have := Finset.mem_range.mp hi; omega); omega))
  have hnum_pos : 0 < num :=
    Nat.mul_pos hsigA_pos (Finset.prod_pos fun i hi => by
      have := hf3 i (by have := Finset.mem_range.mp hi; omega); omega)
  have hnum_lt_2den : num < 2 * den := by
    rw [hfrac, div_lt_iff₀ hden_pos] at hPt; exact_mod_cast hPt
  have hnum_lt_2A : num < 2 * A * ∏ i ∈ Finset.range t, f i :=
    Nat.mul_lt_mul_of_pos_right hsigA (Finset.prod_pos fun i hi => by
      have := hf3 i (by have := Finset.mem_range.mp hi; omega); omega)
  have hft_q : (3 : ℚ) ≤ (f t : ℚ) := by exact_mod_cast hf3 t ht
  have htail_le : ∏ s ∈ Finset.range (M - t), ((f (t + s) : ℚ) / ((f (t + s) : ℚ) - 1)) ≤
      1 + ((M - t : ℕ) : ℚ) / ((f t : ℚ) - 1) := by
    have hprod_le :
        ∏ s ∈ Finset.range (M - t), ((f (t + s) : ℚ) / ((f (t + s) : ℚ) - 1)) ≤
          ∏ s ∈ Finset.range (M - t), (((f t + s : ℕ) : ℚ) / (((f t + s : ℕ) : ℚ) - 1)) := by
      refine Finset.prod_le_prod (fun s hs => ?_) (fun s hs => ?_)
      · have : (3 : ℚ) ≤ (f (t + s) : ℚ) := by
          exact_mod_cast hf3 (t + s) (by have := Finset.mem_range.mp hs; omega)
        exact le_of_lt (div_pos (by linarith) (by linarith))
      · exact euler_factor_le_of_le (by have := hf3 t ht; omega) (hf_mono s (Finset.mem_range.mp hs))
    rw [telescoping_euler_prod (f t) (M - t) (by have := hf3 t ht; omega)] at hprod_le
    have hft_sub : (f t : ℚ) - 1 ≠ 0 := by linarith
    have heq : (((f t + (M - t) : ℕ) : ℚ) - 1) / ((f t : ℚ) - 1) =
        1 + ((M - t : ℕ) : ℚ) / ((f t : ℚ) - 1) := by push_cast; field_simp [hft_sub]; ring
    exact heq ▸ hprod_le
  have hPt_pos : (0 : ℚ) < (num : ℚ) / (den : ℚ) := div_pos (by exact_mod_cast hnum_pos) hden_pos
  have htail_gt : 2 / ((num : ℚ) / (den : ℚ)) <
      ∏ s ∈ Finset.range (M - t), ((f (t + s) : ℚ) / ((f (t + s) : ℚ) - 1)) := by
    rw [div_lt_iff₀ hPt_pos, mul_comm, ← hfrac, mul_assoc, ← Finset.prod_range_add,
      Nat.add_sub_cancel' (le_of_lt ht)]
    exact hPM
  have h2_div_Pt : 1 + 1 / ((2 * A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) <
      2 / ((num : ℚ) / (den : ℚ)) := by
    rw [div_div_eq_mul_div]
    have hnum_q : (0 : ℚ) < (num : ℚ) := by exact_mod_cast hnum_pos
    have hnum_lt_q : (num : ℚ) < ((2 * A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) := by
      exact_mod_cast hnum_lt_2A
    have hgap : (num : ℚ) + 1 ≤ 2 * (den : ℚ) := by
      have : num + 1 ≤ 2 * den := hnum_lt_2den; exact_mod_cast this
    have h1 : 1 + 1 / ((2 * A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) < 1 + 1 / (num : ℚ) := by
      linarith [one_div_lt_one_div_of_lt hnum_q hnum_lt_q]
    have h2 : 1 + 1 / (num : ℚ) ≤ 2 * (den : ℚ) / (num : ℚ) := by
      rw [le_div_iff₀ hnum_q]
      have : (1 + 1 / (num : ℚ)) * (num : ℚ) = (num : ℚ) + 1 := by field_simp [ne_of_gt hnum_q]
      linarith
    exact lt_of_lt_of_le h1 h2
  have hcomp : 1 / ((2 * A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) <
      ((M - t : ℕ) : ℚ) / ((f t : ℚ) - 1) := by linarith
  have h2A_q : (0 : ℚ) < ((2 * A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) := by
    exact_mod_cast (lt_trans hnum_pos hnum_lt_2A)
  rw [div_lt_div_iff₀ h2A_q (by linarith), one_mul] at hcomp
  have hft_nat : f t - 1 < (M - t) * (2 * A * ∏ i ∈ Finset.range t, f i) := by
    have h1 : 1 ≤ f t := by have := hf3 t ht; omega
    have : ((f t - 1 : ℕ) : ℚ) < (((M - t) * (2 * A * ∏ i ∈ Finset.range t, f i) : ℕ) : ℚ) := by
      rw [Nat.cast_sub h1, Nat.cast_one, Nat.cast_mul]; exact hcomp
    exact_mod_cast this
  have hbound : (M - t) * (2 * A * ∏ i ∈ Finset.range t, f i) ≤
      (2 * M * A) * ∏ i ∈ Finset.range t, f i := by
    calc (M - t) * (2 * A * ∏ i ∈ Finset.range t, f i)
        ≤ M * (2 * A * ∏ i ∈ Finset.range t, f i) := Nat.mul_le_mul_right _ (Nat.sub_le M t)
      _ = (2 * M * A) * ∏ i ∈ Finset.range t, f i := by ring
  omega

/-- Abundancy-gap extraction: from `∏_{i < r} (1 - 1/f_i^(v_i+1)) < 1 - 1/(6 * A * ∏ f)`,
    extracts an index `i < r` with `f i ^ v_i ≤ 6 * M * A * (2 * M * A)^(2^M - 1)`. -/
lemma extract_bounded_factor {A M r : ℕ} {f v : ℕ → ℕ}
    (hA : 0 < A) (hr_pos : 1 ≤ r) (hr_le : r ≤ M)
    (hf3 : ∀ i < r, 3 ≤ f i) (hprod_f : ∏ i ∈ Finset.range r, f i ≤ (2 * M * A) ^ (2 ^ M - 1))
    (hprod_lt : ∏ i ∈ Finset.range r, (1 - 1 / ((f i : ℚ) ^ (v i + 1))) <
      1 - 1 / (6 * ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ))) :
    ∃ i < r, (f i) ^ (v i) ≤ 6 * M * A * (2 * M * A) ^ (2 ^ M - 1) := by
  have hAf_pos : (0 : ℚ) < ((A * ∏ j ∈ Finset.range r, f j : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hA (Finset.prod_pos fun j hj => by
      have := hf3 j (Finset.mem_range.mp hj); omega))
  have hbern := one_sub_sum_le_prod_one_sub r (fun i => 1 / ((f i : ℚ) ^ (v i + 1))) (fun i hi => by
    have hfi : (3 : ℚ) ≤ (f i : ℚ) := by exact_mod_cast hf3 i (Finset.mem_range.mp hi)
    have h1 : (1 : ℚ) ≤ (f i : ℚ) ^ (v i + 1) := one_le_pow₀ (by linarith)
    exact ⟨by positivity, div_le_one_of_le₀ h1 (by linarith)⟩)
  obtain ⟨i, hi_lt, hi_gt⟩ := exists_gt_div_of_sum_gt (by omega : 0 < r)
    (fun i => 1 / ((f i : ℚ) ^ (v i + 1)))
    (1 / (6 * ((A * ∏ j ∈ Finset.range r, f j : ℕ) : ℚ))) (by linarith)
  refine ⟨i, hi_lt, ?_⟩
  have hfi_pos : (0 : ℚ) < (f i : ℚ) ^ (v i + 1) := by
    have hfi : (3 : ℚ) ≤ (f i : ℚ) := by exact_mod_cast hf3 i hi_lt
    positivity
  have hr_q : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_pos
  rw [div_div, div_lt_div_iff₀ (by positivity) hfi_pos, one_mul, one_mul] at hi_gt
  have hlt_nat : (f i) ^ (v i + 1) < 6 * r * (A * ∏ j ∈ Finset.range r, f j) := by
    have : (((f i) ^ (v i + 1) : ℕ) : ℚ) <
        ((6 * r * (A * ∏ j ∈ Finset.range r, f j) : ℕ) : ℚ) := by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      linarith
    exact_mod_cast this
  have hle1 : (f i) ^ (v i) ≤ (f i) ^ (v i + 1) :=
    Nat.pow_le_pow_right (by have := hf3 i hi_lt; omega) (Nat.le_succ (v i))
  have hle2 : 6 * r * (A * ∏ j ∈ Finset.range r, f j) ≤
      6 * M * A * (2 * M * A) ^ (2 ^ M - 1) := by
    calc 6 * r * (A * ∏ j ∈ Finset.range r, f j)
        = 6 * r * A * ∏ j ∈ Finset.range r, f j := by ring
      _ ≤ 6 * M * A * (2 * M * A) ^ (2 ^ M - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right A (Nat.mul_le_mul_left 6 hr_le)) hprod_f
  omega

/-- Pure Layer 1 lower bound on `P r - 2` whenever `2 < P r`. -/
lemma partialEuler_gap_lower_bound {A r : ℕ} {f : ℕ → ℕ} (hA : 0 < A)
    (hf3 : ∀ i < r, 3 ≤ f i)
    (hPr_gt : (2 : ℚ) < abundancy_index A * ∏ i ∈ Finset.range r, ((f i : ℚ) / ((f i : ℚ) - 1))) :
    1 / ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) ≤
      abundancy_index A * ∏ i ∈ Finset.range r, ((f i : ℚ) / ((f i : ℚ) - 1)) - 2 := by
  have hfrac := partialEuler_eq_div A r f (fun i hi => by have := hf3 i hi; omega)
  have hden_pos : (0 : ℚ) < ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hA (Finset.prod_pos fun i hi => by
      have := hf3 i (Finset.mem_range.mp hi); omega))
  have hnum_gt : 2 * (A * ∏ i ∈ Finset.range r, (f i - 1)) <
      sigma A * ∏ i ∈ Finset.range r, f i := by
    rw [hfrac, lt_div_iff₀ hden_pos] at hPr_gt; exact_mod_cast hPr_gt
  have hden_le_q : ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ) ≤
      ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_le_mul_left A (Finset.prod_le_prod' fun i _ => Nat.sub_le (f i) 1)
  refine le_trans (one_div_le_one_div_of_le hden_pos hden_le_q) ?_
  rw [hfrac, div_le_iff₀ hden_pos]
  have hgap_q : 2 * ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ) + 1 ≤
      ((sigma A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) := by
    have : 2 * (A * ∏ i ∈ Finset.range r, (f i - 1)) + 1 ≤
        sigma A * ∏ i ∈ Finset.range r, f i := hnum_gt
    exact_mod_cast this
  have : ((((sigma A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) /
      ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ)) - 2) *
      ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ) =
      ((sigma A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) -
        2 * ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ) := by
    field_simp [ne_of_gt hden_pos]
  linarith

/-- Pure rational gap-to-product bridge for the two branches (`r < M` and `r = M`). -/
lemma abundancy_gap_product_lt {Pr Af : ℚ} (hPr2 : 2 < Pr) (hPr3 : Pr < 3)
    (hAf_pos : 0 < Af) (hgap : 1 / Af ≤ Pr - 2) {prodVal : ℚ}
    (hupper : Pr * prodVal < (Pr + 2) / 2) :
    prodVal < 1 - 1 / (6 * Af) := by
  have hgap6 : 1 ≤ (Pr - 2) * Af := by
    have := (div_le_iff₀ hAf_pos).mp hgap; linarith
  have hprod_lt : prodVal < (Pr + 2) / (2 * Pr) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have h1 : 1 / (6 * Af) < (Pr - 2) / (2 * Pr) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have h2 : (Pr + 2) / (2 * Pr) = 1 - (Pr - 2) / (2 * Pr) := by
    field_simp [show Pr ≠ 0 by linarith]; ring
  linarith


end NumberTheory.EulerProduct
