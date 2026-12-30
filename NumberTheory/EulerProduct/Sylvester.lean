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

/-- A partial Euler product with odd `σ(A)` and odd factors `f i ≥ 3` cannot equal any even
    natural target `k`. -/
lemma partialEuler_ne_even {A t k : ℕ} (hA : 0 < A) (hk : Even k) (hoddSig : Odd (sigma A))
    (f : ℕ → ℕ) (hf : ∀ i < t, Odd (f i) ∧ 3 ≤ f i) :
    abundancy_index A * ∏ i ∈ Finset.range t, ((f i : ℚ) / ((f i : ℚ) - 1)) ≠ (k : ℚ) := by
  intro hEq
  rw [partialEuler_eq_div A t f (fun i hi => by have := (hf i hi).2; omega)] at hEq
  have hden_pos : (0 : ℚ) < ((A * ∏ i ∈ Finset.range t, (f i - 1) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hA (Finset.prod_pos fun i hi => by
      have := (hf i (Finset.mem_range.mp hi)).2; omega))
  rw [div_eq_iff (ne_of_gt hden_pos)] at hEq
  have hnat : sigma A * ∏ i ∈ Finset.range t, f i =
      k * (A * ∏ i ∈ Finset.range t, (f i - 1)) := by exact_mod_cast hEq
  have hnum_odd : Odd (sigma A * ∏ i ∈ Finset.range t, f i) := by
    refine Odd.mul hoddSig ?_
    clear hEq hnat hden_pos
    induction t with
    | zero => simp
    | succ t' ih =>
      rw [Finset.prod_range_succ]
      exact Odd.mul (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))) (hf t' (Nat.lt_succ_self t')).1
  have heven : Even (k * (A * ∏ i ∈ Finset.range t, (f i - 1))) := hk.mul_right _
  rw [← hnat] at heven
  exact Nat.not_even_iff_odd.mpr hnum_odd heven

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

/-- Sylvester-sequence step for any positive integer target `k`: `P t < k < P M` with
    `σ(A) < k * A` gives `f t ≤ (k * M * A) * ∏_{i < t} f i`. -/
lemma sylvester_step_of_partialEuler_lt {A M t k : ℕ} {f : ℕ → ℕ}
    (hA : 0 < A) (hsigA_pos : 0 < sigma A) (hsigA : sigma A < k * A) (ht : t < M)
    (hf3 : ∀ i < M, 3 ≤ f i) (hf_mono : ∀ s < M - t, f t + s ≤ f (t + s))
    (hPt : abundancy_index A * ∏ i ∈ Finset.range t, ((f i : ℚ) / ((f i : ℚ) - 1)) < (k : ℚ))
    (hPM : (k : ℚ) < abundancy_index A * ∏ i ∈ Finset.range M, ((f i : ℚ) / ((f i : ℚ) - 1))) :
    f t ≤ (k * M * A) * ∏ i ∈ Finset.range t, f i := by
  set num := sigma A * ∏ i ∈ Finset.range t, f i
  set den := A * ∏ i ∈ Finset.range t, (f i - 1)
  have hfrac := partialEuler_eq_div A t f (fun i hi => by have := hf3 i (by omega); omega)
  have hden_pos : (0 : ℚ) < (den : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hA (Finset.prod_pos fun i hi => by
      have := hf3 i (by have := Finset.mem_range.mp hi; omega); omega))
  have hnum_pos : 0 < num :=
    Nat.mul_pos hsigA_pos (Finset.prod_pos fun i hi => by
      have := hf3 i (by have := Finset.mem_range.mp hi; omega); omega)
  have hnum_lt_kden : num < k * den := by
    rw [hfrac, div_lt_iff₀ hden_pos] at hPt; exact_mod_cast hPt
  have hnum_lt_kA : num < k * A * ∏ i ∈ Finset.range t, f i :=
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
  have htail_gt : (k : ℚ) / ((num : ℚ) / (den : ℚ)) <
      ∏ s ∈ Finset.range (M - t), ((f (t + s) : ℚ) / ((f (t + s) : ℚ) - 1)) := by
    rw [div_lt_iff₀ hPt_pos, mul_comm, ← hfrac, mul_assoc, ← Finset.prod_range_add,
      Nat.add_sub_cancel' (le_of_lt ht)]
    exact hPM
  have hk_div_Pt : 1 + 1 / ((k * A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) <
      (k : ℚ) / ((num : ℚ) / (den : ℚ)) := by
    rw [div_div_eq_mul_div]
    have hnum_q : (0 : ℚ) < (num : ℚ) := by exact_mod_cast hnum_pos
    have hnum_lt_q : (num : ℚ) < ((k * A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) := by
      exact_mod_cast hnum_lt_kA
    have hgap : (num : ℚ) + 1 ≤ (k : ℚ) * (den : ℚ) := by
      have : num + 1 ≤ k * den := hnum_lt_kden; exact_mod_cast this
    have h1 : 1 + 1 / ((k * A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) < 1 + 1 / (num : ℚ) := by
      linarith [one_div_lt_one_div_of_lt hnum_q hnum_lt_q]
    have h2 : 1 + 1 / (num : ℚ) ≤ (k : ℚ) * (den : ℚ) / (num : ℚ) := by
      rw [le_div_iff₀ hnum_q]
      have : (1 + 1 / (num : ℚ)) * (num : ℚ) = (num : ℚ) + 1 := by field_simp [ne_of_gt hnum_q]
      linarith
    exact lt_of_lt_of_le h1 h2
  have hcomp : 1 / ((k * A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) <
      ((M - t : ℕ) : ℚ) / ((f t : ℚ) - 1) := by linarith
  have hkA_q : (0 : ℚ) < ((k * A * ∏ i ∈ Finset.range t, f i : ℕ) : ℚ) := by
    exact_mod_cast (lt_trans hnum_pos hnum_lt_kA)
  rw [div_lt_div_iff₀ hkA_q (by linarith), one_mul] at hcomp
  have hft_nat : f t - 1 < (M - t) * (k * A * ∏ i ∈ Finset.range t, f i) := by
    have h1 : 1 ≤ f t := by have := hf3 t ht; omega
    have : ((f t - 1 : ℕ) : ℚ) < (((M - t) * (k * A * ∏ i ∈ Finset.range t, f i) : ℕ) : ℚ) := by
      rw [Nat.cast_sub h1, Nat.cast_one, Nat.cast_mul]; exact hcomp
    exact_mod_cast this
  have hbound : (M - t) * (k * A * ∏ i ∈ Finset.range t, f i) ≤
      (k * M * A) * ∏ i ∈ Finset.range t, f i := by
    calc (M - t) * (k * A * ∏ i ∈ Finset.range t, f i)
        ≤ M * (k * A * ∏ i ∈ Finset.range t, f i) := Nat.mul_le_mul_right _ (Nat.sub_le M t)
      _ = (k * M * A) * ∏ i ∈ Finset.range t, f i := by ring
  omega

/-- Abundancy-gap extraction for target `k` and denominator factor `D > 0`:
    from `∏_{i < r} (1 - 1/f_i^(v_i+1)) < 1 - 1/(D * A * ∏ f)`,
    extracts an index `i < r` with `f i ^ v_i ≤ D * M * A * (k * M * A)^(2^M - 1)`. -/
lemma extract_bounded_factor {A M r k D : ℕ} {f v : ℕ → ℕ}
    (hA : 0 < A) (hD : 0 < D) (hr_pos : 1 ≤ r) (hr_le : r ≤ M)
    (hf3 : ∀ i < r, 3 ≤ f i) (hprod_f : ∏ i ∈ Finset.range r, f i ≤ (k * M * A) ^ (2 ^ M - 1))
    (hprod_lt : ∏ i ∈ Finset.range r, (1 - 1 / ((f i : ℚ) ^ (v i + 1))) <
      1 - 1 / ((D : ℚ) * ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ))) :
    ∃ i < r, (f i) ^ (v i) ≤ D * M * A * (k * M * A) ^ (2 ^ M - 1) := by
  have hAf_pos : (0 : ℚ) < ((A * ∏ j ∈ Finset.range r, f j : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hA (Finset.prod_pos fun j hj => by
      have := hf3 j (Finset.mem_range.mp hj); omega))
  have hD_pos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr hD
  have hbern := one_sub_sum_le_prod_one_sub r (fun i => 1 / ((f i : ℚ) ^ (v i + 1))) (fun i hi => by
    have hfi : (3 : ℚ) ≤ (f i : ℚ) := by exact_mod_cast hf3 i (Finset.mem_range.mp hi)
    have h1 : (1 : ℚ) ≤ (f i : ℚ) ^ (v i + 1) := one_le_pow₀ (by linarith)
    exact ⟨by positivity, div_le_one_of_le₀ h1 (by linarith)⟩)
  obtain ⟨i, hi_lt, hi_gt⟩ := exists_gt_div_of_sum_gt (by omega : 0 < r)
    (fun i => 1 / ((f i : ℚ) ^ (v i + 1)))
    (1 / ((D : ℚ) * ((A * ∏ j ∈ Finset.range r, f j : ℕ) : ℚ))) (by linarith)
  refine ⟨i, hi_lt, ?_⟩
  have hfi_pos : (0 : ℚ) < (f i : ℚ) ^ (v i + 1) := by
    have hfi : (3 : ℚ) ≤ (f i : ℚ) := by exact_mod_cast hf3 i hi_lt
    positivity
  have hr_q : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_pos
  rw [div_div, div_lt_div_iff₀ (by positivity) hfi_pos, one_mul, one_mul] at hi_gt
  have hlt_nat : (f i) ^ (v i + 1) < D * r * (A * ∏ j ∈ Finset.range r, f j) := by
    have : (((f i) ^ (v i + 1) : ℕ) : ℚ) <
        ((D * r * (A * ∏ j ∈ Finset.range r, f j) : ℕ) : ℚ) := by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul]; linarith
    exact_mod_cast this
  have hle1 : (f i) ^ (v i) ≤ (f i) ^ (v i + 1) :=
    Nat.pow_le_pow_right (by have := hf3 i hi_lt; omega) (Nat.le_succ (v i))
  have hle2 : D * r * (A * ∏ j ∈ Finset.range r, f j) ≤
      D * M * A * (k * M * A) ^ (2 ^ M - 1) := by
    calc D * r * (A * ∏ j ∈ Finset.range r, f j)
        = D * r * A * ∏ j ∈ Finset.range r, f j := by ring
      _ ≤ D * M * A * (k * M * A) ^ (2 ^ M - 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right A (Nat.mul_le_mul_left D hr_le)) hprod_f
  omega

/-- Pure Layer 1 lower bound on `P r - k` whenever `k < P r`. -/
lemma partialEuler_gap_lower_bound {A r k : ℕ} {f : ℕ → ℕ} (hA : 0 < A)
    (hf3 : ∀ i < r, 3 ≤ f i)
    (hPr_gt : (k : ℚ) < abundancy_index A * ∏ i ∈ Finset.range r, ((f i : ℚ) / ((f i : ℚ) - 1))) :
    1 / ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) ≤
      abundancy_index A * ∏ i ∈ Finset.range r, ((f i : ℚ) / ((f i : ℚ) - 1)) - (k : ℚ) := by
  have hfrac := partialEuler_eq_div A r f (fun i hi => by have := hf3 i hi; omega)
  have hden_pos : (0 : ℚ) < ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.mul_pos hA (Finset.prod_pos fun i hi => by
      have := hf3 i (Finset.mem_range.mp hi); omega))
  have hnum_gt : k * (A * ∏ i ∈ Finset.range r, (f i - 1)) <
      sigma A * ∏ i ∈ Finset.range r, f i := by
    rw [hfrac, lt_div_iff₀ hden_pos] at hPr_gt; exact_mod_cast hPr_gt
  have hden_le_q : ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ) ≤
      ((A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_le_mul_left A (Finset.prod_le_prod' fun i _ => Nat.sub_le (f i) 1)
  refine le_trans (one_div_le_one_div_of_le hden_pos hden_le_q) ?_
  rw [hfrac, div_le_iff₀ hden_pos]
  have hgap_q : (k : ℚ) * ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ) + 1 ≤
      ((sigma A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) := by
    have : k * (A * ∏ i ∈ Finset.range r, (f i - 1)) + 1 ≤
        sigma A * ∏ i ∈ Finset.range r, f i := hnum_gt
    exact_mod_cast this
  have : ((((sigma A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) /
      ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ)) - (k : ℚ)) *
      ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ) =
      ((sigma A * ∏ i ∈ Finset.range r, f i : ℕ) : ℚ) -
        (k : ℚ) * ((A * ∏ i ∈ Finset.range r, (f i - 1) : ℕ) : ℚ) := by
    field_simp [ne_of_gt hden_pos]
  linarith

/-- Pure rational gap-to-product bridge for general target `k > 0`, upper bound `U`,
    and denominator coefficient `D ≥ 2 * U`. -/
lemma abundancy_gap_product_lt {k U D Pr Af : ℚ} (hk : 0 < k) (hPr_gt : k < Pr)
    (hPr_lt : Pr < U) (hD : 2 * U ≤ D) (hAf_pos : 0 < Af) (hgap : 1 / Af ≤ Pr - k)
    {prodVal : ℚ} (hupper : Pr * prodVal < (Pr + k) / 2) :
    prodVal < 1 - 1 / (D * Af) := by
  have hPr_pos : 0 < Pr := lt_trans hk hPr_gt
  have hD_pos : 0 < D := by linarith
  have hgap1 : 1 ≤ (Pr - k) * Af := by
    have := (div_le_iff₀ hAf_pos).mp hgap; linarith
  have hprod_lt : prodVal < (Pr + k) / (2 * Pr) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have h1 : 1 / (D * Af) < (Pr - k) / (2 * Pr) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h2 : (Pr + k) / (2 * Pr) = 1 - (Pr - k) / (2 * Pr) := by
    field_simp [ne_of_gt hPr_pos]; ring
  linarith

/-- Finset form of the union / Bernoulli lower bound:
    `1 - ∑ p ∈ V, f p ≤ ∏ p ∈ V, (1 - f p)` for `0 ≤ f p ≤ 1`. -/
lemma one_sub_sum_le_prod_one_sub_finset (V : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ V, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ V, f p ≤ ∏ p ∈ V, (1 - f p) := by
  classical
  induction V using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 1 := fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hsum_nonneg : 0 ≤ ∑ p ∈ s, f p := Finset.sum_nonneg fun p hp => (hfs p hp).1
    have hmul := mul_le_mul_of_nonneg_left (ih hfs) (by linarith [hfa.2] : (0 : ℚ) ≤ 1 - f a)
    nlinarith [mul_nonneg hfa.1 hsum_nonneg]

private lemma sum_inv_odd_list_lt :
    ∀ (L : List ℕ) (m : ℕ), 3 ≤ m → L.Pairwise (fun a b => a + 2 ≤ b) →
      (∀ x ∈ L, m + 2 ≤ x) →
      (L.map fun (p : ℕ) => (1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1))).sum < 1 / (2 * (m : ℚ))
  | [], m, hm, _, _ => by
    have : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
    simp only [List.map_nil, List.sum_nil]; positivity
  | a :: rest, m, hm, hpair, hhead => by
    rw [List.map_cons, List.sum_cons]
    have ha_ge : m + 2 ≤ a := hhead a (List.mem_cons_self ..)
    have hpc := List.pairwise_cons.mp hpair
    have ih := sum_inv_odd_list_lt rest a (by omega) hpc.2 hpc.1
    have hm_q : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
    have ha_q : (m : ℚ) + 2 ≤ (a : ℚ) := by exact_mod_cast ha_ge
    have hsub : 1 / (2 * ((a : ℚ) - 2)) - 1 / (2 * (a : ℚ)) = 1 / ((a : ℚ) * ((a : ℚ) - 2)) := by
      field_simp [show (a : ℚ) ≠ 0 by linarith, show (a : ℚ) - 2 ≠ 0 by linarith]; ring
    have h1 : (1 : ℚ) / ((a : ℚ) * ((a : ℚ) - 1)) < 1 / ((a : ℚ) * ((a : ℚ) - 2)) := by
      rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]; nlinarith
    have h2 : 1 / (2 * ((a : ℚ) - 2)) ≤ 1 / (2 * (m : ℚ)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith

/-- For any finite set `V` of odd integers `≥ 3`,
    `∑ p ∈ V, 1 / (p * (p - 1)) < 1 / 3`. -/
lemma sum_inv_odd_mul_pred_lt_third (V : Finset ℕ) (hV : ∀ p ∈ V, Odd p ∧ 3 ≤ p) :
    ∑ p ∈ V, (1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) < 1 / 3 := by
  classical
  set V5 := V.erase 3
  have hL_sum : ∑ p ∈ V5, (1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) < 1 / 6 := by
    set L := V5.sort (· ≤ ·)
    have hsum_eq : ∑ p ∈ V5, (1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1)) =
        (L.map fun (p : ℕ) => (1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1))).sum := by
      change (V5.val.map _).sum = ((↑L : Multiset ℕ).map _).sum; rw [Finset.sort_eq]
    rw [hsum_eq]
    have hmem_V5 : ∀ x ∈ L, x ∈ V5 := fun x hx => (Finset.mem_sort (· ≤ ·)).mp hx
    have hpair_le := Finset.pairwise_sort V5 (· ≤ ·)
    have hnodup := Finset.sort_nodup V5 (· ≤ ·)
    have hpair_step : L.Pairwise (fun a b => a + 2 ≤ b) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hle : L[i] ≤ L[j] := List.pairwise_iff_getElem.mp hpair_le i j hi hj hij
      have hne : L[i] ≠ L[j] := fun h =>
        absurd ((List.Nodup.getElem_inj_iff hnodup).mp h) (by omega)
      obtain ⟨ka, hka⟩ := (hV L[i] (Finset.mem_of_mem_erase (hmem_V5 _ (List.getElem_mem hi)))).1
      obtain ⟨kb, hkb⟩ := (hV L[j] (Finset.mem_of_mem_erase (hmem_V5 _ (List.getElem_mem hj)))).1
      omega
    have hhead : ∀ x ∈ L, 3 + 2 ≤ x := fun x hx => by
      have hx5 := hmem_V5 x hx
      have hxne : x ≠ 3 := (Finset.mem_erase.mp hx5).1
      have ⟨⟨k, hk⟩, hge3⟩ := hV x (Finset.mem_of_mem_erase hx5)
      omega
    have hlt := sum_inv_odd_list_lt L 3 le_rfl hpair_step hhead
    linarith [show (1 : ℚ) / (2 * ((3 : ℕ) : ℚ)) = 1 / 6 by norm_num]
  by_cases h3 : 3 ∈ V
  · rw [← Finset.add_sum_erase V (fun p => (1 : ℚ) / ((p : ℚ) * ((p : ℚ) - 1))) h3]
    linarith [show (1 : ℚ) / (((3 : ℕ) : ℚ) * (((3 : ℕ) : ℚ) - 1)) = 1 / 6 by norm_num]
  · rw [← Finset.erase_eq_of_notMem h3]; linarith

/-- Weighted pigeonhole principle over a finite set:
    if `0 ≤ w p`, `∑ w p ≤ W` (`W > 0`), and `C < ∑ w p * y p` (`C > 0`),
    then some `p ∈ V` satisfies `C / W < y p`. -/
lemma exists_weighted_gt_of_sum_gt {V : Finset ℕ} {w y : ℕ → ℚ} {C W : ℚ}
    (hW : 0 < W) (hC : 0 < C) (hw_nonneg : ∀ p ∈ V, 0 ≤ w p)
    (hw_sum : ∑ p ∈ V, w p ≤ W) (hsum : C < ∑ p ∈ V, w p * y p) :
    ∃ p ∈ V, C / W < y p := by
  by_contra h_all
  have h1 : ∑ p ∈ V, w p * y p ≤ (∑ p ∈ V, w p) * (C / W) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (by by_contra hgt; exact h_all ⟨p, hp, lt_of_not_ge hgt⟩) (hw_nonneg p hp)
  have h2 := mul_le_mul_of_nonneg_right hw_sum (div_nonneg (le_of_lt hC) (le_of_lt hW))
  rw [mul_div_cancel₀ C (ne_of_gt hW)] at h2; linarith

/-- Weighted abundancy-gap extraction over odd integers `≥ 3`:
    from `∏ p ∈ V, (1 - 1 / p^(v p + 1)) < 1 - 2 / (3 * num)`,
    extracts `p ∈ V` satisfying the pure-`ℕ` bound `2 * p ^ (v p) < num * (p - 1)`. -/
lemma extract_weighted_cofactor_pow {V : Finset ℕ} {v : ℕ → ℕ} {num : ℕ}
    (hnum : 0 < num) (hV : ∀ p ∈ V, Odd p ∧ 3 ≤ p)
    (hprod_lt : ∏ p ∈ V, (1 - 1 / ((p : ℚ) ^ (v p + 1))) <
      1 - (2 : ℚ) / (3 * (num : ℚ))) :
    ∃ p ∈ V, 2 * p ^ (v p) < num * (p - 1) := by
  have hbern := one_sub_sum_le_prod_one_sub_finset V (fun p => 1 / ((p : ℚ) ^ (v p + 1)))
    (fun p hp => by
      have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hV p hp).2
      have h1 : (1 : ℚ) ≤ (p : ℚ) ^ (v p + 1) := one_le_pow₀ (by linarith)
      exact ⟨by positivity, div_le_one_of_le₀ h1 (by linarith)⟩)
  have hrew : ∑ p ∈ V, 1 / ((p : ℚ) ^ (v p + 1)) =
      ∑ p ∈ V, (1 / ((p : ℚ) * ((p : ℚ) - 1))) * (((p : ℚ) - 1) / ((p : ℚ) ^ (v p))) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hV p hp).2
    rw [pow_succ]; field_simp [show (p : ℚ) ≠ 0 by linarith, show (p : ℚ) - 1 ≠ 0 by linarith]
  have hnum_q : (0 : ℚ) < (num : ℚ) := by exact_mod_cast hnum
  obtain ⟨p, hpV, hgt⟩ := exists_weighted_gt_of_sum_gt
    (W := (1 : ℚ) / 3) (C := (2 : ℚ) / (3 * (num : ℚ))) (by norm_num) (by positivity)
    (fun q hq => by
      have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast (hV q hq).2
      exact div_nonneg (by norm_num) (by nlinarith))
    (le_of_lt (sum_inv_odd_mul_pred_lt_third V hV)) (by linarith)
  refine ⟨p, hpV, ?_⟩
  have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hV p hpV).2
  have hdiv_eq : ((2 : ℚ) / (3 * (num : ℚ))) / ((1 : ℚ) / 3) = 2 / (num : ℚ) := by
    field_simp [ne_of_gt hnum_q]
  rw [hdiv_eq, div_lt_div_iff₀ hnum_q (by positivity)] at hgt
  have hp1 : 1 ≤ p := by have := (hV p hpV).2; omega
  exact_mod_cast (show ((2 * p ^ (v p) : ℕ) : ℚ) < ((num * (p - 1) : ℕ) : ℚ) by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_one]
    linarith)

/-- Pure algebraic gap-preserving Sylvester step:
    `(num + g')^2 ≤ C * g' * b^2` whenever `1 ≤ g'`, `num + 1 ≤ b`, `1 ≤ C`,
    and either `g' ≤ num^2` (sharp `C = 1` regime) or `1 ≤ w ≤ C` and `g' < w * num`. -/
lemma sylvester_gap_step_le {num b g' C w : ℕ}
    (hnum : 1 ≤ num) (hb : num + 1 ≤ b) (hg' : 1 ≤ g') (hC : 1 ≤ C)
    (hcase : (g' ≤ num ^ 2) ∨ (1 ≤ w ∧ w ≤ C ∧ g' < w * num)) :
    (num + g') ^ 2 ≤ C * g' * b ^ 2 := by
  have hsharp : g' ≤ num ^ 2 → (num + g') ^ 2 ≤ C * g' * b ^ 2 := fun hle => by
    have h1 : (num + g') ^ 2 ≤ g' * (num + 1) ^ 2 := by nlinarith
    have h2 : g' * (num + 1) ^ 2 ≤ g' * b ^ 2 :=
      Nat.mul_le_mul_left g' (Nat.pow_le_pow_left hb 2)
    have h3 : g' * b ^ 2 ≤ C * (g' * b ^ 2) := Nat.le_mul_of_pos_left _ hC
    nlinarith
  rcases hcase with hle | ⟨hw1, hwC, hlt⟩
  · exact hsharp hle
  · by_cases hle : g' ≤ num ^ 2
    · exact hsharp hle
    · have hgt : num ^ 2 < g' := lt_of_not_ge hle
      have h1 : (num + g') ^ 2 ≤ g' * (1 + (w + 2) * num) := by nlinarith
      have h2 : 1 + (w + 2) * num ≤ w * (num + 1) ^ 2 := by
        have : w = (w - 1) + 1 := by omega
        nlinarith
      have h3 : w * (num + 1) ^ 2 ≤ C * b ^ 2 := Nat.mul_le_mul hwC (Nat.pow_le_pow_left hb 2)
      nlinarith

end NumberTheory.EulerProduct
