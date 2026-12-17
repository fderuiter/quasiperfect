import NumberTheory.RationalBounds.Mod6Tail

/-!
# Geometric Tail-Sum Bounds & Exact Rational Rankin Tail Inequalities
-/

namespace NumberTheory.RationalBounds

open Finset

/-! ### Geometric Tail-Sum Bounds over ℚ -/

/-- Exact geometric partial sum identity: `(1 - r) * ∑_{k < n} r ^ k = 1 - r ^ n`. -/
lemma one_sub_mul_geom_sum_range (r : ℚ) (n : ℕ) :
    (1 - r) * (∑ k ∈ Finset.range n, r ^ k) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- For `0 ≤ r < 1` and any `n : ℕ`, `∑_{k < n} r ^ k ≤ 1 / (1 - r)`. -/
@[ualbf_core_theorem]
theorem geom_sum_range_le_inv {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have hpos : (0 : ℚ) < 1 - r := by linarith
  rw [le_div_iff₀ hpos, mul_comm, one_sub_mul_geom_sum_range]
  have hrn : (0 : ℚ) ≤ r ^ n := pow_nonneg hr0 n
  linarith

/-- For any finite set `S` and a map `f : ι → ℕ` that is injective on `S`,
    `∑ i ∈ S, r ^ (f i) ≤ 1 / (1 - r)` whenever `0 ≤ r < 1`. -/
@[ualbf_core_theorem]
theorem sum_pow_le_inv_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S)
    {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑ i ∈ S, r ^ (f i) ≤ 1 / (1 - r) := by
  have h_img : ∑ i ∈ S, r ^ (f i) = ∑ k ∈ S.image f, r ^ k := by
    rw [Finset.sum_image (fun a ha b hb hab => hf ha hb hab)]
  rw [h_img]
  set M := (S.image f).sup id
  have h_sub : S.image f ⊆ Finset.range (M + 1) := by
    intro k hk
    rw [Finset.mem_range]
    have hle : k ≤ M := Finset.le_sup (f := id) hk
    omega
  have h_le : ∑ k ∈ S.image f, r ^ k ≤ ∑ k ∈ Finset.range (M + 1), r ^ k :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun k _ _ => pow_nonneg hr0 k)
  exact le_trans h_le (geom_sum_range_le_inv hr0 hr1 (M + 1))

/-- Two-variable geometric tail bound: for any finite set `S` and `f : ι → ℕ × ℕ`
    injective on `S`, `∑ i ∈ S, r₁ ^ (f i).1 * r₂ ^ (f i).2 ≤ (1 / (1 - r₁)) * (1 / (1 - r₂))`
    whenever `0 ≤ r₁ < 1` and `0 ≤ r₂ < 1`. -/
@[ualbf_core_theorem]
theorem sum_pow_mul_pow_le_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ × ℕ) (hf : Set.InjOn f S)
    {r₁ r₂ : ℚ} (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ < 1) :
    ∑ i ∈ S, r₁ ^ (f i).1 * r₂ ^ (f i).2 ≤ (1 / (1 - r₁)) * (1 / (1 - r₂)) := by
  have h_img : ∑ i ∈ S, r₁ ^ (f i).1 * r₂ ^ (f i).2 =
      ∑ p ∈ S.image f, r₁ ^ p.1 * r₂ ^ p.2 := by
    rw [Finset.sum_image (fun a ha b hb hab => hf ha hb hab)]
  rw [h_img]
  set M₁ := (S.image f).sup Prod.fst
  set M₂ := (S.image f).sup Prod.snd
  have h_sub : S.image f ⊆ Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have h1 : p.1 ≤ M₁ := Finset.le_sup (f := Prod.fst) hp
    have h2 : p.2 ≤ M₂ := Finset.le_sup (f := Prod.snd) hp
    exact ⟨by omega, by omega⟩
  have h_le : ∑ p ∈ S.image f, r₁ ^ p.1 * r₂ ^ p.2 ≤
      ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1), r₁ ^ p.1 * r₂ ^ p.2 :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub
      (fun p _ _ => mul_nonneg (pow_nonneg hr₁0 p.1) (pow_nonneg hr₂0 p.2))
  have h_prod : ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (M₂ + 1), r₁ ^ p.1 * r₂ ^ p.2 =
      (∑ k₁ ∈ Finset.range (M₁ + 1), r₁ ^ k₁) * (∑ k₂ ∈ Finset.range (M₂ + 1), r₂ ^ k₂) := by
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul]
  rw [h_prod] at h_le
  have h1 := geom_sum_range_le_inv hr₁0 hr₁1 (M₁ + 1)
  have h2 := geom_sum_range_le_inv hr₂0 hr₂1 (M₂ + 1)
  have h1_nn : (0 : ℚ) ≤ ∑ k₁ ∈ Finset.range (M₁ + 1), r₁ ^ k₁ :=
    Finset.sum_nonneg (fun k _ => pow_nonneg hr₁0 k)
  have h2_nn : (0 : ℚ) ≤ 1 / (1 - r₂) := by
    have : (0 : ℚ) < 1 - r₂ := by linarith
    positivity
  exact le_trans h_le (mul_le_mul h1 h2 (Finset.sum_nonneg (fun k _ => pow_nonneg hr₂0 k))
    (le_trans h1_nn h1))

/-- Specialized geometric tail bound for `r = 1 / 4` (`1 / (1 - 1/4) = 4 / 3`). -/
theorem sum_inv_four_pow_le_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S) :
    ∑ i ∈ S, ((1 : ℚ) / 4) ^ (f i) ≤ 4 / 3 := by
  have h := sum_pow_le_inv_of_injOn S f hf (r := (1 : ℚ) / 4) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Specialized geometric tail bound for `r = 1 / 16` (`1 / (1 - 1/16) = 16 / 15`). -/
theorem sum_inv_sixteen_pow_le_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S) :
    ∑ i ∈ S, ((1 : ℚ) / 16) ^ (f i) ≤ 16 / 15 := by
  have h := sum_pow_le_inv_of_injOn S f hf (r := (1 : ℚ) / 16) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Specialized geometric tail bound for `r = 1 / 3` (`1 / (1 - 1/3) = 3 / 2`). -/
theorem sum_inv_three_pow_le_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S) :
    ∑ i ∈ S, ((1 : ℚ) / 3) ^ (f i) ≤ 3 / 2 := by
  have h := sum_pow_le_inv_of_injOn S f hf (r := (1 : ℚ) / 3) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-- Specialized geometric tail bound for `r = 1 / 6` (`1 / (1 - 1/6) = 6 / 5`). -/
theorem sum_inv_six_pow_le_of_injOn {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (hf : Set.InjOn f S) :
    ∑ i ∈ S, ((1 : ℚ) / 6) ^ (f i) ≤ 6 / 5 := by
  have h := sum_pow_le_inv_of_injOn S f hf (r := (1 : ℚ) / 6) (by norm_num) (by norm_num)
  norm_num at h
  exact h

/-! ### Multi-Variable Geometric-Series Bounds over Finite Index Sets -/

/-- General multi-variable geometric-series bound over a finite index set `D`:
    if `e : ι → α → ℕ` is injective on `S` when restricted to `D`, and
    `0 ≤ ρ q < 1` for every `q ∈ D`, then
    `∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤ ∏ q ∈ D, (1 / (1 - ρ q))`. -/
@[ualbf_core_theorem]
theorem sum_prod_pow_le_prod_geom_of_injOn {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset α) (S : Finset ι) (e : ι → α → ℕ)
    (he_inj : ∀ i ∈ S, ∀ j ∈ S, (∀ q ∈ D, e i q = e j q) → i = j)
    (ρ : α → ℚ) (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤ ∏ q ∈ D, (1 / (1 - ρ q)) := by
  induction D using Finset.induction generalizing S with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : S.card ≤ 1 := Finset.card_le_one.mpr (fun i hi j hj =>
      he_inj i hi j hj (fun q hq => False.elim (Finset.notMem_empty q hq)))
    exact_mod_cast hcard
  | @insert a D ha ih =>
    have hρa0 : 0 ≤ ρ a := hρ0 a (Finset.mem_insert_self a D)
    have hρa1 : ρ a < 1 := hρ1 a (Finset.mem_insert_self a D)
    have hρD0 : ∀ q ∈ D, 0 ≤ ρ q := fun q hq => hρ0 q (Finset.mem_insert_of_mem hq)
    have hρD1 : ∀ q ∈ D, ρ q < 1 := fun q hq => hρ1 q (Finset.mem_insert_of_mem hq)
    set M := S.sup (fun i => e i a)
    have hmap : ∀ i ∈ S, e i a ∈ Finset.range (M + 1) := by
      intro i hi
      rw [Finset.mem_range]
      have hle : e i a ≤ M := Finset.le_sup (f := fun j => e j a) hi
      omega
    have hfiber :
        ∑ i ∈ S, ∏ q ∈ insert a D, (ρ q) ^ (e i q) =
          ∑ k ∈ Finset.range (M + 1),
            (ρ a) ^ k * ∑ i ∈ S.filter (fun i => e i a = k), ∏ q ∈ D, (ρ q) ^ (e i q) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hia : e i a = k := (Finset.mem_filter.mp hi).2
      rw [Finset.prod_insert ha, hia]
    rw [hfiber, Finset.prod_insert ha]
    have hP_nn : (0 : ℚ) ≤ ∏ q ∈ D, (1 / (1 - ρ q)) := by
      apply Finset.prod_nonneg
      intro q hq
      have : (0 : ℚ) < 1 - ρ q := by linarith [hρD1 q hq]
      positivity
    have hstep1 :
        ∑ k ∈ Finset.range (M + 1),
          (ρ a) ^ k * ∑ i ∈ S.filter (fun i => e i a = k), ∏ q ∈ D, (ρ q) ^ (e i q) ≤
          ∑ k ∈ Finset.range (M + 1), (ρ a) ^ k * (∏ q ∈ D, (1 / (1 - ρ q))) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρa0 k)
      apply ih (S.filter (fun i => e i a = k))
      · intro i hi j hj hEq
        have hi' := Finset.mem_filter.mp hi
        have hj' := Finset.mem_filter.mp hj
        apply he_inj i hi'.1 j hj'.1
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqD
        · rw [hi'.2, hj'.2]
        · exact hEq q hqD
      · exact hρD0
      · exact hρD1
    calc ∑ k ∈ Finset.range (M + 1),
            (ρ a) ^ k * ∑ i ∈ S.filter (fun i => e i a = k), ∏ q ∈ D, (ρ q) ^ (e i q)
        ≤ ∑ k ∈ Finset.range (M + 1), (ρ a) ^ k * (∏ q ∈ D, (1 / (1 - ρ q))) := hstep1
      _ = (∑ k ∈ Finset.range (M + 1), (ρ a) ^ k) * (∏ q ∈ D, (1 / (1 - ρ q))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (1 - ρ a)) * (∏ q ∈ D, (1 / (1 - ρ q))) :=
          mul_le_mul_of_nonneg_right (geom_sum_range_le_inv hρa0 hρa1 (M + 1)) hP_nn

/-- Multi-variable geometric-series bound with a single binary-capped coordinate `r`:
    when `e i r ≤ 1` for every `i ∈ S`, the factor `1 / (1 - ρ r)` tightens to `1 + ρ r`. -/
@[ualbf_core_theorem]
theorem sum_prod_pow_le_prod_geom_cap_one_of_injOn {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset α) (r : α) (S : Finset ι) (e : ι → α → ℕ)
    (he_inj : ∀ i ∈ S, ∀ j ∈ S, (∀ q ∈ D, e i q = e j q) → i = j)
    (he_cap : ∀ i ∈ S, e i r ≤ 1)
    (ρ : α → ℚ) (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤
      ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) := by
  by_cases hr : r ∈ D
  · set D' := D.erase r
    have hr_not : r ∉ D' := Finset.notMem_erase r D
    have hD_eq : insert r D' = D := Finset.insert_erase hr
    have hρr0 : 0 ≤ ρ r := hρ0 r hr
    have hρD'0 : ∀ q ∈ D', 0 ≤ ρ q := fun q hq => hρ0 q (Finset.mem_of_mem_erase hq)
    have hρD'1 : ∀ q ∈ D', ρ q < 1 := fun q hq => hρ1 q (Finset.mem_of_mem_erase hq)
    set S₀ := S.filter (fun i => e i r = 0)
    set S₁ := S.filter (fun i => e i r = 1)
    have hdisj : Disjoint S₀ S₁ := by
      rw [Finset.disjoint_left]
      intro i hi0 hi1
      have h0 : e i r = 0 := (Finset.mem_filter.mp hi0).2
      have h1 : e i r = 1 := (Finset.mem_filter.mp hi1).2
      omega
    have hunion : S = S₀ ∪ S₁ := by
      ext i
      simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi
        have hle := he_cap i hi
        by_cases h0 : e i r = 0
        · exact Or.inl ⟨hi, h0⟩
        · exact Or.inr ⟨hi, by omega⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hS0_le : ∑ i ∈ S₀, ∏ q ∈ D, (ρ q) ^ (e i q) ≤ ∏ q ∈ D', (1 / (1 - ρ q)) := by
      have hcongr : ∑ i ∈ S₀, ∏ q ∈ D, (ρ q) ^ (e i q) = ∑ i ∈ S₀, ∏ q ∈ D', (ρ q) ^ (e i q) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h0 : e i r = 0 := (Finset.mem_filter.mp hi).2
        rw [← hD_eq, Finset.prod_insert hr_not, h0, pow_zero, one_mul]
      rw [hcongr]
      apply sum_prod_pow_le_prod_geom_of_injOn D' S₀ e _ ρ hρD'0 hρD'1
      intro i hi j hj hEq
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      apply he_inj i hi'.1 j hj'.1
      intro q hq
      by_cases hqr : q = r
      · subst hqr; rw [hi'.2, hj'.2]
      · exact hEq q (Finset.mem_erase.mpr ⟨hqr, hq⟩)
    have hS1_le : ∑ i ∈ S₁, ∏ q ∈ D, (ρ q) ^ (e i q) ≤ ρ r * ∏ q ∈ D', (1 / (1 - ρ q)) := by
      have hcongr :
          ∑ i ∈ S₁, ∏ q ∈ D, (ρ q) ^ (e i q) = ρ r * ∑ i ∈ S₁, ∏ q ∈ D', (ρ q) ^ (e i q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have h1 : e i r = 1 := (Finset.mem_filter.mp hi).2
        rw [← hD_eq, Finset.prod_insert hr_not, h1, pow_one]
      rw [hcongr]
      apply mul_le_mul_of_nonneg_left _ hρr0
      apply sum_prod_pow_le_prod_geom_of_injOn D' S₁ e _ ρ hρD'0 hρD'1
      intro i hi j hj hEq
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      apply he_inj i hi'.1 j hj'.1
      intro q hq
      by_cases hqr : q = r
      · subst hqr; rw [hi'.2, hj'.2]
      · exact hEq q (Finset.mem_erase.mpr ⟨hqr, hq⟩)
    have hrhs :
        ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) =
          (1 + ρ r) * ∏ q ∈ D', (1 / (1 - ρ q)) := by
      rw [← hD_eq, Finset.prod_insert hr_not, if_pos rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      have hne : q ≠ r := (Finset.mem_erase.mp hq).1
      rw [if_neg hne]
    rw [hunion, Finset.sum_union hdisj, hrhs]
    linarith
  · have hrhs :
        ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) =
          ∏ q ∈ D, (1 / (1 - ρ q)) := by
      apply Finset.prod_congr rfl
      intro q hq
      have hne : q ≠ r := fun heq => hr (heq ▸ hq)
      rw [if_neg hne]
    rw [hrhs]
    exact sum_prod_pow_le_prod_geom_of_injOn D S e he_inj ρ hρ0 hρ1

/-! ### Exact Rational Rankin Tail Inequalities (`P_cut = 16^4 + 3 = 65539`) -/

/-- For any `p ≥ 1` and `m ≥ 2`, `∑_{j ≤ m} p^j < (p + 1)^m`. -/
lemma geom_sum_succ_lt_succ_pow {p m : ℕ} (hp : 1 ≤ p) (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range (m + 1), p ^ j < (p + 1) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      have hsq1 : p ^ (1 + 1) = p * p := by ring
      have hsq2 : (p + 1) ^ (1 + 1) = (p + 1) * (p + 1) := by ring
      rw [hsq1, hsq2]
      nlinarith
    · have hih := ih (by omega)
      have hstep :
          ∑ j ∈ Finset.range (k + 2), p ^ j =
            p * (∑ j ∈ Finset.range (k + 1), p ^ j) + 1 := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_succ']
      have hpow_ge : 1 ≤ (p + 1) ^ k := Nat.one_le_pow _ _ (by omega)
      rw [hstep, pow_succ']
      nlinarith

/-- For every `p ≥ 65539` (`16^4 + 3`), `(p - 1)^2 ≥ 16^4 * (p + 1)`. -/
@[ualbf_core_theorem]
lemma pred_sq_ge_sixteen_pow_four_mul_succ {p : ℕ} (hp : 65539 ≤ p) :
    16 ^ 4 * (p + 1) ≤ (p - 1) ^ 2 := by
  have hp1 : 1 ≤ p := by omega
  zify [hp1]
  nlinarith

/-- For every `p ≥ 65539` (`16^4 + 3`), `(p - 1)^4 ≥ 16^12 * (p + 1)`. -/
@[ualbf_core_theorem]
lemma pred_pow_four_ge_sixteen_pow_twelve_mul_succ {p : ℕ} (hp : 65539 ≤ p) :
    16 ^ 12 * (p + 1) ≤ (p - 1) ^ 4 := by
  have hsq : 16 ^ 4 * (p + 1) ≤ (p - 1) ^ 2 := pred_sq_ge_sixteen_pow_four_mul_succ hp
  have hsq2 : 16 ^ 8 ≤ (p - 1) ^ 2 := by
    have h1 : 16 ^ 4 ≤ p - 1 := by omega
    calc 16 ^ 8 = (16 ^ 4) ^ 2 := by norm_num
      _ ≤ (p - 1) ^ 2 := Nat.pow_le_pow_left h1 2
  calc 16 ^ 12 * (p + 1) = 16 ^ 8 * (16 ^ 4 * (p + 1)) := by ring
    _ ≤ (p - 1) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hsq2 hsq
    _ = (p - 1) ^ 4 := by ring

/-- Exact rational Rankin term bound: if `p ≥ 65539`, `r ≥ 3`, `s < (p + 1)^(r - 1)`,
    `s = ∏ q ∈ D, q^(e q)`, and `1 ≤ (q : ℚ) * (ρ q)^(4 * (r - 1))` for all `q ∈ D`,
    then `1 / (p - 1) ≤ (1 / 4096) * ∏ q ∈ D, (ρ q)^(e q)`. -/
@[ualbf_core_theorem]
theorem inv_pred_le_rankin_prod {p r s : ℕ} {D : Finset ℕ} {e : ℕ → ℕ} {ρ : ℕ → ℚ}
    (hp : 65539 ≤ p) (hr : 3 ≤ r)
    (hs_pos : 0 < s) (hs_lt : s < (p + 1) ^ (r - 1))
    (hs_eq : s = ∏ q ∈ D, q ^ (e q))
    (hρ0 : ∀ q ∈ D, 0 ≤ ρ q)
    (hρ_spec : ∀ q ∈ D, (1 : ℚ) ≤ (q : ℚ) * (ρ q) ^ (4 * (r - 1))) :
    (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / 4096 : ℚ) * ∏ q ∈ D, (ρ q) ^ (e q) := by
  set d : ℕ := 4 * (r - 1)
  have hd_pos : 0 < d := by omega
  have hd_ne : d ≠ 0 := by omega
  have hp_sub_pos : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (65539 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hlhs_nn : (0 : ℚ) ≤ 1 / ((p : ℚ) - 1) := by positivity
  have hprod_nn : (0 : ℚ) ≤ ∏ q ∈ D, (ρ q) ^ (e q) :=
    Finset.prod_nonneg (fun q hq => pow_nonneg (hρ0 q hq) (e q))
  have hrhs_nn : (0 : ℚ) ≤ (1 / 4096 : ℚ) * ∏ q ∈ D, (ρ q) ^ (e q) := by positivity
  rw [← pow_le_pow_iff_left₀ hlhs_nn hrhs_nn hd_ne]
  -- Step 1: (p - 1)^d ≥ 4096^d * s
  have hpow4 : 16 ^ 12 * (p + 1) ≤ (p - 1) ^ 4 :=
    pred_pow_four_ge_sixteen_pow_twelve_mul_succ hp
  have hpow_nat : 4096 ^ d * s ≤ (p - 1) ^ d := by
    have h1 : (16 ^ 12 * (p + 1)) ^ (r - 1) ≤ ((p - 1) ^ 4) ^ (r - 1) :=
      Nat.pow_le_pow_left hpow4 (r - 1)
    have h2 : ((p - 1) ^ 4) ^ (r - 1) = (p - 1) ^ d := by rw [← pow_mul]
    have h3 : (16 ^ 12 * (p + 1)) ^ (r - 1) = 4096 ^ d * (p + 1) ^ (r - 1) := by
      rw [mul_pow]
      congr 1
      have h16 : (16 ^ 12 : ℕ) = 4096 ^ 4 := by norm_num
      rw [h16, ← pow_mul]
    rw [h2, h3] at h1
    exact le_trans (Nat.mul_le_mul_left _ hs_lt.le) h1
  have hpow_q : (4096 : ℚ) ^ d * (s : ℚ) ≤ ((p : ℚ) - 1) ^ d := by
    have hp1 : 1 ≤ p := by omega
    have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hpow_nat
  -- Step 2: 1 ≤ (s : ℚ) * (∏ q ∈ D, (ρ q)^(e q))^d
  have hmul_ge1 : (1 : ℚ) ≤ (s : ℚ) * (∏ q ∈ D, (ρ q) ^ (e q)) ^ d := by
    have hs_cast : (s : ℚ) = ∏ q ∈ D, (q : ℚ) ^ (e q) := by
      rw [hs_eq]
      push_cast
      rfl
    rw [hs_cast, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have h1 : (1 : ℚ) = ∏ _q ∈ D, (1 : ℚ) := by simp
    rw [h1]
    apply Finset.prod_le_prod (fun _ _ => by norm_num)
    intro q hq
    rw [← pow_mul, mul_comm (e q) d, pow_mul, ← mul_pow]
    exact one_le_pow₀ (hρ_spec q hq)
  -- Step 3: combine
  have hs_q_pos : (0 : ℚ) < (s : ℚ) := Nat.cast_pos.mpr hs_pos
  have h4096_pos : (0 : ℚ) < (4096 : ℚ) ^ d := by positivity
  have hden_pos : (0 : ℚ) < (4096 : ℚ) ^ d * (s : ℚ) := mul_pos h4096_pos hs_q_pos
  calc ((1 : ℚ) / ((p : ℚ) - 1)) ^ d
      = 1 / ((p : ℚ) - 1) ^ d := by rw [div_pow, one_pow]
    _ ≤ 1 / ((4096 : ℚ) ^ d * (s : ℚ)) :=
        div_le_div_of_nonneg_left one_pos.le hden_pos hpow_q
    _ ≤ ((s : ℚ) * (∏ q ∈ D, (ρ q) ^ (e q)) ^ d) / ((4096 : ℚ) ^ d * (s : ℚ)) :=
        div_le_div_of_nonneg_right hmul_ge1 hden_pos.le
    _ = ((1 / 4096 : ℚ) * ∏ q ∈ D, (ρ q) ^ (e q)) ^ d := by
        rw [mul_pow, div_pow, one_pow]
        have hs_ne : (s : ℚ) ≠ 0 := ne_of_gt hs_q_pos
        have h4_ne : (4096 : ℚ) ^ d ≠ 0 := ne_of_gt h4096_pos
        field_simp


end NumberTheory.RationalBounds
