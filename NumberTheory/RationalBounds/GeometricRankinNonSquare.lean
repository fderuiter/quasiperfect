import Mathlib.Data.Fintype.Pi
import NumberTheory.RationalBounds.GeometricRankin

/-!
# Non-Square Multi-Variable Geometric-Series Bounds (Layer 1)

Pure `NumberTheory` module with zero `Quasiperfect` imports and zero `IsQuasiperfect`
hypotheses. Tightens `sum_prod_pow_le_prod_geom_cap_one_of_injOn` from
`NumberTheory.RationalBounds.GeometricRankin` by subtracting the all-even (square)
subseries `∏ q ∈ D, (if q = r then 1 else 1 / (1 - (ρ q)^2))` whenever every exponent
vector `e i` has at least one odd coordinate in `D`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace NumberTheory.RationalBounds

open Finset

/-! ### Helper Inequalities for Subtracting the All-Even Subseries -/

/-- Exact partial sum of even powers `∑_{k < M} r^(2k) ≤ 1 / (1 - r^2)` for `0 ≤ r < 1`. -/
lemma geom_even_sum_range_le_inv {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    ∑ k ∈ Finset.range M, r ^ (2 * k) ≤ 1 / (1 - r ^ 2) := by
  have hr20 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr21 : r ^ 2 < 1 := by nlinarith
  have h := geom_sum_range_le_inv hr20 hr21 M
  simpa [pow_mul] using h

/-- Splitting `∑_{k < 2M} r^k` into even and odd indices:
    `∑_{k < 2M} r^k - ∑_{k < M} r^(2k) = r * ∑_{k < M} r^(2k)`. -/
lemma geom_sum_two_mul_sub_even (r : ℚ) (M : ℕ) :
    (∑ k ∈ Finset.range (2 * M), r ^ k) - (∑ k ∈ Finset.range M, r ^ (2 * k)) =
      r * ∑ k ∈ Finset.range M, r ^ (2 * k) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = 2 * M + 2 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    rw [mul_add]
    have hpow : r ^ (2 * M + 1) = r * r ^ (2 * M) := by rw [pow_succ']
    linarith

/-- Product-difference monotonicity: if `0 ≤ B q ≤ B* q` and
    `0 ≤ A q - B q ≤ A* q - B* q` for every `q ∈ D`, then
    `∏ q ∈ D, A q - ∏ q ∈ D, B q ≤ ∏ q ∈ D, A* q - ∏ q ∈ D, B* q`. -/
lemma prod_sub_prod_le_of_le {α : Type*} [DecidableEq α] (D : Finset α)
    (A B Astar Bstar : α → ℚ)
    (hB0 : ∀ q ∈ D, 0 ≤ B q)
    (hBle : ∀ q ∈ D, B q ≤ Bstar q)
    (hd0 : ∀ q ∈ D, 0 ≤ A q - B q)
    (hdle : ∀ q ∈ D, A q - B q ≤ Astar q - Bstar q) :
    (∏ q ∈ D, A q) - (∏ q ∈ D, B q) ≤ (∏ q ∈ D, Astar q) - (∏ q ∈ D, Bstar q) := by
  induction D using Finset.induction with
  | empty => simp
  | @insert a D ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    have hBa0 : 0 ≤ B a := hB0 a (Finset.mem_insert_self a D)
    have hBale : B a ≤ Bstar a := hBle a (Finset.mem_insert_self a D)
    have hda0 : 0 ≤ A a - B a := hd0 a (Finset.mem_insert_self a D)
    have hdale : A a - B a ≤ Astar a - Bstar a := hdle a (Finset.mem_insert_self a D)
    have hBD0 : ∀ q ∈ D, 0 ≤ B q := fun q hq => hB0 q (Finset.mem_insert_of_mem hq)
    have hBDle : ∀ q ∈ D, B q ≤ Bstar q := fun q hq => hBle q (Finset.mem_insert_of_mem hq)
    have hdD0 : ∀ q ∈ D, 0 ≤ A q - B q := fun q hq => hd0 q (Finset.mem_insert_of_mem hq)
    have hdDle : ∀ q ∈ D, A q - B q ≤ Astar q - Bstar q :=
      fun q hq => hdle q (Finset.mem_insert_of_mem hq)
    have hP_nn : 0 ≤ ∏ q ∈ D, A q :=
      Finset.prod_nonneg fun q hq => by linarith [hBD0 q hq, hdD0 q hq]
    have hP_le : ∏ q ∈ D, A q ≤ ∏ q ∈ D, Astar q :=
      Finset.prod_le_prod (fun q hq => by linarith [hBD0 q hq, hdD0 q hq])
        (fun q hq => by linarith [hBDle q hq, hdDle q hq])
    have hQ_le_P : ∏ q ∈ D, B q ≤ ∏ q ∈ D, A q :=
      Finset.prod_le_prod hBD0 (fun q hq => by linarith [hdD0 q hq])
    have hih := ih hBD0 hBDle hdD0 hdDle
    have hterm1 : (A a - B a) * (∏ q ∈ D, A q) ≤ (Astar a - Bstar a) * (∏ q ∈ D, Astar q) :=
      mul_le_mul hdale hP_le hP_nn (le_trans hda0 hdale)
    have hterm2 : B a * ((∏ q ∈ D, A q) - (∏ q ∈ D, B q)) ≤
        Bstar a * ((∏ q ∈ D, Astar q) - (∏ q ∈ D, Bstar q)) :=
      mul_le_mul hBale hih (by linarith) (le_trans hBa0 hBale)
    linarith

/-! ### Non-All-Even Multi-Variable Geometric-Series Bounds -/

/-- Non-all-even multi-variable geometric-series bound over a finite index set `D`:
    when `e : ι → α → ℕ` is injective on `S` restricted to `D` and every `i ∈ S`
    has at least one coordinate `q ∈ D` with odd exponent `e i q % 2 = 1`, we can
    subtract the all-even subseries `∏ q ∈ D, 1 / (1 - (ρ q)^2)`. -/
@[ualbf_core_theorem]
theorem sum_prod_pow_le_prod_geom_non_all_even_of_injOn
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset α) (S : Finset ι) (e : ι → α → ℕ)
    (he_inj : ∀ i ∈ S, ∀ j ∈ S, (∀ q ∈ D, e i q = e j q) → i = j)
    (he_odd : ∀ i ∈ S, ∃ q ∈ D, e i q % 2 = 1)
    (ρ : α → ℚ) (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤
      (∏ q ∈ D, (1 / (1 - ρ q))) - (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) := by
  set M : ℕ := S.sup (fun i => D.sup (fun q => e i q)) / 2 + 1
  let f : ι → (∀ _ : D, ℕ) := fun i q => e i q.1
  let T_all : Finset (∀ _ : D, ℕ) := Fintype.piFinset (fun _ : D => Finset.range (2 * M))
  let T_even : Finset (∀ _ : D, ℕ) :=
    Fintype.piFinset (fun _ : D => (Finset.range M).image (fun k => 2 * k))
  have hf_inj : Set.InjOn f S := by
    intro i hi j hj hEq
    apply he_inj i hi j hj
    intro q hq
    exact congr_fun hEq ⟨q, hq⟩
  have hS_sub_all : S.image f ⊆ T_all := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    rw [Fintype.mem_piFinset]
    intro q
    rw [Finset.mem_range]
    have hq_le : e i q.1 ≤ D.sup (fun x => e i x) := Finset.le_sup (f := fun x => e i x) q.2
    have hi_le : D.sup (fun x => e i x) ≤ S.sup (fun j => D.sup (fun x => e j x)) :=
      Finset.le_sup (f := fun j => D.sup (fun x => e j x)) hi
    dsimp only [f]
    omega
  have hT_even_sub : T_even ⊆ T_all := by
    intro v hv
    rw [Fintype.mem_piFinset] at hv ⊢
    intro q
    obtain ⟨k, hk, hvk⟩ := Finset.mem_image.mp (hv q)
    rw [Finset.mem_range] at hk ⊢
    omega
  have hdisj : Disjoint (S.image f) T_even := by
    rw [Finset.disjoint_left]
    intro v hvS hvE
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hvS
    obtain ⟨q, hq, hodd⟩ := he_odd i hi
    rw [Fintype.mem_piFinset] at hvE
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (hvE ⟨q, hq⟩)
    dsimp only [f] at hk
    omega
  have hS_sub_sdiff : S.image f ⊆ T_all \ T_even :=
    Finset.subset_sdiff.mpr ⟨hS_sub_all, hdisj⟩
  have hsum_img :
      ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) =
        ∑ v ∈ S.image f, ∏ q : D, (ρ q.1) ^ (v q) := by
    rw [Finset.sum_image (fun a ha b hb hab => hf_inj ha hb hab)]
    apply Finset.sum_congr rfl
    intro i _
    exact (Finset.prod_coe_sort D (fun q => (ρ q) ^ (e i q))).symm
  have hterm_nn : ∀ v ∈ T_all \ T_even, (0 : ℚ) ≤ ∏ q : D, (ρ q.1) ^ (v q) :=
    fun v _ => Finset.prod_nonneg fun q _ => pow_nonneg (hρ0 q.1 q.2) (v q)
  have hle_sdiff :
      ∑ v ∈ S.image f, ∏ q : D, (ρ q.1) ^ (v q) ≤
        ∑ v ∈ T_all \ T_even, ∏ q : D, (ρ q.1) ^ (v q) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub_sdiff (fun v hv _ => hterm_nn v hv)
  have hsdiff_eq :
      ∑ v ∈ T_all \ T_even, ∏ q : D, (ρ q.1) ^ (v q) =
        (∑ v ∈ T_all, ∏ q : D, (ρ q.1) ^ (v q)) -
          (∑ v ∈ T_even, ∏ q : D, (ρ q.1) ^ (v q)) := by
    have hadd := Finset.sum_sdiff hT_even_sub (f := fun v => ∏ q : D, (ρ q.1) ^ (v q))
    linarith
  have hT_all_eq :
      ∑ v ∈ T_all, ∏ q : D, (ρ q.1) ^ (v q) =
        ∏ q ∈ D, ∑ k ∈ Finset.range (2 * M), (ρ q) ^ k := by
    have h1 :
        (∏ q : D, ∑ k ∈ Finset.range (2 * M), (ρ q.1) ^ k) =
          ∑ v ∈ T_all, ∏ q : D, (ρ q.1) ^ (v q) := by
      exact Finset.prod_univ_sum (t := fun _ : D => Finset.range (2 * M))
        (f := fun (q : D) (k : ℕ) => (ρ q.1) ^ k)
    rw [← h1]
    exact Finset.prod_coe_sort D (fun q => ∑ k ∈ Finset.range (2 * M), (ρ q) ^ k)
  have hT_even_eq :
      ∑ v ∈ T_even, ∏ q : D, (ρ q.1) ^ (v q) =
        ∏ q ∈ D, ∑ k ∈ Finset.range M, (ρ q) ^ (2 * k) := by
    have h1 :
        (∏ q : D, ∑ k ∈ (Finset.range M).image (fun k => 2 * k), (ρ q.1) ^ k) =
          ∑ v ∈ T_even, ∏ q : D, (ρ q.1) ^ (v q) := by
      exact Finset.prod_univ_sum (t := fun _ : D => (Finset.range M).image (fun k => 2 * k))
        (f := fun (q : D) (k : ℕ) => (ρ q.1) ^ k)
    rw [← h1, Finset.prod_coe_sort D (fun q => ∑ k ∈ (Finset.range M).image (fun k => 2 * k), (ρ q) ^ k)]
    apply Finset.prod_congr rfl
    intro q _
    rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  have hprod_le :
      (∏ q ∈ D, ∑ k ∈ Finset.range (2 * M), (ρ q) ^ k) -
        (∏ q ∈ D, ∑ k ∈ Finset.range M, (ρ q) ^ (2 * k)) ≤
        (∏ q ∈ D, (1 / (1 - ρ q))) - (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) := by
    apply prod_sub_prod_le_of_le D
    · intro q hq
      exact Finset.sum_nonneg fun k _ => pow_nonneg (hρ0 q hq) (2 * k)
    · intro q hq
      exact geom_even_sum_range_le_inv (hρ0 q hq) (hρ1 q hq) M
    · intro q hq
      rw [geom_sum_two_mul_sub_even]
      exact mul_nonneg (hρ0 q hq) (Finset.sum_nonneg fun k _ => pow_nonneg (hρ0 q hq) (2 * k))
    · intro q hq
      rw [geom_sum_two_mul_sub_even]
      have h1 : 1 - ρ q ≠ 0 := by linarith [hρ1 q hq]
      have h2 : 1 - (ρ q) ^ 2 ≠ 0 := by nlinarith [hρ0 q hq, hρ1 q hq]
      have hdiff_star :
          1 / (1 - ρ q) - 1 / (1 - (ρ q) ^ 2) = ρ q * (1 / (1 - (ρ q) ^ 2)) := by
        field_simp
        ring
      rw [hdiff_star]
      exact mul_le_mul_of_nonneg_left
        (geom_even_sum_range_le_inv (hρ0 q hq) (hρ1 q hq) M) (hρ0 q hq)
  calc ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q)
      = ∑ v ∈ S.image f, ∏ q : D, (ρ q.1) ^ (v q) := hsum_img
    _ ≤ ∑ v ∈ T_all \ T_even, ∏ q : D, (ρ q.1) ^ (v q) := hle_sdiff
    _ = (∏ q ∈ D, ∑ k ∈ Finset.range (2 * M), (ρ q) ^ k) -
          (∏ q ∈ D, ∑ k ∈ Finset.range M, (ρ q) ^ (2 * k)) := by
        rw [hsdiff_eq, hT_all_eq, hT_even_eq]
    _ ≤ (∏ q ∈ D, (1 / (1 - ρ q))) - (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) := hprod_le

/-- Non-all-even multi-variable geometric-series bound with a single binary-capped
    coordinate `r`: when `e i r ≤ 1` and every `i ∈ S` has at least one odd coordinate
    `q ∈ D` (`e i q % 2 = 1`), the all-even square subseries
    `∏ q ∈ D, (if q = r then 1 else 1 / (1 - (ρ q)^2))` is subtracted from the
    geometric bound `∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q))`. -/
@[ualbf_core_theorem]
theorem sum_prod_pow_le_prod_geom_cap_one_non_all_even_of_injOn
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset α) (r : α) (S : Finset ι) (e : ι → α → ℕ)
    (he_inj : ∀ i ∈ S, ∀ j ∈ S, (∀ q ∈ D, e i q = e j q) → i = j)
    (he_cap : ∀ i ∈ S, e i r ≤ 1)
    (he_odd : ∀ i ∈ S, ∃ q ∈ D, e i q % 2 = 1)
    (ρ : α → ℚ) (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤
      (∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q))) -
        (∏ q ∈ D, (if q = r then 1 else 1 / (1 - (ρ q) ^ 2))) := by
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
    have hS0_le :
        ∑ i ∈ S₀, ∏ q ∈ D, (ρ q) ^ (e i q) ≤
          (∏ q ∈ D', (1 / (1 - ρ q))) - (∏ q ∈ D', (1 / (1 - (ρ q) ^ 2))) := by
      have hcongr : ∑ i ∈ S₀, ∏ q ∈ D, (ρ q) ^ (e i q) = ∑ i ∈ S₀, ∏ q ∈ D', (ρ q) ^ (e i q) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h0 : e i r = 0 := (Finset.mem_filter.mp hi).2
        rw [← hD_eq, Finset.prod_insert hr_not, h0, pow_zero, one_mul]
      rw [hcongr]
      apply sum_prod_pow_le_prod_geom_non_all_even_of_injOn D' S₀ e _ _ ρ hρD'0 hρD'1
      · intro i hi j hj hEq
        have hi' := Finset.mem_filter.mp hi
        have hj' := Finset.mem_filter.mp hj
        apply he_inj i hi'.1 j hj'.1
        intro q hq
        by_cases hqr : q = r
        · subst hqr; rw [hi'.2, hj'.2]
        · exact hEq q (Finset.mem_erase.mpr ⟨hqr, hq⟩)
      · intro i hi
        have hi' := Finset.mem_filter.mp hi
        obtain ⟨q, hq, hodd⟩ := he_odd i hi'.1
        have hne : q ≠ r := by
          intro hqr
          subst hqr
          omega
        exact ⟨q, Finset.mem_erase.mpr ⟨hne, hq⟩, hodd⟩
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
    have hrhs1 :
        ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) =
          (1 + ρ r) * ∏ q ∈ D', (1 / (1 - ρ q)) := by
      rw [← hD_eq, Finset.prod_insert hr_not, if_pos rfl]
      congr 1
      apply Finset.prod_congr rfl
      intro q hq
      rw [if_neg (Finset.mem_erase.mp hq).1]
    have hrhs2 :
        ∏ q ∈ D, (if q = r then (1 : ℚ) else 1 / (1 - (ρ q) ^ 2)) =
          ∏ q ∈ D', (1 / (1 - (ρ q) ^ 2)) := by
      rw [← hD_eq, Finset.prod_insert hr_not, if_pos rfl, one_mul]
      apply Finset.prod_congr rfl
      intro q hq
      rw [if_neg (Finset.mem_erase.mp hq).1]
    rw [hunion, Finset.sum_union hdisj, hrhs1, hrhs2]
    linarith
  · have hrhs1 :
        ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) =
          ∏ q ∈ D, (1 / (1 - ρ q)) := by
      apply Finset.prod_congr rfl
      intro q hq
      have hne : q ≠ r := fun heq => hr (heq ▸ hq)
      rw [if_neg hne]
    have hrhs2 :
        ∏ q ∈ D, (if q = r then (1 : ℚ) else 1 / (1 - (ρ q) ^ 2)) =
          ∏ q ∈ D, (1 / (1 - (ρ q) ^ 2)) := by
      apply Finset.prod_congr rfl
      intro q hq
      have hne : q ≠ r := fun heq => hr (heq ▸ hq)
      rw [if_neg hne]
    rw [hrhs1, hrhs2]
    exact sum_prod_pow_le_prod_geom_non_all_even_of_injOn D S e he_inj he_odd ρ hρ0 hρ1

end NumberTheory.RationalBounds
