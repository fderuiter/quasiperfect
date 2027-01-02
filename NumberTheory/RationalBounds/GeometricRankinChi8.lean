import Mathlib.Data.Fintype.Pi
import NumberTheory.RationalBounds.GeometricRankinNonSquare

/-!
# Character-Filtered (`χ_8`) Non-Square Geometric-Series Bounds (Layer 1)

Pure `NumberTheory` module with zero `Quasiperfect` imports and zero `IsQuasiperfect`
hypotheses. Tightens `NumberTheory.RationalBounds.GeometricRankinNonSquare` when every
exponent vector `e i` also satisfies a multiplicative `{±1}` character constraint
`∏ q ∈ D, (χ q) ^ (e i q) = 1` (used for `χ_8` on `r ≡ 1 (mod 4)` buckets where
`σ(p^(r - 1)) ≡ 1 (mod 8)`).

Using the parity decomposition `v q = 2 * k q + ε q` (`ε : D → Fin 2`), the proof is
purely algebraic over `ℚ` with zero real analysis or limits.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace NumberTheory.RationalBounds

open Finset

private lemma chi_sq_eq_one {c : ℚ} (hc : c = 1 ∨ c = -1) : c ^ 2 = 1 := by
  rcases hc with rfl | rfl <;> norm_num

private lemma chi_pow_two_mul_add {c : ℚ} (hc : c = 1 ∨ c = -1) (k ε : ℕ) :
    c ^ (2 * k + ε) = c ^ ε := by
  rw [pow_add, pow_mul, chi_sq_eq_one hc, one_pow, one_mul]

private lemma sum_fin2_prod {α : Type*} [DecidableEq α] (D : Finset α) (f : α → ℚ) :
    ∑ ε : (∀ _ : D, Fin 2), ∏ q : D, (f q.1) ^ (ε q).1 = ∏ q ∈ D, (1 + f q) := by
  have h1 :
      (∏ q : D, ∑ b ∈ (Finset.univ : Finset (Fin 2)), (f q.1) ^ b.1) =
        ∑ ε ∈ Fintype.piFinset (fun _ : D => (Finset.univ : Finset (Fin 2))),
          ∏ q : D, (f q.1) ^ (ε q).1 :=
    Finset.prod_univ_sum (t := fun _ : D => (Finset.univ : Finset (Fin 2)))
      (f := fun (q : D) (b : Fin 2) => (f q.1) ^ b.1)
  have hpi :
      Fintype.piFinset (fun _ : D => (Finset.univ : Finset (Fin 2))) = Finset.univ := by
    ext ε; simp
  rw [hpi] at h1
  rw [← h1]
  have hcoe := Finset.prod_coe_sort D (fun q => 1 + f q)
  rw [← hcoe]
  apply Finset.prod_congr rfl
  intro q _
  have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h2]
  simp

private lemma sum_parity_chi_filter {α : Type*} [DecidableEq α] (D : Finset α)
    (χ ρ : α → ℚ) (hχ : ∀ q ∈ D, χ q = 1 ∨ χ q = -1) (σ : ℚ) (hσ : σ = 1 ∨ σ = -1) :
    ∑ ε ∈ (Finset.univ : Finset (∀ _ : D, Fin 2)).filter
        (fun ε => ∏ q : D, (χ q.1) ^ (ε q).1 = σ),
      ∏ q : D, (ρ q.1) ^ (ε q).1 =
      (1 / 2 : ℚ) * ((∏ q ∈ D, (1 + ρ q)) + σ * (∏ q ∈ D, (1 + χ q * ρ q))) := by
  have hchi_val : ∀ ε : (∀ _ : D, Fin 2),
      (∏ q : D, (χ q.1) ^ (ε q).1) = 1 ∨ (∏ q : D, (χ q.1) ^ (ε q).1) = -1 := by
    intro ε
    have hprod_mem : ∀ (s : Finset D),
        (∏ q ∈ s, (χ q.1) ^ (ε q).1) = 1 ∨ (∏ q ∈ s, (χ q.1) ^ (ε q).1) = -1 := by
      intro s
      induction s using Finset.induction with
      | empty => left; simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha_val : (χ a.1) ^ (ε a).1 = 1 ∨ (χ a.1) ^ (ε a).1 = -1 := by
          rcases hχ a.1 a.2 with h1 | h1
          · left; rw [h1, one_pow]
          · match ε a with
            | ⟨0, _⟩ => left; simp
            | ⟨1, _⟩ => right; simp [h1]
        rcases ha_val with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
    exact hprod_mem Finset.univ
  have hsum_ind :
      ∑ ε ∈ (Finset.univ : Finset (∀ _ : D, Fin 2)).filter
          (fun ε => ∏ q : D, (χ q.1) ^ (ε q).1 = σ),
        ∏ q : D, (ρ q.1) ^ (ε q).1 =
      ∑ ε : (∀ _ : D, Fin 2),
        ((1 / 2 : ℚ) * (1 + σ * ∏ q : D, (χ q.1) ^ (ε q).1)) * ∏ q : D, (ρ q.1) ^ (ε q).1 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro ε _
    rcases hchi_val ε with hc | hc <;> rcases hσ with hs | hs
    · rw [hc, hs, if_pos rfl]; ring
    · rw [hc, hs, if_neg (by norm_num)]; ring
    · rw [hc, hs, if_neg (by norm_num)]; ring
    · rw [hc, hs, if_pos rfl]; ring
  rw [hsum_ind]
  have hsplit :
      ∑ ε : (∀ _ : D, Fin 2),
        ((1 / 2 : ℚ) * (1 + σ * ∏ q : D, (χ q.1) ^ (ε q).1)) * ∏ q : D, (ρ q.1) ^ (ε q).1 =
      (1 / 2 : ℚ) * ((∑ ε : (∀ _ : D, Fin 2), ∏ q : D, (ρ q.1) ^ (ε q).1) +
        σ * (∑ ε : (∀ _ : D, Fin 2), ∏ q : D, (χ q.1 * ρ q.1) ^ (ε q).1)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ε _
    have hmul :
        (∏ q : D, (χ q.1) ^ (ε q).1) * (∏ q : D, (ρ q.1) ^ (ε q).1) =
          ∏ q : D, (χ q.1 * ρ q.1) ^ (ε q).1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro q _
      exact (mul_pow (χ q.1) (ρ q.1) (ε q).1).symm
    rw [← hmul]; ring
  rw [hsplit, sum_fin2_prod D ρ, sum_fin2_prod D (fun q => χ q * ρ q)]

private lemma prod_one_add_div_one_sub_sq {α : Type*} [DecidableEq α] (D : Finset α)
    (c ρ : α → ℚ) (hc : ∀ q ∈ D, c q = 1 ∨ c q = -1)
    (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    (∏ q ∈ D, (1 + c q * ρ q)) * (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) =
      ∏ q ∈ D, (1 / (1 - c q * ρ q)) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have h0 := hρ0 q hq
  have h1 := hρ1 q hq
  rcases hc q hq with hcq | hcq
  · rw [hcq, one_mul]
    have hne1 : 1 - ρ q ≠ 0 := by linarith
    have hne2 : 1 - (ρ q) ^ 2 ≠ 0 := by nlinarith
    field_simp; ring
  · rw [hcq, neg_one_mul]
    have hne1 : 1 - -(ρ q) ≠ 0 := by linarith
    have hne2 : 1 - (ρ q) ^ 2 ≠ 0 := by nlinarith
    field_simp; ring

private lemma sum_parity_block_le {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset α) (S : Finset ι) (e : ι → α → ℕ)
    (he_inj : ∀ i ∈ S, ∀ j ∈ S, (∀ q ∈ D, e i q = e j q) → i = j)
    (E : Finset (∀ _ : D, Fin 2))
    (hE : ∀ i ∈ S, (fun q : D => (⟨e i q.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ∈ E)
    (ρ : α → ℚ) (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤
      (∑ ε ∈ E, ∏ q : D, (ρ q.1) ^ (ε q).1) * ∏ q ∈ D, (1 / (1 - (ρ q) ^ 2)) := by
  set M : ℕ := S.sup (fun i => D.sup (fun q => e i q)) / 2 + 1
  let K : Finset (∀ _ : D, ℕ) := Fintype.piFinset (fun _ : D => Finset.range M)
  let g : ι → (∀ _ : D, Fin 2) × (∀ _ : D, ℕ) :=
    fun i => (fun q : D => ⟨e i q.1 % 2, Nat.mod_lt _ (by decide)⟩, fun q : D => e i q.1 / 2)
  have hg_inj : Set.InjOn g S := by
    intro i hi j hj hEq
    apply he_inj i hi j hj
    intro q hq
    have h1 := congr_arg Prod.fst hEq
    have h2 := congr_arg Prod.snd hEq
    have hm : e i q % 2 = e j q % 2 := congr_arg Fin.val (congr_fun h1 ⟨q, hq⟩)
    have hd : e i q / 2 = e j q / 2 := congr_fun h2 ⟨q, hq⟩
    omega
  have hS_sub : S.image g ⊆ E ×ˢ K := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_product]
    refine ⟨hE i hi, ?_⟩
    rw [Fintype.mem_piFinset]
    intro q
    rw [Finset.mem_range]
    have hq_le : e i q.1 ≤ D.sup (fun x => e i x) := Finset.le_sup (f := fun x => e i x) q.2
    have hi_le : D.sup (fun x => e i x) ≤ S.sup (fun j => D.sup (fun x => e j x)) :=
      Finset.le_sup (f := fun j => D.sup (fun x => e j x)) hi
    dsimp only [g]
    omega
  let w : (∀ _ : D, Fin 2) × (∀ _ : D, ℕ) → ℚ :=
    fun p => (∏ q : D, (ρ q.1) ^ (p.1 q).1) * (∏ q : D, (ρ q.1) ^ (2 * p.2 q))
  have hsum_img : ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) = ∑ p ∈ S.image g, w p := by
    rw [Finset.sum_image (fun a ha b hb hab => hg_inj ha hb hab)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [w, g]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort D (fun q => (ρ q) ^ (e i q))]
    apply Finset.prod_congr rfl
    intro q _
    rw [← pow_add]
    congr 1
    omega
  have hw_nn : ∀ p ∈ E ×ˢ K, 0 ≤ w p := by
    intro p _
    dsimp only [w]
    exact mul_nonneg
      (Finset.prod_nonneg fun q _ => pow_nonneg (hρ0 q.1 q.2) _)
      (Finset.prod_nonneg fun q _ => pow_nonneg (hρ0 q.1 q.2) _)
  have hle_prod : ∑ p ∈ S.image g, w p ≤ ∑ p ∈ E ×ˢ K, w p :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun p hp _ => hw_nn p hp)
  have hprod_sum :
      ∑ p ∈ E ×ˢ K, w p =
        (∑ ε ∈ E, ∏ q : D, (ρ q.1) ^ (ε q).1) * (∑ k ∈ K, ∏ q : D, (ρ q.1) ^ (2 * k q)) := by
    rw [Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ε _
    rw [Finset.mul_sum]
  have hK_eq :
      ∑ k ∈ K, ∏ q : D, (ρ q.1) ^ (2 * k q) = ∏ q ∈ D, ∑ n ∈ Finset.range M, (ρ q) ^ (2 * n) := by
    have h1 :
        (∏ q : D, ∑ n ∈ Finset.range M, (ρ q.1) ^ (2 * n)) =
          ∑ k ∈ K, ∏ q : D, (ρ q.1) ^ (2 * k q) :=
      Finset.prod_univ_sum (t := fun _ : D => Finset.range M)
        (f := fun (q : D) (n : ℕ) => (ρ q.1) ^ (2 * n))
    rw [← h1]
    exact Finset.prod_coe_sort D (fun q => ∑ n ∈ Finset.range M, (ρ q) ^ (2 * n))
  have hK_le : ∏ q ∈ D, ∑ n ∈ Finset.range M, (ρ q) ^ (2 * n) ≤ ∏ q ∈ D, (1 / (1 - (ρ q) ^ 2)) := by
    apply Finset.prod_le_prod
    · intro q hq; exact Finset.sum_nonneg fun n _ => pow_nonneg (hρ0 q hq) _
    · intro q hq; exact geom_even_sum_range_le_inv (hρ0 q hq) (hρ1 q hq) M
  have hE_nn : 0 ≤ ∑ ε ∈ E, ∏ q : D, (ρ q.1) ^ (ε q).1 :=
    Finset.sum_nonneg fun ε _ => Finset.prod_nonneg fun q _ => pow_nonneg (hρ0 q.1 q.2) _
  calc ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q)
      = ∑ p ∈ S.image g, w p := hsum_img
    _ ≤ ∑ p ∈ E ×ˢ K, w p := hle_prod
    _ = (∑ ε ∈ E, ∏ q : D, (ρ q.1) ^ (ε q).1) *
          (∏ q ∈ D, ∑ n ∈ Finset.range M, (ρ q) ^ (2 * n)) := by rw [hprod_sum, hK_eq]
    _ ≤ (∑ ε ∈ E, ∏ q : D, (ρ q.1) ^ (ε q).1) * ∏ q ∈ D, (1 / (1 - (ρ q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hK_le hE_nn

/-- Character-filtered multi-variable geometric-series bound (without non-square exclusion)
    for any target sign `σ ∈ {1, -1}`: if `∏ q ∈ D, (χ q) ^ (e i q) = σ` for all `i ∈ S`, then
    `∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤ (1 / 2) * (∏ 1 / (1 - ρ q) + σ * ∏ 1 / (1 - χ q * ρ q))`. -/
@[ualbf_core_theorem]
theorem sum_prod_pow_le_prod_geom_chi8_sign_of_injOn
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset α) (S : Finset ι) (e : ι → α → ℕ)
    (he_inj : ∀ i ∈ S, ∀ j ∈ S, (∀ q ∈ D, e i q = e j q) → i = j)
    (χ : α → ℚ) (hχ : ∀ q ∈ D, χ q = 1 ∨ χ q = -1)
    (σ : ℚ) (hσ : σ = 1 ∨ σ = -1)
    (he_chi : ∀ i ∈ S, ∏ q ∈ D, (χ q) ^ (e i q) = σ)
    (ρ : α → ℚ) (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤
      (1 / 2 : ℚ) *
        ((∏ q ∈ D, (1 / (1 - ρ q))) + σ * (∏ q ∈ D, (1 / (1 - χ q * ρ q)))) := by
  let E := (Finset.univ : Finset (∀ _ : D, Fin 2)).filter
    (fun ε => ∏ q : D, (χ q.1) ^ (ε q).1 = σ)
  have hE : ∀ i ∈ S, (fun q : D => (⟨e i q.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ∈ E := by
    intro i hi
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have h1 := he_chi i hi
    rw [← Finset.prod_coe_sort D (fun q => (χ q) ^ (e i q))] at h1
    rw [← h1]
    apply Finset.prod_congr rfl
    intro q _
    have hdiv : 2 * (e i q.1 / 2) + e i q.1 % 2 = e i q.1 := by omega
    rw [← hdiv, chi_pow_two_mul_add (hχ q.1 q.2)]
  have hle := sum_parity_block_le D S e he_inj E hE ρ hρ0 hρ1
  rw [sum_parity_chi_filter D χ ρ hχ σ hσ] at hle
  have h1 := prod_one_add_div_one_sub_sq D (fun _ => 1) ρ (fun _ _ => Or.inl rfl) hρ0 hρ1
  have h2 := prod_one_add_div_one_sub_sq D χ ρ hχ hρ0 hρ1
  simp only [one_mul] at h1
  have hrhs :
      (1 / 2 : ℚ) * ((∏ q ∈ D, (1 + ρ q)) + σ * (∏ q ∈ D, (1 + χ q * ρ q))) *
          (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) =
        (1 / 2 : ℚ) * ((∏ q ∈ D, (1 / (1 - ρ q))) + σ * (∏ q ∈ D, (1 / (1 - χ q * ρ q)))) := by
    calc (1 / 2 : ℚ) * ((∏ q ∈ D, (1 + ρ q)) + σ * (∏ q ∈ D, (1 + χ q * ρ q))) *
            (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2)))
        = (1 / 2 : ℚ) *
            ((∏ q ∈ D, (1 + ρ q)) * (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) +
              σ * ((∏ q ∈ D, (1 + χ q * ρ q)) * (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))))) := by ring
      _ = (1 / 2 : ℚ) * ((∏ q ∈ D, (1 / (1 - ρ q))) + σ * (∏ q ∈ D, (1 / (1 - χ q * ρ q)))) := by
            rw [h1, h2]
  rwa [hrhs] at hle

/-- Character-filtered non-all-even multi-variable geometric-series bound over `D`:
    when every `i ∈ S` has at least one odd coordinate in `D` AND satisfies
    `∏ q ∈ D, (χ q) ^ (e i q) = 1`, we obtain
    `(1 / 2) * (∏ 1 / (1 - ρ q) + ∏ 1 / (1 - χ q * ρ q)) - ∏ 1 / (1 - (ρ q)^2)`. -/
@[ualbf_core_theorem]
theorem sum_prod_pow_le_prod_geom_chi8_non_all_even_of_injOn
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset α) (S : Finset ι) (e : ι → α → ℕ)
    (he_inj : ∀ i ∈ S, ∀ j ∈ S, (∀ q ∈ D, e i q = e j q) → i = j)
    (he_odd : ∀ i ∈ S, ∃ q ∈ D, e i q % 2 = 1)
    (χ : α → ℚ) (hχ : ∀ q ∈ D, χ q = 1 ∨ χ q = -1)
    (he_chi : ∀ i ∈ S, ∏ q ∈ D, (χ q) ^ (e i q) = 1)
    (ρ : α → ℚ) (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤
      (1 / 2 : ℚ) *
        ((∏ q ∈ D, (1 / (1 - ρ q))) + (∏ q ∈ D, (1 / (1 - χ q * ρ q)))) -
        (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) := by
  let E0 := (Finset.univ : Finset (∀ _ : D, Fin 2)).filter
    (fun ε => ∏ q : D, (χ q.1) ^ (ε q).1 = 1)
  let zeroVec : ∀ _ : D, Fin 2 := fun _ => 0
  let E := E0.erase zeroVec
  have hzero_mem : zeroVec ∈ E0 := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [zeroVec]⟩
  have hE : ∀ i ∈ S, (fun q : D => (⟨e i q.1 % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2)) ∈ E := by
    intro i hi
    rw [Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · intro hEq
      obtain ⟨q, hq, hodd⟩ := he_odd i hi
      have h0 := congr_arg Fin.val (congr_fun hEq ⟨q, hq⟩)
      dsimp only [zeroVec] at h0
      omega
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := he_chi i hi
      rw [← Finset.prod_coe_sort D (fun q => (χ q) ^ (e i q))] at h1
      rw [← h1]
      apply Finset.prod_congr rfl
      intro q _
      have hdiv : 2 * (e i q.1 / 2) + e i q.1 % 2 = e i q.1 := by omega
      rw [← hdiv, chi_pow_two_mul_add (hχ q.1 q.2)]
  have hle := sum_parity_block_le D S e he_inj E hE ρ hρ0 hρ1
  have hsum_erase :
      ∑ ε ∈ E, ∏ q : D, (ρ q.1) ^ (ε q).1 =
        (∑ ε ∈ E0, ∏ q : D, (ρ q.1) ^ (ε q).1) - 1 := by
    have hadd := Finset.add_sum_erase E0 (fun ε => ∏ q : D, (ρ q.1) ^ (ε q).1) hzero_mem
    dsimp only at hadd
    have hzero_val : (∏ q : D, (ρ q.1) ^ (zeroVec q).1) = 1 := by simp [zeroVec]
    rw [hzero_val] at hadd
    linarith
  rw [hsum_erase, sum_parity_chi_filter D χ ρ hχ 1 (Or.inl rfl), one_mul] at hle
  have h1 := prod_one_add_div_one_sub_sq D (fun _ => 1) ρ (fun _ _ => Or.inl rfl) hρ0 hρ1
  have h2 := prod_one_add_div_one_sub_sq D χ ρ hχ hρ0 hρ1
  simp only [one_mul] at h1
  have hrhs :
      ((1 / 2 : ℚ) * ((∏ q ∈ D, (1 + ρ q)) + (∏ q ∈ D, (1 + χ q * ρ q))) - 1) *
          (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) =
        (1 / 2 : ℚ) * ((∏ q ∈ D, (1 / (1 - ρ q))) + (∏ q ∈ D, (1 / (1 - χ q * ρ q)))) -
          (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) := by
    calc ((1 / 2 : ℚ) * ((∏ q ∈ D, (1 + ρ q)) + (∏ q ∈ D, (1 + χ q * ρ q))) - 1) *
            (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2)))
        = (1 / 2 : ℚ) *
            ((∏ q ∈ D, (1 + ρ q)) * (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) +
              (∏ q ∈ D, (1 + χ q * ρ q)) * (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2)))) -
            (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) := by ring
      _ = (1 / 2 : ℚ) * ((∏ q ∈ D, (1 / (1 - ρ q))) + (∏ q ∈ D, (1 / (1 - χ q * ρ q)))) -
            (∏ q ∈ D, (1 / (1 - (ρ q) ^ 2))) := by rw [h1, h2]
  rwa [hrhs] at hle

/-- Character-filtered non-all-even multi-variable geometric-series bound with a single
    binary-capped coordinate `r` (`e i r ≤ 1`). -/
@[ualbf_core_theorem]
theorem sum_prod_pow_le_prod_geom_cap_one_chi8_non_all_even_of_injOn
    {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (D : Finset α) (r : α) (S : Finset ι) (e : ι → α → ℕ)
    (he_inj : ∀ i ∈ S, ∀ j ∈ S, (∀ q ∈ D, e i q = e j q) → i = j)
    (he_cap : ∀ i ∈ S, e i r ≤ 1)
    (he_odd : ∀ i ∈ S, ∃ q ∈ D, e i q % 2 = 1)
    (χ : α → ℚ) (hχ : ∀ q ∈ D, χ q = 1 ∨ χ q = -1)
    (he_chi : ∀ i ∈ S, ∏ q ∈ D, (χ q) ^ (e i q) = 1)
    (ρ : α → ℚ) (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1) :
    ∑ i ∈ S, ∏ q ∈ D, (ρ q) ^ (e i q) ≤
      (1 / 2 : ℚ) *
        ((∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q))) +
         (∏ q ∈ D, (if q = r then 1 + χ q * ρ q else 1 / (1 - χ q * ρ q)))) -
        (∏ q ∈ D, (if q = r then 1 else 1 / (1 - (ρ q) ^ 2))) := by
  by_cases hr : r ∈ D
  · set D' := D.erase r
    have hr_not : r ∉ D' := Finset.notMem_erase r D
    have hD_eq : insert r D' = D := Finset.insert_erase hr
    have hρr0 : 0 ≤ ρ r := hρ0 r hr
    have hρD'0 : ∀ q ∈ D', 0 ≤ ρ q := fun q hq => hρ0 q (Finset.mem_of_mem_erase hq)
    have hρD'1 : ∀ q ∈ D', ρ q < 1 := fun q hq => hρ1 q (Finset.mem_of_mem_erase hq)
    have hχD' : ∀ q ∈ D', χ q = 1 ∨ χ q = -1 := fun q hq => hχ q (Finset.mem_of_mem_erase hq)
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
          (1 / 2 : ℚ) *
            ((∏ q ∈ D', (1 / (1 - ρ q))) + (∏ q ∈ D', (1 / (1 - χ q * ρ q)))) -
            (∏ q ∈ D', (1 / (1 - (ρ q) ^ 2))) := by
      have hcongr : ∑ i ∈ S₀, ∏ q ∈ D, (ρ q) ^ (e i q) = ∑ i ∈ S₀, ∏ q ∈ D', (ρ q) ^ (e i q) := by
        apply Finset.sum_congr rfl
        intro i hi
        have h0 : e i r = 0 := (Finset.mem_filter.mp hi).2
        rw [← hD_eq, Finset.prod_insert hr_not, h0, pow_zero, one_mul]
      rw [hcongr]
      apply sum_prod_pow_le_prod_geom_chi8_non_all_even_of_injOn D' S₀ e _ _ χ hχD' _ ρ hρD'0 hρD'1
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
        have hne : q ≠ r := by intro hqr; subst hqr; omega
        exact ⟨q, Finset.mem_erase.mpr ⟨hne, hq⟩, hodd⟩
      · intro i hi
        have hi' := Finset.mem_filter.mp hi
        have h1 := he_chi i hi'.1
        rw [← hD_eq, Finset.prod_insert hr_not, hi'.2, pow_zero, one_mul] at h1
        exact h1
    have hS1_le :
        ∑ i ∈ S₁, ∏ q ∈ D, (ρ q) ^ (e i q) ≤
          ρ r * ((1 / 2 : ℚ) *
            ((∏ q ∈ D', (1 / (1 - ρ q))) + χ r * (∏ q ∈ D', (1 / (1 - χ q * ρ q))))) := by
      have hcongr :
          ∑ i ∈ S₁, ∏ q ∈ D, (ρ q) ^ (e i q) = ρ r * ∑ i ∈ S₁, ∏ q ∈ D', (ρ q) ^ (e i q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have h1 : e i r = 1 := (Finset.mem_filter.mp hi).2
        rw [← hD_eq, Finset.prod_insert hr_not, h1, pow_one]
      rw [hcongr]
      apply mul_le_mul_of_nonneg_left _ hρr0
      apply sum_prod_pow_le_prod_geom_chi8_sign_of_injOn D' S₁ e _ χ hχD' (χ r) (hχ r hr) _ ρ hρD'0 hρD'1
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
        have h1 := he_chi i hi'.1
        rw [← hD_eq, Finset.prod_insert hr_not, hi'.2, pow_one] at h1
        rcases hχ r hr with hcr | hcr <;> rw [hcr] at h1 ⊢ <;> linarith
    have hrhs1 :
        ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) =
          (1 + ρ r) * ∏ q ∈ D', (1 / (1 - ρ q)) := by
      rw [← hD_eq, Finset.prod_insert hr_not, if_pos rfl]
      congr 1
      exact Finset.prod_congr rfl fun q hq => by rw [if_neg (Finset.mem_erase.mp hq).1]
    have hrhs2 :
        ∏ q ∈ D, (if q = r then 1 + χ q * ρ q else 1 / (1 - χ q * ρ q)) =
          (1 + χ r * ρ r) * ∏ q ∈ D', (1 / (1 - χ q * ρ q)) := by
      rw [← hD_eq, Finset.prod_insert hr_not, if_pos rfl]
      congr 1
      exact Finset.prod_congr rfl fun q hq => by rw [if_neg (Finset.mem_erase.mp hq).1]
    have hrhs3 :
        ∏ q ∈ D, (if q = r then (1 : ℚ) else 1 / (1 - (ρ q) ^ 2)) =
          ∏ q ∈ D', (1 / (1 - (ρ q) ^ 2)) := by
      rw [← hD_eq, Finset.prod_insert hr_not, if_pos rfl, one_mul]
      exact Finset.prod_congr rfl fun q hq => by rw [if_neg (Finset.mem_erase.mp hq).1]
    rw [hunion, Finset.sum_union hdisj, hrhs1, hrhs2, hrhs3]
    linarith
  · have hrhs1 :
        ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) = ∏ q ∈ D, (1 / (1 - ρ q)) :=
      Finset.prod_congr rfl fun q hq => by
        have hne : q ≠ r := fun heq => hr (heq ▸ hq)
        rw [if_neg hne]
    have hrhs2 :
        ∏ q ∈ D, (if q = r then 1 + χ q * ρ q else 1 / (1 - χ q * ρ q)) =
          ∏ q ∈ D, (1 / (1 - χ q * ρ q)) :=
      Finset.prod_congr rfl fun q hq => by
        have hne : q ≠ r := fun heq => hr (heq ▸ hq)
        rw [if_neg hne]
    have hrhs3 :
        ∏ q ∈ D, (if q = r then (1 : ℚ) else 1 / (1 - (ρ q) ^ 2)) =
          ∏ q ∈ D, (1 / (1 - (ρ q) ^ 2)) :=
      Finset.prod_congr rfl fun q hq => by
        have hne : q ≠ r := fun heq => hr (heq ▸ hq)
        rw [if_neg hne]
    rw [hrhs1, hrhs2, hrhs3]
    exact sum_prod_pow_le_prod_geom_chi8_non_all_even_of_injOn D S e he_inj he_odd χ hχ he_chi ρ hρ0 hρ1

end NumberTheory.RationalBounds
