import NumberTheory.RationalBounds.Weierstrass

/-!
# Mod-6 Prime Tail Bounds & Tail Correction Factors
-/

namespace NumberTheory.RationalBounds

open Finset

/-! ### Mod-6 Prime Tail Bounds (Layer 1) -/

/-- Mod-6 pair telescoping inequality: for all `j ≥ 2`,
    `1 / (6j - 1)^3 + 1 / (6j + 1)^3 ≤ (1 / 6) * (1 / (6(j - 1))^2 - 1 / (6j)^2)`.
    Shifting `j = u + 2` (`u ≥ 0`) yields a degree-6 polynomial numerator with strictly
    positive coefficients. -/
@[ualbf_core_theorem]
theorem mod6_pair_inv_cube_le_telescope (j : ℕ) (hj : j ≥ 2) :
    (1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3 + 1 / (6 * (j : ℚ) + 1) ^ 3 ≤
      (1 : ℚ) / 6 * (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) := by
  set u : ℚ := (j : ℚ) - 2
  have hu : (0 : ℚ) ≤ u := by
    have hjq : (2 : ℚ) ≤ (j : ℚ) := by exact_mod_cast hj
    linarith
  have hj_eq : (j : ℚ) = u + 2 := by ring
  have h1 : (0 : ℚ) < 6 * (j : ℚ) - 1 := by rw [hj_eq]; linarith
  have h2 : (0 : ℚ) < 6 * (j : ℚ) + 1 := by rw [hj_eq]; linarith
  have h3 : (0 : ℚ) < 6 * ((j : ℚ) - 1) := by rw [hj_eq]; linarith
  have h4 : (0 : ℚ) < 6 * (j : ℚ) := by rw [hj_eq]; linarith
  rw [← sub_nonneg]
  have h_eq :
      (1 : ℚ) / 6 * (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) -
        (1 / (6 * (j : ℚ) - 1) ^ 3 + 1 / (6 * (j : ℚ) + 1) ^ 3) =
      (5724429 + 18695662 * u + 25304292 * u ^ 2 + 18188280 * u ^ 3 +
        7328880 * u ^ 4 + 1570752 * u ^ 5 + 139968 * u ^ 6) /
      (216 * ((j : ℚ) - 1) ^ 2 * (j : ℚ) ^ 2 *
        (6 * (j : ℚ) - 1) ^ 3 * (6 * (j : ℚ) + 1) ^ 3) := by
    have h1' : (6 * (j : ℚ) - 1) ≠ 0 := ne_of_gt h1
    have h2' : (6 * (j : ℚ) + 1) ≠ 0 := ne_of_gt h2
    have h3' : ((j : ℚ) - 1) ≠ 0 := by linarith
    have h4' : (j : ℚ) ≠ 0 := by linarith
    field_simp [h1', h2', h3', h4']
    rw [hj_eq]
    ring
  rw [h_eq]
  apply div_nonneg
  · positivity
  · have hj_sub_pos : (0 : ℚ) < (j : ℚ) - 1 := by linarith
    have hj_pos : (0 : ℚ) < (j : ℚ) := by linarith
    positivity

/-- Every prime `p ≥ 5` satisfies `p ≡ 1` or `5 (mod 6)`, hence `p = 6j - 1` or `6j + 1`
    for `j = (p + 1) / 6 ≥ 1`. -/
lemma prime_ge_5_mod6 (p : ℕ) (hp : Nat.Prime p) (hp5 : p ≥ 5) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ (2 ∣ p) := by
    intro h2p
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  have h3 : ¬ (3 ∣ p) := by
    intro h3p
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
    omega
  omega

/-- Telescoping sum over `Finset.Icc K M` for `1 / (6(j - 1))^2 - 1 / (6j)^2`. -/
private lemma telescoping_mod6_sq_inv_Icc (K M : ℕ) (hK : K ≥ 2) (hKM : K ≤ M) :
    ∑ j ∈ Finset.Icc K M, (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) =
      1 / (6 * ((K : ℚ) - 1)) ^ 2 - 1 / (6 * (M : ℚ)) ^ 2 := by
  have h_scale :
      ∑ j ∈ Finset.Icc K M, (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) =
        (1 / 36 : ℚ) * ∑ j ∈ Finset.Icc K M, (1 / ((j : ℚ) - 1) ^ 2 - 1 / (j : ℚ) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_pow, div_mul_eq_div_div]
    ring
  rw [h_scale, telescoping_sq_inv_Icc K M hK hKM]
  simp only [mul_pow, div_mul_eq_div_div]
  ring

/-- For any finite set `S` of primes all `≥ 6 * K + 5` with `K ≥ 1`,
    `∑ p ∈ S, 1 / p^3 ≤ 1 / (6 * (6 * K)^2)`. -/
theorem finite_sum_prime_inv_cube_mod6_le (S : Finset ℕ) (K : ℕ) (hK : K ≥ 1)
    (hS_ge : ∀ p ∈ S, p ≥ 6 * K + 5)
    (hS_prime : ∀ p ∈ S, Nat.Prime p) :
    ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 3 ≤ 1 / (6 * (6 * (K : ℚ)) ^ 2) := by
  by_cases hS_empty : S = ∅
  · rw [hS_empty, Finset.sum_empty]
    positivity
  have hS_nonempty : S.Nonempty := Finset.nonempty_of_ne_empty hS_empty
  set M_p := S.max' hS_nonempty
  set M := (M_p + 1) / 6
  have hM_p_ge : M_p ≥ 6 * K + 5 := hS_ge M_p (S.max'_mem hS_nonempty)
  have hM_ge : M ≥ K + 1 := by omega
  set J := Finset.Icc (K + 1) M
  set S_minus := J.image (fun j => 6 * j - 1)
  set S_plus := J.image (fun j => 6 * j + 1)
  have h_sub : S ⊆ S_minus ∪ S_plus := by
    intro p hp
    have hp_ge := hS_ge p hp
    have hp_le : p ≤ M_p := S.le_max' p hp
    have hp_mod := prime_ge_5_mod6 p (hS_prime p hp) (by omega)
    rw [Finset.mem_union]
    rcases hp_mod with h1 | h5
    · right
      rw [Finset.mem_image]
      refine ⟨p / 6, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · left
      rw [Finset.mem_image]
      refine ⟨p / 6 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have h_disj : Disjoint S_minus S_plus := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨j1, hj1, rfl⟩
    rcases hx2 with ⟨j2, hj2, h_eq⟩
    have hj1_ge : j1 ≥ 1 := by
      have := (Finset.mem_Icc.mp hj1).1
      omega
    omega
  have h_step1 : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 3 ≤
      ∑ p ∈ S_minus ∪ S_plus, (1 : ℚ) / (p : ℚ) ^ 3 :=
    Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => by positivity)
  have h_step2 : ∑ p ∈ S_minus ∪ S_plus, (1 : ℚ) / (p : ℚ) ^ 3 =
      (∑ p ∈ S_minus, (1 : ℚ) / (p : ℚ) ^ 3) + (∑ p ∈ S_plus, (1 : ℚ) / (p : ℚ) ^ 3) :=
    Finset.sum_union h_disj
  have h_inj_minus : Set.InjOn (fun j : ℕ => 6 * j - 1) (J : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha1 : a ≥ 1 := by have := (Finset.mem_Icc.mp ha).1; omega
    have hb1 : b ≥ 1 := by have := (Finset.mem_Icc.mp hb).1; omega
    omega
  have h_inj_plus : Set.InjOn (fun j : ℕ => 6 * j + 1) (J : Set ℕ) := by
    intro a _ b _ hab
    dsimp only at hab
    omega
  have h_sum_minus : ∑ p ∈ S_minus, (1 : ℚ) / (p : ℚ) ^ 3 =
      ∑ j ∈ J, (1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3 := by
    rw [Finset.sum_image (fun a ha b hb hab => h_inj_minus ha hb hab)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj1 : 1 ≤ 6 * j := by have := (Finset.mem_Icc.mp hj).1; omega
    rw [Nat.cast_sub hj1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have h_sum_plus : ∑ p ∈ S_plus, (1 : ℚ) / (p : ℚ) ^ 3 =
      ∑ j ∈ J, (1 : ℚ) / (6 * (j : ℚ) + 1) ^ 3 := by
    rw [Finset.sum_image (fun a ha b hb hab => h_inj_plus ha hb hab)]
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    rfl
  have h_pair_sum :
      (∑ j ∈ J, (1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3) +
        (∑ j ∈ J, (1 : ℚ) / (6 * (j : ℚ) + 1) ^ 3) =
      ∑ j ∈ J, ((1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3 + 1 / (6 * (j : ℚ) + 1) ^ 3) :=
    (Finset.sum_add_distrib).symm
  have h_tele_le :
      ∑ j ∈ J, ((1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3 + 1 / (6 * (j : ℚ) + 1) ^ 3) ≤
      ∑ j ∈ J, (1 : ℚ) / 6 * (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) :=
    Finset.sum_le_sum (fun j hj =>
      mod6_pair_inv_cube_le_telescope j (by have := (Finset.mem_Icc.mp hj).1; omega))
  have h_tele_eq :
      ∑ j ∈ J, (1 : ℚ) / 6 * (1 / (6 * ((j : ℚ) - 1)) ^ 2 - 1 / (6 * (j : ℚ)) ^ 2) =
      (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2 - 1 / (6 * (M : ℚ)) ^ 2) := by
    rw [← Finset.mul_sum, telescoping_mod6_sq_inv_Icc (K + 1) M (by omega) hM_ge]
    have hK_eq : ((K + 1 : ℕ) : ℚ) - 1 = (K : ℚ) := by push_cast; ring
    rw [hK_eq]
  have h_drop :
      (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2 - 1 / (6 * (M : ℚ)) ^ 2) ≤
      1 / (6 * (6 * (K : ℚ)) ^ 2) := by
    have hM_nonneg : (0 : ℚ) ≤ 1 / (6 * (M : ℚ)) ^ 2 := by positivity
    have h1 : (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2 - 1 / (6 * (M : ℚ)) ^ 2) ≤
        (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2) := by linarith
    have h2 : (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2) = 1 / (6 * (6 * (K : ℚ)) ^ 2) := by
      rw [one_div_mul_one_div]
    linarith
  calc ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 3
      ≤ ∑ p ∈ S_minus ∪ S_plus, (1 : ℚ) / (p : ℚ) ^ 3 := h_step1
    _ = (∑ p ∈ S_minus, (1 : ℚ) / (p : ℚ) ^ 3) + (∑ p ∈ S_plus, (1 : ℚ) / (p : ℚ) ^ 3) := h_step2
    _ = ∑ j ∈ J, ((1 : ℚ) / (6 * (j : ℚ) - 1) ^ 3 + 1 / (6 * (j : ℚ) + 1) ^ 3) := by
        rw [h_sum_minus, h_sum_plus, h_pair_sum]
    _ ≤ (1 : ℚ) / 6 * (1 / (6 * (K : ℚ)) ^ 2 - 1 / (6 * (M : ℚ)) ^ 2) := by
        linarith [h_tele_le, h_tele_eq]
    _ ≤ 1 / (6 * (6 * (K : ℚ)) ^ 2) := h_drop

/-- Mod-6 tail correction product bound: for any finite set `S` of primes `p ≥ 6 * K + 5`
    with `K ≥ 1`, `∏ p ∈ S, p^3 / (p^3 - 1) ≤ (6 * (6 * K)^2) / (6 * (6 * K)^2 - 1)`. -/
@[ualbf_core_theorem]
theorem tail_correction_bound_mod6 (K : ℕ) (hK : K ≥ 1) (S : Finset ℕ)
    (hS_ge : ∀ p ∈ S, p ≥ 6 * K + 5)
    (hS_prime : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) ≤
      (6 * (6 * (K : ℚ)) ^ 2) / (6 * (6 * (K : ℚ)) ^ 2 - 1) := by
  have h_rewrite : ∀ p ∈ S, (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) = 1 / (1 - 1 / (p : ℚ) ^ 3) := by
    intro p hp
    have hp_ge := hS_ge p hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show p > 0 by omega)
    have hp3_pos : (0 : ℚ) < (p : ℚ) ^ 3 := pow_pos hp_pos 3
    have hp3_ne : (p : ℚ) ^ 3 ≠ 0 := ne_of_gt hp3_pos
    have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
      calc (1 : ℚ) < (2 : ℚ) ^ 3 := by norm_num
        _ ≤ (p : ℚ) ^ 3 := by
          apply pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2)
          exact_mod_cast (by omega : 2 ≤ p)
    field_simp
  rw [Finset.prod_congr rfl h_rewrite]
  set x : ℕ → ℚ := fun p => 1 / (p : ℚ) ^ 3 with hx_def
  have hx_pos : ∀ p ∈ S, 0 < x p := by
    intro p hp
    simp only [hx_def]
    have hp_ge := hS_ge p hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show p > 0 by omega)
    exact div_pos one_pos (pow_pos hp_pos 3)
  have hx_lt : ∀ p ∈ S, x p < 1 := by
    intro p hp
    simp only [hx_def]
    have hp_ge := hS_ge p hp
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show p > 0 by omega)
    have hp3_pos : (0 : ℚ) < (p : ℚ) ^ 3 := pow_pos hp_pos 3
    rw [div_lt_one₀ hp3_pos]
    calc (1 : ℚ) < (2 : ℚ) ^ 3 := by norm_num
      _ ≤ (p : ℚ) ^ 3 := by
        apply pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2)
        exact_mod_cast (by omega : 2 ≤ p)
  have h_sum_bound : ∑ p ∈ S, x p ≤ 1 / (6 * (6 * (K : ℚ)) ^ 2) :=
    finite_sum_prime_inv_cube_mod6_le S K hK hS_ge hS_prime
  have hK_ge1 : (1 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK
  have hD_gt1 : (1 : ℚ) < 6 * (6 * (K : ℚ)) ^ 2 := by nlinarith
  have hD_pos : (0 : ℚ) < 6 * (6 * (K : ℚ)) ^ 2 := by linarith
  have h_inv_lt : 1 / (6 * (6 * (K : ℚ)) ^ 2) < 1 := by
    rw [div_lt_one₀ hD_pos]
    exact hD_gt1
  have h_sum_lt : ∑ p ∈ S, x p < 1 := lt_of_le_of_lt h_sum_bound h_inv_lt
  have h_weierstrass := prod_inv_one_sub_le S x hx_pos hx_lt h_sum_lt
  have h_denom_bound : 1 - 1 / (6 * (6 * (K : ℚ)) ^ 2) ≤ 1 - ∑ p ∈ S, x p := by
    linarith [h_sum_bound]
  have h_denom_pos : (0 : ℚ) < 1 - 1 / (6 * (6 * (K : ℚ)) ^ 2) := by linarith [h_inv_lt]
  have h_final : 1 / (1 - ∑ p ∈ S, x p) ≤ 1 / (1 - 1 / (6 * (6 * (K : ℚ)) ^ 2)) :=
    div_le_div_of_nonneg_left one_pos.le h_denom_pos h_denom_bound
  have h_eq :
      1 / (1 - 1 / (6 * (6 * (K : ℚ)) ^ 2)) =
        (6 * (6 * (K : ℚ)) ^ 2) / (6 * (6 * (K : ℚ)) ^ 2 - 1) := by
    have hD_ne : 6 * (6 * (K : ℚ)) ^ 2 ≠ 0 := ne_of_gt hD_pos
    have hD_sub_ne : 6 * (6 * (K : ℚ)) ^ 2 - 1 ≠ 0 := by linarith
    field_simp
  linarith [h_weierstrass, h_final, h_eq]

/-! ### Tail Correction Factor: Primes ≥ 62 -/

/-- The correction factor over any finite set of primes ≥ T + 1 (with `T ≥ 61`)
    is bounded by `(6 * (6 * K)^2) / (6 * (6 * K)^2 - 1)` where `K = (T - 1) / 6`.
    Uses `tail_correction_bound_mod6`, exploiting the `Nat.Prime` hypothesis since every
    prime `p ≥ 5` satisfies `p ≡ 1` or `5 (mod 6)`. At `T = 61` (`K = 10`), this gives
    `21600 / 21599` (tightening the all-integer bound `7442 / 7441`). -/
@[ualbf_core_theorem]
lemma tail_correction_bound_generic (T : ℕ) (hT : T ≥ 60 + 1) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ≥ T + 1)
    (hS_prime : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) ≤
      (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) := by
  apply tail_correction_bound_mod6 ((T - 1) / 6) (by omega) S _ hS_prime
  intro p hp
  have hp_ge := hS p hp
  have hp_mod := prime_ge_5_mod6 p (hS_prime p hp) (by omega)
  omega

/--
  The algebraic typeclass parameterizing the prime split threshold.
-/
class PrimeSplit (T : ℕ) where
  hT_ge : T ≥ (60 + 1)

instance (T : ℕ) [Fact (T ≥ (60 + 1))] : PrimeSplit T where
  hT_ge := Fact.out

/--
  The decidable typeclass verifying head products at compile-time.
-/
class VerifyHeadProduct (T : ℕ) : Prop where
  verified : (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 T), ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1))) < 10048 / (10000 : ℚ)

instance (T : ℕ) [h2 : Fact ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 T), ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1))) < 10048 / (10000 : ℚ))] : VerifyHeadProduct T where
  verified := h2.out

/-- At `T = 61`, the mod-6 prime tail correction factor over any finite set of primes `≥ 62`
    is at most `21600 / 21599` (tightened from the all-integer bound `7442 / 7441`). -/
@[ualbf_core_theorem]
lemma tail_correction_bound (S : Finset ℕ)
    (hS : ∀ p ∈ S, p ≥ 62)
    (hS_prime : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) ≤ 21600 / 21599 := by
  have h_generic :=
    tail_correction_bound_generic 61 (by decide) S hS hS_prime
  have h_eq : (61 : ℕ) = (60 + 1) := rfl
  have h_bound_eq :
      (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        21600 / 21599 := by norm_num
  rw [h_eq] at h_generic
  rw [h_bound_eq] at h_generic
  exact h_generic


end NumberTheory.RationalBounds
