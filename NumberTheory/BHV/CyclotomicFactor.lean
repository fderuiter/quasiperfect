import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import NumberTheory.BHV.Lucas
import NumberTheory.BHV.HomogCyclotomic

/-!
# General Lucas Cyclotomic Factorization

For an arbitrary Lucas pair `(P, Q) ∈ ℤ²` with complex roots `α, β ∈ ℂ` (`α + β = P`,
`αβ = Q`), we define the integer-valued Lucas cyclotomic factor `lucasCyclotomic n P Q ∈ ℤ`
and prove:
1. Binet formulas for `lucasU` and `lucasV` and the scaling identity `U_{g * m}(P, Q) = U_g * U_m(V_g, Q^g)`.
2. Palindromicity of `cyclotomic n ℤ` for `n ≥ 3`.
3. `(lucasCyclotomic n P Q : ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, (α - ζ * β)` for `n ≥ 2`.
4. `∏ d ∈ n.divisors.erase 1, lucasCyclotomic d P Q = lucasU P Q n` for `n ≥ 1`, `D ≠ 0`.
5. `∏ d ∈ n.divisors \ g.divisors, lucasCyclotomic d P Q = lucasU (lucasV P Q g) (Q ^ g) (n / g)`
   unconditionally for all `1 ≤ g < n` with `g ∣ n`.
-/

namespace NumberTheory.BHV

open Polynomial

/-! ### Binet Formulas, Root Existence, and Scaling -/

/-- Binet formula for `lucasV P Q n` over any commutative ring containing roots `α, β`. -/
lemma lucasV_binet {R : Type*} [CommRing R] {P Q : ℤ} {α β : R}
    (hsum : α + β = (P : R)) (hprod : α * β = (Q : R)) :
    ∀ n : ℕ, (lucasV P Q n : R) = α ^ n + β ^ n
  | 0 => by simp [lucasV]; ring
  | 1 => by simp [lucasV, hsum]
  | n + 2 => by
      simp only [lucasV, Int.cast_sub, Int.cast_mul, lucasV_binet hsum hprod (n + 1),
        lucasV_binet hsum hprod n, ← hsum, ← hprod]
      ring

/-- Binet formula for `lucasU P Q n` over any commutative ring containing roots `α, β`. -/
lemma lucasU_binet {R : Type*} [CommRing R] {P Q : ℤ} {α β : R}
    (hsum : α + β = (P : R)) (hprod : α * β = (Q : R)) :
    ∀ n : ℕ, (α - β) * (lucasU P Q n : R) = α ^ n - β ^ n
  | 0 => by simp [lucasU]
  | 1 => by simp [lucasU]
  | n + 2 => by
      have ih1 := lucasU_binet hsum hprod (n + 1)
      have ih0 := lucasU_binet hsum hprod n
      simp only [lucasU, Int.cast_sub, Int.cast_mul]
      calc (α - β) * ((P : R) * (lucasU P Q (n + 1) : R) - (Q : R) * (lucasU P Q n : R))
          = (P : R) * ((α - β) * (lucasU P Q (n + 1) : R)) -
            (Q : R) * ((α - β) * (lucasU P Q n : R)) := by ring
        _ = (α + β) * (α ^ (n + 1) - β ^ (n + 1)) - (α * β) * (α ^ n - β ^ n) := by
            rw [ih1, ih0, hsum, hprod]
        _ = α ^ (n + 2) - β ^ (n + 2) := by ring

/-- Geometric sum formula for `lucasU P Q m` over any commutative ring containing roots `α, β`. -/
lemma lucasU_eq_geom_sum {R : Type*} [CommRing R] {P Q : ℤ} {α β : R}
    (hsum : α + β = (P : R)) (hprod : α * β = (Q : R)) :
    ∀ m : ℕ, (lucasU P Q m : R) = ∑ j ∈ Finset.range m, α ^ j * β ^ (m - 1 - j)
  | 0 => by simp [lucasU]
  | 1 => by simp [lucasU]
  | m + 2 => by
      simp only [lucasU, Int.cast_sub, Int.cast_mul, lucasU_eq_geom_sum hsum hprod (m + 1),
        lucasU_eq_geom_sum hsum hprod m, ← hsum, ← hprod]
      rw [add_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have hα : ∑ j ∈ Finset.range (m + 1), α * (α ^ j * β ^ (m + 1 - 1 - j)) =
          α ^ (m + 1) + ∑ j ∈ Finset.range m, α * β * (α ^ j * β ^ (m - 1 - j)) := by
        rw [Finset.sum_range_succ, add_comm]
        congr 1
        · rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ']
        · refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j < m := Finset.mem_range.mp hj
          rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, pow_succ]; ring
      have hβ : ∑ j ∈ Finset.range (m + 1), β * (α ^ j * β ^ (m + 1 - 1 - j)) =
          ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m + 2 - 1 - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j < m + 1 := Finset.mem_range.mp hj
        rw [show m + 2 - 1 - j = (m + 1 - 1 - j) + 1 by omega, pow_succ]; ring
      rw [hα, hβ]
      rw [Finset.sum_range_succ (n := m + 1), show m + 2 - 1 - (m + 1) = 0 by omega, pow_zero, mul_one]
      ring

/-- Every Lucas pair `(P, Q)` has roots `α, β ∈ ℂ` with `α + β = P`, `α * β = Q`,
    and `(α - β)^2 = lucasDisc P Q`. -/
lemma exists_lucas_roots (P Q : ℤ) :
    ∃ α β : ℂ, α + β = (P : ℂ) ∧ α * β = (Q : ℂ) ∧ (α - β) ^ 2 = (lucasDisc P Q : ℂ) := by
  set D : ℤ := lucasDisc P Q
  have hs : ∃ s : ℂ, s ^ 2 = (D : ℂ) := by
    by_cases hD : 0 ≤ D
    · refine ⟨(Real.sqrt (D : ℝ) : ℂ), ?_⟩
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast hD)]; norm_cast
    · refine ⟨(Real.sqrt ((-D : ℤ) : ℝ) : ℂ) * Complex.I, ?_⟩
      have hneg : (0 : ℝ) ≤ ((-D : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ -D by omega)
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt hneg]
      push_cast; ring
  obtain ⟨s, hs⟩ := hs
  refine ⟨((P : ℂ) + s) / 2, ((P : ℂ) - s) / 2, by ring, ?_, ?_⟩
  · have hD_eq : (D : ℂ) = (P : ℂ) ^ 2 - 4 * (Q : ℂ) := by unfold D lucasDisc; push_cast; ring
    calc (((P : ℂ) + s) / 2) * (((P : ℂ) - s) / 2) = ((P : ℂ) ^ 2 - s ^ 2) / 4 := by ring
      _ = ((P : ℂ) ^ 2 - ((P : ℂ) ^ 2 - 4 * (Q : ℂ))) / 4 := by rw [hs, hD_eq]
      _ = (Q : ℂ) := by ring
  · calc (((P : ℂ) + s) / 2 - ((P : ℂ) - s) / 2) ^ 2 = s ^ 2 := by ring
      _ = (D : ℂ) := hs

/-- Multiplicative scaling identity: `U_{g * m}(P, Q) = U_g(P, Q) * U_m(V_g(P, Q), Q^g)`. -/
lemma lucasU_mul (P Q : ℤ) (g m : ℕ) :
    lucasU P Q (g * m) = lucasU P Q g * lucasU (lucasV P Q g) (Q ^ g) m := by
  by_cases hD : lucasDisc P Q = 0
  · have h4Q : P ^ 2 = 4 * Q := by unfold lucasDisc at hD; omega
    have h2P : 2 ∣ P := Int.prime_two.dvd_of_dvd_pow (by rw [h4Q]; exact ⟨2 * Q, by ring⟩)
    obtain ⟨r, rfl⟩ := h2P
    have hQ : Q = r ^ 2 := by nlinarith
    subst hQ
    have hU : ∀ (t : ℤ) (k : ℕ), lucasU (2 * t) (t ^ 2) k = (k : ℤ) * t ^ (k - 1) := by
      intro t k; induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 => simp [lucasU]
        | 1 => simp [lucasU]
        | k + 2 =>
          simp only [lucasU]
          rw [ih (k + 1) (by omega), ih k (by omega)]
          cases k with
          | zero => simp
          | succ k' => push_cast; ring
    have hV : ∀ (t : ℤ) (k : ℕ), lucasV (2 * t) (t ^ 2) k = 2 * t ^ k := by
      intro t k; induction k using Nat.strong_induction_on with
      | h k ih =>
        match k with
        | 0 => simp [lucasV]
        | 1 => simp [lucasV]
        | k + 2 =>
          simp only [lucasV]
          rw [ih (k + 1) (by omega), ih k (by omega)]; ring
    rw [hV r g, show (r ^ 2) ^ g = (r ^ g) ^ 2 by ring, hU r (g * m), hU r g, hU (r ^ g) m]
    rcases eq_or_ne g 0 with rfl | hg
    · simp
    · rcases eq_or_ne m 0 with rfl | hm
      · simp
      · push_cast
        have hgm : g * m - 1 = (g - 1) + g * (m - 1) := by
          zify [Nat.one_le_iff_ne_zero.mpr hg, Nat.one_le_iff_ne_zero.mpr hm,
                Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hg hm)]
          ring
        rw [hgm, pow_add, pow_mul]; ring
  · obtain ⟨α, β, hsum, hprod, hdiff⟩ := exists_lucas_roots P Q
    have hne : α - β ≠ 0 := fun h0 => by
      rw [h0, zero_pow (by decide)] at hdiff
      exact hD (Int.cast_injective (α := ℂ) (by simpa using hdiff.symm))
    apply Int.cast_injective (α := ℂ)
    apply mul_left_cancel₀ hne
    have hVg : (lucasV P Q g : ℂ) = α ^ g + β ^ g := lucasV_binet hsum hprod g
    have hQg : ((Q ^ g : ℤ) : ℂ) = α ^ g * β ^ g := by rw [Int.cast_pow, ← hprod, mul_pow]
    have hUg := lucasU_binet hsum hprod g
    have hUgm := lucasU_binet hsum hprod (g * m)
    have hUm := lucasU_binet hVg.symm hQg.symm m
    rw [hUgm, Int.cast_mul, ← mul_assoc, hUg, hUm, pow_mul, pow_mul]

/-! ### Palindromicity of `Φ_n` and Definition of `lucasCyclotomic` -/

/-- For `n ≥ 3`, the cyclotomic polynomial `Φ_n(X) ∈ ℤ[X]` is palindromic:
    `coeff (φ(n) - i) = coeff i` for all `i ≤ φ(n)`. -/
lemma cyclotomic_coeff_palindromic {n : ℕ} (hn : 3 ≤ n) {i : ℕ} (hi : i ≤ n.totient) :
    (cyclotomic n ℤ).coeff (n.totient - i) = (cyclotomic n ℤ).coeff i := by
  have hrev_eq : (cyclotomic n ℂ).reverse = cyclotomic n ℂ := by
    have hnatDeg : (cyclotomic n ℂ).natDegree = n.totient := natDegree_cyclotomic n ℂ
    have hcard : (primitiveRoots n ℂ).card = n.totient :=
      (Complex.isPrimitiveRoot_exp n (by omega)).card_primitiveRoots
    have hprod_eq : cyclotomic n ℂ = ∏ ζ ∈ primitiveRoots n ℂ, (X - C ζ) :=
      cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n (by omega))
    have heval_rev : ∀ z : ℂ, z ≠ 0 →
        eval z (cyclotomic n ℂ).reverse = z ^ n.totient * eval z⁻¹ (cyclotomic n ℂ) := by
      intro z hz
      rw [eval_eq_sum_range' (n := n.totient + 1)
            (Nat.lt_succ_of_le (by rw [← hnatDeg]; exact reverse_natDegree_le _)),
          eval_eq_sum_range, hnatDeg, Finset.mul_sum]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ n.totient := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hrev_c : (cyclotomic n ℂ).reverse.coeff (n.totient - j) = (cyclotomic n ℂ).coeff j := by
        rw [coeff_reverse, hnatDeg, revAt_le (by omega), Nat.sub_sub_self hj_le]
      rw [show n.totient + 1 - 1 - j = n.totient - j by omega, hrev_c, inv_pow,
          show z ^ n.totient = z ^ (n.totient - j) * z ^ j by rw [← pow_add, Nat.sub_add_cancel hj_le]]
      field_simp [hz]
    have heval_eq : ∀ z : ℂ, z ≠ 0 → eval z (cyclotomic n ℂ).reverse = eval z (cyclotomic n ℂ) := by
      intro z hz
      rw [heval_rev z hz, hprod_eq, eval_prod, eval_prod]
      have h1 : z ^ n.totient * ∏ ζ ∈ primitiveRoots n ℂ, (z⁻¹ - ζ) =
          ∏ ζ ∈ primitiveRoots n ℂ, (1 - ζ * z) := by
        rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ζ _ => ?_
        rw [mul_sub, mul_inv_cancel₀ hz, mul_comm z ζ]
      have h2 : ∏ ζ ∈ primitiveRoots n ℂ, (1 - ζ * z) =
          (∏ ζ ∈ primitiveRoots n ℂ, (-ζ)) * (∏ ζ ∈ primitiveRoots n ℂ, (z - ζ⁻¹)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ζ hζ => ?_
        have hζ0 : ζ ≠ 0 := ((mem_primitiveRoots (by omega)).mp hζ).ne_zero (by omega)
        field_simp [hζ0]; ring
      have h3 : ∏ ζ ∈ primitiveRoots n ℂ, (z - ζ⁻¹) = ∏ ζ ∈ primitiveRoots n ℂ, (z - ζ) := by
        refine Finset.prod_bij (fun ζ _ => ζ⁻¹) ?_ ?_ ?_ ?_
        · intro ζ hζ; exact (mem_primitiveRoots (by omega)).mpr (((mem_primitiveRoots (by omega)).mp hζ).inv)
        · intro a _ b _ h; exact inv_injective h
        · intro ζ hζ
          exact ⟨ζ⁻¹, (mem_primitiveRoots (by omega)).mpr (((mem_primitiveRoots (by omega)).mp hζ).inv), inv_inv ζ⟩
        · intro _ _; rfl
      have h4 : ∏ ζ ∈ primitiveRoots n ℂ, (-ζ) = 1 := by
        have h0 : eval 0 (cyclotomic n ℂ) = 1 := by
          rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℂ (by omega)]
        rw [hprod_eq, eval_prod] at h0
        simpa [zero_sub] using h0
      simp only [eval_sub, eval_X, eval_C]
      rw [h1, h2, h3, h4, one_mul]
    have hdiff : ((cyclotomic n ℂ).reverse - cyclotomic n ℂ) = 0 := by
      by_contra hne
      have hfin := ((cyclotomic n ℂ).reverse - cyclotomic n ℂ).roots.toFinset.finite_toSet
      have hsub : {z : ℂ | z ≠ 0} ⊆ (((cyclotomic n ℂ).reverse - cyclotomic n ℂ).roots.toFinset : Set ℂ) := by
        intro z hz
        simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub,
          heval_eq z hz, sub_self]
      have hinf : Set.Infinite {z : ℂ | z ≠ 0} :=
        Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ((k + 1 : ℕ) : ℂ))
          (fun a b h => by
            have h1 : a + 1 = b + 1 := Nat.cast_injective (R := ℂ) h
            omega)
          (fun k => show ((k + 1 : ℕ) : ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero k)
      exact hinf (hfin.subset hsub)
    exact sub_eq_zero.mp hdiff
  apply Int.cast_injective (α := ℂ)
  have hcast : ∀ j, (((cyclotomic n ℤ).coeff j : ℤ) : ℂ) = (cyclotomic n ℂ).coeff j := fun j => by
    rw [← Polynomial.map_cyclotomic n (Int.castRingHom ℂ), Polynomial.coeff_map]; rfl
  rw [hcast, hcast, ← natDegree_cyclotomic n ℂ]
  have hrev_i : (cyclotomic n ℂ).coeff ((cyclotomic n ℂ).natDegree - i) = (cyclotomic n ℂ).reverse.coeff i := by
    rw [coeff_reverse, revAt_le (by rw [natDegree_cyclotomic]; exact hi)]
  rw [hrev_i, hrev_eq]

/-- The `n`-th Lucas cyclotomic factor `Φ_n*(P, Q) ∈ ℤ`. -/
noncomputable def lucasCyclotomic (n : ℕ) (P Q : ℤ) : ℤ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n = 2 then P
  else
    let k := n.totient / 2
    (cyclotomic n ℤ).coeff k * Q ^ k +
      ∑ i ∈ Finset.range k, (cyclotomic n ℤ).coeff i * Q ^ i * lucasV P Q (2 * k - 2 * i)

/-- Over `ℂ`, for any roots `α, β` of `X² - P X + Q`, `(lucasCyclotomic n P Q : ℂ)` equals
    `∏ ζ ∈ primitiveRoots n ℂ, (α - ζ * β)` for all `n ≥ 2`. -/
lemma lucasCyclotomic_eq_prod_primitiveRoots {n : ℕ} (hn : 2 ≤ n) {P Q : ℤ} {α β : ℂ}
    (hsum : α + β = (P : ℂ)) (hprod : α * β = (Q : ℂ)) :
    (lucasCyclotomic n P Q : ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, (α - ζ * β) := by
  have hhomog : (lucasCyclotomic n P Q : ℂ) =
      ∑ i ∈ Finset.range (n.totient + 1),
        ((cyclotomic n ℤ).coeff i : ℂ) * α ^ i * β ^ (n.totient - i) := by
    by_cases hn2 : n = 2
    · subst hn2
      have hdef : lucasCyclotomic 2 P Q = P := by simp [lucasCyclotomic]
      simp only [hdef, Nat.totient_two, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, pow_zero, pow_one, mul_one, one_mul, Nat.sub_zero, Nat.sub_self,
        cyclotomic_two, coeff_add, coeff_X_zero, coeff_X_one, coeff_one,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Int.cast_one, add_zero]
      rw [← hsum, add_comm]
    · have hn3 : 3 ≤ n := by omega
      have heven : Even n.totient := Nat.totient_even (by omega)
      set k := n.totient / 2
      have h2k : 2 * k = n.totient := by obtain ⟨r, hr⟩ := heven; omega
      have hdef : lucasCyclotomic n P Q = (cyclotomic n ℤ).coeff k * Q ^ k +
          ∑ i ∈ Finset.range k, (cyclotomic n ℤ).coeff i * Q ^ i * lucasV P Q (2 * k - 2 * i) := by
        unfold lucasCyclotomic
        simp [show n ≠ 0 by omega, show n ≠ 1 by omega, hn2, k]
      rw [hdef]; push_cast
      have hsplit : ∑ i ∈ Finset.range (n.totient + 1),
            ((cyclotomic n ℤ).coeff i : ℂ) * α ^ i * β ^ (n.totient - i) =
          ((cyclotomic n ℤ).coeff k : ℂ) * α ^ k * β ^ k +
          ∑ i ∈ Finset.range k,
            (((cyclotomic n ℤ).coeff i : ℂ) * α ^ i * β ^ (2 * k - i) +
             ((cyclotomic n ℤ).coeff (2 * k - i) : ℂ) * α ^ (2 * k - i) * β ^ i) := by
        rw [← h2k, show 2 * k + 1 = k + 1 + k by omega, Finset.sum_range_add, Finset.sum_range_succ]
        have htail : ∑ j ∈ Finset.range k,
            ((cyclotomic n ℤ).coeff (k + 1 + j) : ℂ) * α ^ (k + 1 + j) * β ^ (2 * k - (k + 1 + j)) =
            ∑ i ∈ Finset.range k,
            ((cyclotomic n ℤ).coeff (2 * k - i) : ℂ) * α ^ (2 * k - i) * β ^ i := by
          rw [← Finset.sum_range_reflect]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_lt : j < k := Finset.mem_range.mp hj
          rw [show k + 1 + (k - 1 - j) = 2 * k - j by omega,
              show 2 * k - (2 * k - j) = j by omega]
        rw [htail, Finset.sum_add_distrib, show 2 * k - k = k by omega]; ring
      rw [hsplit]
      congr 1
      · rw [← hprod, mul_pow]; ring
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < k := Finset.mem_range.mp hi
        have hpal := cyclotomic_coeff_palindromic hn3 (i := i) (by omega)
        rw [← h2k] at hpal
        rw [hpal, lucasV_binet hsum hprod, ← hprod, mul_pow]
        have hsub1 : 2 * k - i = i + (2 * k - 2 * i) := by omega
        rw [hsub1, pow_add, pow_add]; ring
  rw [hhomog]
  by_cases hβ : β = 0
  · subst hβ
    have hcard : (primitiveRoots n ℂ).card = n.totient :=
      (Complex.isPrimitiveRoot_exp n (by omega)).card_primitiveRoots
    rw [Finset.sum_eq_single n.totient]
    · simp only [Nat.sub_self, pow_zero, mul_one, mul_zero, sub_zero, Finset.prod_const, hcard]
      have hlead : (cyclotomic n ℤ).coeff n.totient = 1 := by
        rw [← natDegree_cyclotomic n ℤ]; exact (cyclotomic.monic n ℤ).leadingCoeff
      rw [hlead]; simp
    · intro i hi hne
      have hi_lt : i < n.totient := by have := Finset.mem_range.mp hi; omega
      rw [zero_pow (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  · have hprod_eq : cyclotomic n ℂ = ∏ ζ ∈ primitiveRoots n ℂ, (X - C ζ) :=
      cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n (by omega))
    have hcard : (primitiveRoots n ℂ).card = n.totient :=
      (Complex.isPrimitiveRoot_exp n (by omega)).card_primitiveRoots
    have heval : β ^ n.totient * eval (α / β) (cyclotomic n ℂ) =
        ∏ ζ ∈ primitiveRoots n ℂ, (α - ζ * β) := by
      rw [hprod_eq, eval_prod, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ζ _ => ?_
      simp only [eval_sub, eval_X, eval_C]; field_simp [hβ]
    rw [← heval, eval_eq_sum_range, natDegree_cyclotomic n ℂ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n.totient := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff : ((cyclotomic n ℤ).coeff i : ℂ) = (cyclotomic n ℂ).coeff i := by
      rw [← Polynomial.map_cyclotomic n (Int.castRingHom ℂ), Polynomial.coeff_map]; rfl
    rw [hcoeff, div_pow, show β ^ n.totient = β ^ (n.totient - i) * β ^ i by
      rw [← pow_add, Nat.sub_add_cancel hi_le]]
    field_simp [hβ]

/-- General Lucas cyclotomic factorization: for any `P, Q : ℤ` with `D ≠ 0` and `n ≥ 1`,
    `∏ d ∈ n.divisors.erase 1, lucasCyclotomic d P Q = lucasU P Q n`. -/
@[ualbf_core_theorem]
theorem prod_lucasCyclotomic_eq_lucasU {P Q : ℤ} (hD : lucasDisc P Q ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors.erase 1, lucasCyclotomic d P Q = lucasU P Q n := by
  obtain ⟨α, β, hsum, hprod, hdiff⟩ := exists_lucas_roots P Q
  have hne : α - β ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by decide)] at hdiff
    exact hD (Int.cast_injective (α := ℂ) (by simpa using hdiff.symm))
  apply Int.cast_injective (α := ℂ)
  apply mul_left_cancel₀ hne
  rw [lucasU_binet hsum hprod n, Int.cast_prod]
  have h1_mem : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hprim1 : primitiveRoots 1 ℂ = {1} := by
    ext ζ; simp
  have hprod_all : (α - β) * ∏ d ∈ n.divisors.erase 1, (lucasCyclotomic d P Q : ℂ) =
      ∏ d ∈ n.divisors, ∏ ζ ∈ primitiveRoots d ℂ, (α - ζ * β) := by
    rw [← Finset.mul_prod_erase n.divisors _ h1_mem]
    congr 1
    · rw [hprim1]; simp
    · refine Finset.prod_congr rfl fun d hd => ?_
      have hd1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
      have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd).2)
      exact lucasCyclotomic_eq_prod_primitiveRoots (by omega) hsum hprod
  rw [hprod_all]
  by_cases hβ : β = 0
  · subst hβ
    simp only [mul_zero, sub_zero, Finset.prod_const]
    have hcard : ∀ d ∈ n.divisors, (primitiveRoots d ℂ).card = d.totient := fun d hd =>
      (Complex.isPrimitiveRoot_exp d (Nat.pos_of_mem_divisors hd).ne').card_primitiveRoots
    rw [Finset.prod_congr rfl (fun d hd => by rw [hcard d hd]), Finset.prod_pow_eq_pow_sum,
        Nat.sum_totient n, zero_pow (by omega), sub_zero]
  · have hX : ∏ d ∈ n.divisors, cyclotomic d ℂ = X ^ n - 1 :=
      prod_cyclotomic_eq_X_pow_sub_one (by omega) ℂ
    have heval := congrArg (eval (α / β)) hX
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at heval
    have h1 : β ^ n * ((α / β) ^ n - 1) = α ^ n - β ^ n := by
      rw [div_pow]; field_simp [hβ]
    have hβ_prod : β ^ n = ∏ d ∈ n.divisors, β ^ d.totient := by
      rw [Finset.prod_pow_eq_pow_sum, Nat.sum_totient n]
    rw [← h1, ← heval, hβ_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun d hd => ?_
    have hd_pos := Nat.pos_of_mem_divisors hd
    have hcard : (primitiveRoots d ℂ).card = d.totient :=
      (Complex.isPrimitiveRoot_exp d hd_pos.ne').card_primitiveRoots
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd_pos.ne'),
        eval_prod, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ζ _ => ?_
    simp only [eval_sub, eval_X, eval_C]; field_simp [hβ]

/-- `lucasCyclotomic n P Q` divides `lucasU P Q n` for `n ≥ 2` and `D ≠ 0`. -/
lemma lucasCyclotomic_dvd_lucasU {P Q : ℤ} (hD : lucasDisc P Q ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    lucasCyclotomic n P Q ∣ lucasU P Q n := by
  rw [← prod_lucasCyclotomic_eq_lucasU hD (by omega)]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨by omega, Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩⟩)

/-- For `g ∣ n` with `1 ≤ g < n`, `∏_{d ∈ n.divisors \ g.divisors} Φ_d*(P, Q) = U_{n/g}(V_g, Q^g)`. -/
lemma prod_sdiff_lucasCyclotomic_eq_lucasU_quot (P Q : ℤ)
    {g n : ℕ} (hg : 1 ≤ g) (hgn : g ∣ n) (hlt : g < n) :
    ∏ d ∈ n.divisors \ g.divisors, lucasCyclotomic d P Q = lucasU (lucasV P Q g) (Q ^ g) (n / g) := by
  set m := n / g
  have hmul : g * m = n := Nat.mul_div_cancel' hgn
  have hm_ge2 : 2 ≤ m := by nlinarith
  have hsub : g.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd (by omega) hgn
  obtain ⟨α, β, hsum, hprod, _⟩ := exists_lucas_roots P Q
  apply Int.cast_injective (α := ℂ)
  have hVg : (lucasV P Q g : ℂ) = α ^ g + β ^ g := lucasV_binet hsum hprod g
  have hQg : ((Q ^ g : ℤ) : ℂ) = α ^ g * β ^ g := by rw [Int.cast_pow, ← hprod, mul_pow]
  rw [lucasU_eq_geom_sum hVg.symm hQg.symm m, Int.cast_prod]
  have hprod_lhs : ∏ d ∈ n.divisors \ g.divisors, (lucasCyclotomic d P Q : ℂ) =
      ∏ d ∈ n.divisors \ g.divisors, ∏ ζ ∈ primitiveRoots d ℂ, (α - ζ * β) := by
    refine Finset.prod_congr rfl fun d hd => ?_
    have hd_mem := Finset.mem_sdiff.mp hd
    have hd_ne1 : d ≠ 1 := fun h1 => hd_mem.2 (h1 ▸ Nat.one_mem_divisors.mpr (by omega))
    have hd_pos := Nat.pos_of_mem_divisors hd_mem.1
    exact lucasCyclotomic_eq_prod_primitiveRoots (by omega) hsum hprod
  rw [hprod_lhs]
  have htot_sdiff : ∑ d ∈ n.divisors \ g.divisors, d.totient = g * (m - 1) := by
    have hadd := Finset.sum_sdiff hsub (f := Nat.totient)
    rw [Nat.sum_totient g, Nat.sum_totient n] at hadd
    zify [show g ≤ n by omega, show 1 ≤ m by omega] at hadd ⊢
    nlinarith
  by_cases hβ : β = 0
  · subst hβ
    simp only [mul_zero, sub_zero, Finset.prod_const]
    have hcard : ∀ d ∈ n.divisors \ g.divisors, (primitiveRoots d ℂ).card = d.totient := fun d hd =>
      (Complex.isPrimitiveRoot_exp d (Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hd).1).ne').card_primitiveRoots
    rw [Finset.prod_congr rfl (fun d hd => by rw [hcard d hd]), Finset.prod_pow_eq_pow_sum, htot_sdiff]
    rw [Finset.sum_eq_single (m - 1)]
    · simp only [Nat.sub_self, pow_zero, mul_one, ← pow_mul]
    · intro j hj hne
      have hj_lt : j < m - 1 := by have := Finset.mem_range.mp hj; omega
      rw [zero_pow (by omega), zero_pow (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · have hpoly : ∏ d ∈ n.divisors \ g.divisors, cyclotomic d ℂ =
        ∑ j ∈ Finset.range m, (X : ℂ[X]) ^ (g * j) := by
      have hXg_ne : ((X : ℂ[X]) ^ g - 1) ≠ 0 := by
        intro h0
        have hdeg := congrArg Polynomial.natDegree h0
        rw [← map_one C, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
        omega
      apply mul_left_cancel₀ hXg_ne
      have h1 : (X ^ g - 1 : ℂ[X]) * ∏ d ∈ n.divisors \ g.divisors, cyclotomic d ℂ = X ^ n - 1 := by
        rw [← prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < g) ℂ,
            mul_comm, Finset.prod_sdiff hsub, prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < n) ℂ]
      have h2 : (X ^ g - 1 : ℂ[X]) * ∑ j ∈ Finset.range m, (X : ℂ[X]) ^ (g * j) = X ^ n - 1 := by
        rw [← hmul, pow_mul]
        have := geom_sum_mul ((X : ℂ[X]) ^ g) m
        rw [mul_comm] at this
        simpa [← pow_mul] using this
      rw [h1, h2]
    have heval := congrArg (eval (α / β)) hpoly
    simp only [eval_prod, eval_finsetSum, eval_pow, eval_X] at heval
    have hmul_lhs : β ^ (g * (m - 1)) * ∏ d ∈ n.divisors \ g.divisors, eval (α / β) (cyclotomic d ℂ) =
        ∏ d ∈ n.divisors \ g.divisors, ∏ ζ ∈ primitiveRoots d ℂ, (α - ζ * β) := by
      have hβ_prod : β ^ (g * (m - 1)) = ∏ d ∈ n.divisors \ g.divisors, β ^ d.totient := by
        rw [Finset.prod_pow_eq_pow_sum, htot_sdiff]
      rw [hβ_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d hd => ?_
      have hd_pos := Nat.pos_of_mem_divisors (Finset.mem_sdiff.mp hd).1
      have hcard : (primitiveRoots d ℂ).card = d.totient :=
        (Complex.isPrimitiveRoot_exp d hd_pos.ne').card_primitiveRoots
      rw [cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp d hd_pos.ne'),
          eval_prod, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun ζ _ => ?_
      simp only [eval_sub, eval_X, eval_C]; field_simp [hβ]
    rw [← hmul_lhs, heval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ m - 1 := by have := Finset.mem_range.mp hj; omega
    rw [div_pow, ← pow_mul, ← pow_mul, show g * (m - 1) = g * j + g * (m - 1 - j) by
      zify [hj_le, show 1 ≤ m by omega]; ring, pow_add]
    field_simp [hβ]

/-- For `g ∣ n` with `1 ≤ g < n`, `lucasCyclotomic n P Q` divides `lucasU (lucasV P Q g) (Q ^ g) (n / g)`. -/
lemma lucasCyclotomic_dvd_lucasU_quot (P Q : ℤ)
    {g n : ℕ} (hg : 1 ≤ g) (hgn : g ∣ n) (hlt : g < n) :
    lucasCyclotomic n P Q ∣ lucasU (lucasV P Q g) (Q ^ g) (n / g) := by
  rw [← prod_sdiff_lucasCyclotomic_eq_lucasU_quot P Q hg hgn hlt]
  refine Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩, ?_⟩)
  intro hmem
  exact absurd (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hmem)) (by omega)

end NumberTheory.BHV
