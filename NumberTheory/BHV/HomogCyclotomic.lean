import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Zify
import NumberTheory.Basic
import NumberTheory.BHV.Lucas

/-!
# Homogenized Cyclotomic Polynomials & Sharp Zsigmondy Lower Bounds

Defines `homogCyclotomic n a b = Φ_n(a, b)` and proves sharp lower bounds replacing
the `2^φ(n)` bound:
- `homogCyclotomic_gt_one`: `1 < |Φ_n(a, b)|` for all `1 ≤ b < a` and `n ≥ 2`.
- `homogCyclotomic_prime_pow_gt_prime`: `p < |Φ_{p^e}(a, b)|` for prime power `p^e ≥ 3`.
- `homogCyclotomic_gt_prime_of_mul`: `p < |Φ_{p^e * m}(a, b)|` for odd prime `p ∤ m`, `m ≥ 2`,
  `(a, b, p^e * m) ≠ (2, 1, 6)`, via `Φ_{p * m}(A, B) * Φ_m(A, B) = Φ_m(A^p, B^p)`.

ZERO `IsQuasiperfect` hypotheses.
-/

namespace NumberTheory.BHV

open Finset Nat Polynomial

/-- Homogenized `n`-th cyclotomic polynomial evaluated at `(a, b)`: `Φ_n(a, b)`. -/
noncomputable def homogCyclotomic (n : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (n.totient + 1), (cyclotomic n ℤ).coeff i * a ^ i * b ^ (n.totient - i)

lemma homogCyclotomic_cast_rat (n : ℕ) (a b : ℤ) (hb : b ≠ 0) :
    (homogCyclotomic n a b : ℚ) =
      (b : ℚ) ^ n.totient * eval ((a : ℚ) / (b : ℚ)) (cyclotomic n ℚ) := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [eval_eq_sum_range, natDegree_cyclotomic n ℚ, Finset.mul_sum]
  unfold homogCyclotomic; push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ n.totient := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcoeff : ((cyclotomic n ℤ).coeff i : ℚ) = (cyclotomic n ℚ).coeff i := by
    rw [← Polynomial.map_cyclotomic n (Int.castRingHom ℚ), Polynomial.coeff_map]; rfl
  rw [hcoeff, div_pow, show (b : ℚ) ^ n.totient = (b : ℚ) ^ (n.totient - i) * (b : ℚ) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hi_le]]
  field_simp [hbQ]

/-- Product identity: `∏_{d ∣ n} Φ_d(a, b) = a^n - b^n` for `n > 0` and `b ≠ 0`. -/
theorem prod_homogCyclotomic_eq_sub {n : ℕ} (hn : 0 < n) {a b : ℤ} (hb : b ≠ 0) :
    ∏ d ∈ n.divisors, homogCyclotomic d a b = a ^ n - b ^ n := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hQ : ((∏ d ∈ n.divisors, homogCyclotomic d a b : ℤ) : ℚ) = ((a ^ n - b ^ n : ℤ) : ℚ) := by
    push_cast
    rw [Finset.prod_congr rfl fun d _ => homogCyclotomic_cast_rat d a b hb,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient n]
    have hprod := congr_arg (eval ((a : ℚ) / (b : ℚ))) (prod_cyclotomic_eq_X_pow_sub_one hn ℚ)
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at hprod
    rw [hprod, div_pow]; field_simp [hbQ]
  exact_mod_cast hQ

lemma homogCyclotomic_dvd_sub {n : ℕ} (hn : 0 < n) {a b : ℤ} (hb : b ≠ 0) :
    homogCyclotomic n a b ∣ a ^ n - b ^ n := by
  rw [← prod_homogCyclotomic_eq_sub hn hb]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩)

lemma homogCyclotomic_cast_complex (n : ℕ) (hn : 0 < n) (a b : ℤ) (hb : b ≠ 0) :
    ((homogCyclotomic n a b : ℤ) : ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, ((a : ℂ) - ζ * (b : ℂ)) := by
  have hbC : (b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hC : ((homogCyclotomic n a b : ℤ) : ℂ) =
      (b : ℂ) ^ n.totient * eval ((a : ℂ) / (b : ℂ)) (cyclotomic n ℂ) := by
    have h1 := congr_arg (algebraMap ℚ ℂ) (homogCyclotomic_cast_rat n a b hb)
    simp only [map_intCast, map_mul, map_pow] at h1
    rw [h1]; congr 1
    rw [← Polynomial.map_cyclotomic n (algebraMap ℚ ℂ), Polynomial.eval_map,
        Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    simp
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n hn.ne'
  have hcyc := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim
  have hcard : (primitiveRoots n ℂ).card = n.totient := hprim.card_primitiveRoots
  rw [hcyc, eval_prod] at hC
  rw [hC, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun ζ _ => ?_
  simp only [eval_sub, eval_X, eval_C]; field_simp [hbC]

/-- Triangle-inequality lower and upper bounds:
    `(A - B)^φ(m) ≤ |Φ_m(A, B)| ≤ (A + B)^φ(m)` for `1 ≤ B < A` and `m ≥ 1`. -/
lemma homogCyclotomic_norm_bounds {A B m : ℕ} (hB : 1 ≤ B) (hAB : B < A) (hm : 0 < m) :
    (A - B) ^ m.totient ≤ (homogCyclotomic m A B).natAbs ∧
    (homogCyclotomic m A B).natAbs ≤ (A + B) ^ m.totient := by
  have hC := homogCyclotomic_cast_complex m hm A B (by omega)
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  have hcard : (primitiveRoots m ℂ).card = m.totient := hprim.card_primitiveRoots
  have hnorm_eq : ‖((homogCyclotomic m A B : ℤ) : ℂ)‖ = ((homogCyclotomic m A B).natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
  constructor
  · have hlo : (((A - B : ℕ) : ℝ) ^ m.totient) ≤ ‖((homogCyclotomic m A B : ℤ) : ℂ)‖ := by
      rw [hC, norm_prod, ← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun ζ hζ => ?_
      have hζ_norm : ‖ζ‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hm.ne').mp
          (by rw [← norm_pow, ((mem_primitiveRoots hm).mp hζ).pow_eq_one, norm_one])
      have hsub : ((A - B : ℕ) : ℝ) = (A : ℝ) - (B : ℝ) := Nat.cast_sub (le_of_lt hAB)
      rw [hsub]
      calc (A : ℝ) - (B : ℝ) = ‖(A : ℂ)‖ - ‖ζ * (B : ℂ)‖ := by
            rw [norm_mul, hζ_norm, one_mul, Complex.norm_natCast, Complex.norm_natCast]
        _ ≤ ‖(A : ℂ) - ζ * (B : ℂ)‖ := norm_sub_norm_le _ _
    rw [hnorm_eq] at hlo; exact_mod_cast hlo
  · have hhi : ‖((homogCyclotomic m A B : ℤ) : ℂ)‖ ≤ (((A + B : ℕ) : ℝ) ^ m.totient) := by
      rw [hC, norm_prod, ← hcard, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ζ hζ => ?_
      have hζ_norm : ‖ζ‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hm.ne').mp
          (by rw [← norm_pow, ((mem_primitiveRoots hm).mp hζ).pow_eq_one, norm_one])
      calc ‖(A : ℂ) - ζ * (B : ℂ)‖ ≤ ‖(A : ℂ)‖ + ‖ζ * (B : ℂ)‖ := norm_sub_le _ _
        _ = (A : ℝ) + (B : ℝ) := by
            rw [norm_mul, hζ_norm, one_mul, Complex.norm_natCast, Complex.norm_natCast]
        _ = ((A + B : ℕ) : ℝ) := by push_cast; rfl
    rw [hnorm_eq] at hhi; exact_mod_cast hhi

/-- Strict lower bound `1 < |Φ_n(a, b)|` for all `1 ≤ b < a` and `n ≥ 2`. -/
lemma homogCyclotomic_gt_one {a b n : ℕ} (hb : 1 ≤ b) (hab : b < a) (hn : 2 ≤ n) :
    1 < (homogCyclotomic n a b).natAbs := by
  have hC := homogCyclotomic_cast_complex n (by omega) a b (by omega)
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n (by omega)
  have hnonempty : (primitiveRoots n ℂ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard := hprim.card_primitiveRoots
    rw [hemp, Finset.card_empty] at hcard
    have := Nat.totient_pos.mpr (by omega : 0 < n); omega
  have hgt : (1 : ℝ) < ‖((homogCyclotomic n a b : ℤ) : ℂ)‖ := by
    rw [hC, norm_prod]
    obtain ⟨ζ0, hζ0⟩ := hnonempty
    rw [← Finset.mul_prod_erase _ _ hζ0]
    have hge1 : ∀ ζ ∈ primitiveRoots n ℂ, (1 : ℝ) ≤ ‖((a : ℤ) : ℂ) - ζ * ((b : ℤ) : ℂ)‖ := fun ζ hζ => by
      have hζ_prim := (mem_primitiveRoots (by omega : 0 < n)).mp hζ
      have hζ_norm : ‖ζ‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega : n ≠ 0)).mp
          (by rw [← norm_pow, hζ_prim.pow_eq_one, norm_one])
      have htri : (a : ℝ) - (b : ℝ) ≤ ‖((a : ℤ) : ℂ) - ζ * ((b : ℤ) : ℂ)‖ := by
        calc (a : ℝ) - (b : ℝ) = ‖((a : ℤ) : ℂ)‖ - ‖ζ * ((b : ℤ) : ℂ)‖ := by
              rw [norm_mul, hζ_norm, one_mul, Complex.norm_intCast, Complex.norm_intCast]
              simp
          _ ≤ ‖((a : ℤ) : ℂ) - ζ * ((b : ℤ) : ℂ)‖ := norm_sub_norm_le _ _
      have haR : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hab
      linarith
    have hrest : (1 : ℝ) ≤ ∏ ζ ∈ (primitiveRoots n ℂ).erase ζ0, ‖((a : ℤ) : ℂ) - ζ * ((b : ℤ) : ℂ)‖ :=
      Finset.one_le_prod fun ζ hζ => hge1 ζ (Finset.mem_of_mem_erase hζ)
    have hgt1 : (1 : ℝ) < ‖((a : ℤ) : ℂ) - ζ0 * ((b : ℤ) : ℂ)‖ := by
      have hζ_prim := (mem_primitiveRoots (by omega : 0 < n)).mp hζ0
      have hζ_norm : ‖ζ0‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg ζ0) (by omega : n ≠ 0)).mp
          (by rw [← norm_pow, hζ_prim.pow_eq_one, norm_one])
      have hζ_ne1 : ζ0 ≠ 1 := fun h1 => by
        have := hζ_prim.eq_orderOf; rw [h1, orderOf_one] at this; omega
      have hnorm_sq : ζ0.re ^ 2 + ζ0.im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq ζ0; rw [hζ_norm, one_pow, Complex.normSq_apply] at this
        nlinarith
      have hre_lt1 : ζ0.re < 1 := by
        by_contra hge; push Not at hge
        have hre1 : ζ0.re = 1 := by nlinarith
        have him0 : ζ0.im = 0 := by nlinarith
        exact hζ_ne1 (Complex.ext (by simp [hre1]) (by simp [him0]))
      have hsq_gt : (1 : ℝ) < ‖((a : ℤ) : ℂ) - ζ0 * ((b : ℤ) : ℂ)‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.intCast_re, Complex.mul_re, Complex.intCast_im,
            mul_zero, sub_zero, Complex.sub_im, Complex.mul_im, zero_add, zero_sub]
        have haR : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hab
        have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        have hexp : ((a : ℝ) - ζ0.re * (b : ℝ)) * ((a : ℝ) - ζ0.re * (b : ℝ)) +
            (-(ζ0.im * (b : ℝ))) * (-(ζ0.im * (b : ℝ))) =
            ((a : ℝ) - (b : ℝ)) ^ 2 + 2 * (a : ℝ) * (b : ℝ) * (1 - ζ0.re) := by
          linear_combination (b : ℝ) ^ 2 * hnorm_sq
        have hcast_eq : (((a : ℤ) : ℝ) - ζ0.re * ((b : ℤ) : ℝ)) * (((a : ℤ) : ℝ) - ζ0.re * ((b : ℤ) : ℝ)) +
            (-(ζ0.im * ((b : ℤ) : ℝ))) * (-(ζ0.im * ((b : ℤ) : ℝ))) =
            ((a : ℝ) - (b : ℝ)) ^ 2 + 2 * (a : ℝ) * (b : ℝ) * (1 - ζ0.re) := by
          simpa using hexp
        rw [hcast_eq]
        have hsq1 : (1 : ℝ) ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := by nlinarith
        have hpos2 : (0 : ℝ) < 2 * (a : ℝ) * (b : ℝ) * (1 - ζ0.re) :=
          mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)) (by linarith)
        linarith
      nlinarith [norm_nonneg (((a : ℤ) : ℂ) - ζ0 * ((b : ℤ) : ℂ))]
    nlinarith
  rw [show ‖((homogCyclotomic n a b : ℤ) : ℂ)‖ = ((homogCyclotomic n a b).natAbs : ℝ) by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp] at hgt
  exact_mod_cast hgt

/-- Homogenized cyclotomic prime-power identity: for prime `p` and `e ≥ 1`,
    `Φ_{p^e}(a, b) = ∑_{i < p} (a^{p^{e-1}})^i * (b^{p^{e-1}})^{p-1-i}`. -/
lemma homogCyclotomic_prime_pow_eq {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) (a b : ℤ) (hb : b ≠ 0) :
    homogCyclotomic (p ^ e) a b =
      ∑ i ∈ Finset.range p, (a ^ (p ^ (e - 1))) ^ i * (b ^ (p ^ (e - 1))) ^ (p - 1 - i) := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  haveI : Fact p.Prime := ⟨hp⟩
  have hQ : ((homogCyclotomic (p ^ e) a b : ℤ) : ℚ) =
      ((∑ i ∈ Finset.range p, (a ^ (p ^ (e - 1))) ^ i * (b ^ (p ^ (e - 1))) ^ (p - 1 - i) : ℤ) : ℚ) := by
    rw [homogCyclotomic_cast_rat (p ^ e) a b hb]
    have hcyc : cyclotomic (p ^ e) ℚ = ∑ i ∈ Finset.range p, (X ^ (p ^ (e - 1))) ^ i := by
      have he1 : e = (e - 1) + 1 := by omega
      conv_lhs => rw [he1, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp]
    rw [hcyc, eval_finsetSum, Finset.mul_sum]
    have htot : (p ^ e).totient = (p - 1) * p ^ (e - 1) := by
      rw [Nat.totient_prime_pow hp (by omega : 0 < e), mul_comm]
    push_cast
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt : i < p := Finset.mem_range.mp hi
    simp only [eval_pow, eval_X, div_pow, ← pow_mul]
    have hexp_eq : (p - 1) * p ^ (e - 1) = p ^ (e - 1) * (p - 1 - i) + p ^ (e - 1) * i := by
      rw [← mul_add, Nat.sub_add_cancel (by omega), mul_comm]
    rw [htot, hexp_eq, pow_add]
    field_simp [hbQ]
  exact_mod_cast hQ

/-- For prime power `n = p^e ≥ 3` and `1 ≤ b < a`, `p < |Φ_{p^e}(a, b)|`. -/
lemma homogCyclotomic_prime_pow_gt_prime {a b p e : ℕ}
    (hb : 1 ≤ b) (hab : b < a) (hp : p.Prime) (he : 1 ≤ e) (hpe : 3 ≤ p ^ e) :
    p < (homogCyclotomic (p ^ e) a b).natAbs := by
  have heq := homogCyclotomic_prime_pow_eq hp he (a : ℤ) (b : ℤ) (by omega)
  have hcast : homogCyclotomic (p ^ e) a b =
      ((∑ i ∈ Finset.range p, (a ^ (p ^ (e - 1))) ^ i * (b ^ (p ^ (e - 1))) ^ (p - 1 - i) : ℕ) : ℤ) := by
    rw [heq]; push_cast; rfl
  rw [hcast, Int.natAbs_natCast]
  set A := a ^ (p ^ (e - 1))
  set B := b ^ (p ^ (e - 1))
  have hA2 : 2 ≤ A := le_trans (by omega : 2 ≤ a) (le_self_pow₀ (by omega) (pow_ne_zero _ hp.ne_zero))
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have hlast_mem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by have := hp.two_le; omega)
  have hsum_ge : A ^ (p - 1) + 1 ≤ ∑ i ∈ Finset.range p, A ^ i * B ^ (p - 1 - i) := by
    have hpair : ({0, p - 1} : Finset ℕ) ⊆ Finset.range p := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset (f := fun i => A ^ i * B ^ (p - 1 - i)) hpair
    rw [Finset.sum_pair (by have := hp.two_le; omega)] at hle
    dsimp only at hle
    have h1 : 1 ≤ A ^ 0 * B ^ (p - 1 - 0) := by simpa using Nat.one_le_pow _ _ hB1
    have h2 : A ^ (p - 1) ≤ A ^ (p - 1) * B ^ (p - 1 - (p - 1)) := by simp
    omega
  by_cases hp2 : p = 2
  · subst hp2
    have he2 : 2 ≤ e := by
      by_contra hlt; have he1 : e = 1 := by omega
      rw [he1] at hpe; norm_num at hpe
    have hA4 : 4 ≤ A := le_trans (by norm_num : 4 ≤ 2 ^ 2)
      (le_trans (Nat.pow_le_pow_right (by decide) (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))))
        (Nat.pow_le_pow_left (by omega : 2 ≤ a) _))
    have : 4 ≤ A ^ (2 - 1) := by simpa using hA4
    omega
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpow_ge : p < 2 ^ (p - 1) + 1 := by
      have h2 : ∀ k : ℕ, 2 ≤ k → k + 1 < 2 ^ k + 1 := by
        intro k hk; induction k with
        | zero => omega
        | succ k ih =>
          rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
          · norm_num
          · have := ih hk2; rw [pow_succ]; omega
      have := h2 (p - 1) (by omega); omega
    have hAp : 2 ^ (p - 1) ≤ A ^ (p - 1) := Nat.pow_le_pow_left hA2 (p - 1)
    omega

/-- Multiplicative identity: for prime `p` with `p ∤ m` and `m ≥ 1`,
    `Φ_{p * m}(a, b) * Φ_m(a, b) = Φ_m(a^p, b^p)`. -/
lemma homogCyclotomic_mul_prime_not_dvd {p m : ℕ} (hp : p.Prime) (_hm : 0 < m) (hndvd : ¬ (p ∣ m))
    (a b : ℤ) (hb : b ≠ 0) :
    homogCyclotomic (p * m) a b * homogCyclotomic m a b = homogCyclotomic m (a ^ p) (b ^ p) := by
  have hbp : b ^ p ≠ 0 := pow_ne_zero p hb
  have hQ : ((homogCyclotomic (p * m) a b * homogCyclotomic m a b : ℤ) : ℚ) =
      ((homogCyclotomic m (a ^ p) (b ^ p) : ℤ) : ℚ) := by
    push_cast
    rw [homogCyclotomic_cast_rat (p * m) a b hb, homogCyclotomic_cast_rat m a b hb,
        homogCyclotomic_cast_rat m (a ^ p) (b ^ p) hbp]
    have hcyc := Polynomial.cyclotomic_expand_eq_cyclotomic_mul (R := ℚ) hp hndvd
    have hev := congr_arg (eval ((a : ℚ) / (b : ℚ))) hcyc
    rw [Polynomial.expand_eval, eval_mul, mul_comm m p] at hev
    have htot : (p * m).totient + m.totient = p * m.totient := by
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
      rw [Nat.totient_mul hcop, Nat.totient_prime hp]
      have : 1 ≤ p := hp.one_lt.le
      zify [this]; ring
    calc (b : ℚ) ^ (p * m).totient * eval ((a : ℚ) / (b : ℚ)) (cyclotomic (p * m) ℚ) *
          ((b : ℚ) ^ m.totient * eval ((a : ℚ) / (b : ℚ)) (cyclotomic m ℚ))
        = (b : ℚ) ^ ((p * m).totient + m.totient) *
            (eval ((a : ℚ) / (b : ℚ)) (cyclotomic (p * m) ℚ) * eval ((a : ℚ) / (b : ℚ)) (cyclotomic m ℚ)) := by
          rw [pow_add]; ring
      _ = (b : ℚ) ^ (p * m.totient) * eval (((a : ℚ) / (b : ℚ)) ^ p) (cyclotomic m ℚ) := by
          rw [htot, ← hev]
      _ = ((b ^ p : ℤ) : ℚ) ^ m.totient * eval (((a ^ p : ℤ) : ℚ) / ((b ^ p : ℤ) : ℚ)) (cyclotomic m ℚ) := by
          rw [pow_mul, div_pow]; push_cast; rfl
  exact_mod_cast hQ

/-- Reduction of prime-power multiplicity: for prime `p` with `p ∣ k`,
    `Φ_{p * k}(a, b) = Φ_k(a^p, b^p)`. -/
lemma homogCyclotomic_mul_prime_dvd {p k : ℕ} (hp : p.Prime) (hdvd : p ∣ k) (a b : ℤ) (hb : b ≠ 0) :
    homogCyclotomic (p * k) a b = homogCyclotomic k (a ^ p) (b ^ p) := by
  have hbp : b ^ p ≠ 0 := pow_ne_zero p hb
  have hQ : ((homogCyclotomic (p * k) a b : ℤ) : ℚ) = ((homogCyclotomic k (a ^ p) (b ^ p) : ℤ) : ℚ) := by
    rw [homogCyclotomic_cast_rat (p * k) a b hb, homogCyclotomic_cast_rat k (a ^ p) (b ^ p) hbp]
    have hcyc := Polynomial.cyclotomic_expand_eq_cyclotomic (R := ℚ) hp hdvd
    have hev := congr_arg (eval ((a : ℚ) / (b : ℚ))) hcyc
    rw [Polynomial.expand_eval, mul_comm k p] at hev
    have htot : (p * k).totient = p * k.totient := by
      rw [Nat.totient_mul_of_prime_of_dvd hp hdvd]
    rw [htot, ← hev, pow_mul, div_pow]; push_cast; rfl
  exact_mod_cast hQ

/-- Iterated reduction: `Φ_{p^(t+1) * m}(a, b) = Φ_{p * m}(a^(p^t), b^(p^t))`. -/
lemma homogCyclotomic_prime_pow_mul {p m : ℕ} (hp : p.Prime) :
    ∀ (t : ℕ) (a b : ℤ), b ≠ 0 →
      homogCyclotomic (p ^ (t + 1) * m) a b = homogCyclotomic (p * m) (a ^ (p ^ t)) (b ^ (p ^ t)) := by
  intro t
  induction t with
  | zero => intro a b _; simp
  | succ t ih =>
    intro a b hb
    have hidx : p ^ (t + 1 + 1) * m = p * (p ^ (t + 1) * m) := by ring
    have hdvd : p ∣ p ^ (t + 1) * m := ⟨p ^ t * m, by ring⟩
    rw [hidx, homogCyclotomic_mul_prime_dvd hp hdvd a b hb, ih (a ^ p) (b ^ p) (pow_ne_zero p hb)]
    rw [← pow_mul, ← pow_mul, show p * p ^ t = p ^ (t + 1) by rw [pow_succ']]

private lemma pow_sub_pow_gt_mul_add {A B p : ℕ} (hB : 1 ≤ B) (hAB : B < A)
    (hp : p.Prime) (hp3 : 3 ≤ p) (hne : ¬ (A = 2 ∧ B = 1 ∧ p = 3)) :
    p * (A + B) < A ^ p - B ^ p := by
  have hBp_lt_Ap : B ^ p < A ^ p := Nat.pow_lt_pow_left hAB (by omega)
  suffices h : p * (A + B) + B ^ p < A ^ p by omega
  by_cases hp3_eq : p = 3
  · subst hp3_eq
    set d := A - B
    have hA_eq : A = B + d := by omega
    have hd1 : 1 ≤ d := by omega
    rw [hA_eq]
    have hexp : (B + d) ^ 3 = B ^ 3 + 3 * B ^ 2 * d + 3 * B * d ^ 2 + d ^ 3 := by ring
    rw [hexp]
    by_cases hB2 : 2 ≤ B
    · nlinarith
    · have hB1 : B = 1 := by omega
      subst hB1
      have hd2 : 2 ≤ d := by omega
      have hd_sq : 4 ≤ d ^ 2 := by nlinarith
      nlinarith
  · have hp5 : 5 ≤ p := by
      have hne4 : p ≠ 4 := fun h4 => by rw [h4] at hp; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    by_cases hA3 : 3 ≤ A
    · have hgeom : A ^ (p - 1) + B ^ p ≤ A ^ p := by
        have h1 : A ^ p - B ^ p = (A - B) * ∑ i ∈ Finset.range p, A ^ i * B ^ (p - 1 - i) := by
          have hZ := geom_sum₂_mul (A : ℤ) (B : ℤ) p
          have hcast : ((A ^ p - B ^ p : ℕ) : ℤ) =
              ((A - B : ℕ) : ℤ) * ((∑ i ∈ Finset.range p, A ^ i * B ^ (p - 1 - i) : ℕ) : ℤ) := by
            rw [Nat.cast_sub (le_of_lt hBp_lt_Ap), Nat.cast_sub (le_of_lt hAB)]; push_cast; linarith
          exact_mod_cast hcast
        have hlast : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
        have hterm : A ^ (p - 1) ≤ ∑ i ∈ Finset.range p, A ^ i * B ^ (p - 1 - i) := by
          calc A ^ (p - 1) = A ^ (p - 1) * B ^ (p - 1 - (p - 1)) := by simp
            _ ≤ ∑ i ∈ Finset.range p, A ^ i * B ^ (p - 1 - i) :=
                Finset.single_le_sum (f := fun i => A ^ i * B ^ (p - 1 - i)) (fun _ _ => Nat.zero_le _) hlast
        have : A ^ (p - 1) ≤ A ^ p - B ^ p := by
          rw [h1]; exact le_trans hterm (Nat.le_mul_of_pos_left _ (by omega))
        omega
      have h3pow : 2 * p < 3 ^ (p - 2) := by
        have haux : ∀ k : ℕ, 3 ≤ k → 2 * (k + 2) < 3 ^ k := by
          intro k hk; induction k with
          | zero => omega
          | succ k ih =>
            rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
            · norm_num
            · have := ih hk3; rw [pow_succ]; omega
        have := haux (p - 2) (by omega); omega
      have hAp1 : 2 * p * A < A ^ (p - 1) := by
        have h1 : 3 ^ (p - 2) * A ≤ A ^ (p - 2) * A := Nat.mul_le_mul_right A (Nat.pow_le_pow_left hA3 _)
        have h2 : A ^ (p - 2) * A = A ^ (p - 1) := by rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
        nlinarith
      nlinarith
    · have hA2 : A = 2 := by omega
      have hB1 : B = 1 := by omega
      subst hA2; subst hB1
      have h2pow : 3 * p + 1 < 2 ^ p := by
        have haux : ∀ k : ℕ, 5 ≤ k → 3 * k + 1 < 2 ^ k := by
          intro k hk; induction k with
          | zero => omega
          | succ k ih =>
            rcases eq_or_lt_of_le (show 4 ≤ k by omega) with rfl | hk5
            · norm_num
            · have := ih hk5; rw [pow_succ]; omega
        exact haux p hp5
      simp only [one_pow]; linarith

/-- Key bound replacing `2^φ(n)`: for `1 ≤ b < a`, `n = p^e * m` with `p` an odd prime,
    `e ≥ 1`, `m ≥ 2`, `p ∤ m`, `m ∣ p - 1`, and `(a, b, n) ≠ (2, 1, 6)`, we have `p < |Φ_n(a, b)|`. -/
lemma homogCyclotomic_gt_prime_of_mul {a b p e m : ℕ}
    (hb : 1 ≤ b) (hab : b < a) (hp : p.Prime) (hp3 : 3 ≤ p) (he : 1 ≤ e) (hm : 2 ≤ m)
    (hndvd : ¬ (p ∣ m)) (hm_dvd : m ∣ p - 1) (hne : ¬ (a = 2 ∧ b = 1 ∧ p ^ e * m = 6)) :
    p < (homogCyclotomic (p ^ e * m) a b).natAbs := by
  have he_eq : e = (e - 1) + 1 := by omega
  set A := a ^ (p ^ (e - 1))
  set B := b ^ (p ^ (e - 1))
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hAB : B < A := Nat.pow_lt_pow_left hab (pow_ne_zero _ hp.ne_zero)
  have hred : homogCyclotomic (p ^ e * m) a b = homogCyclotomic (p * m) A B := by
    conv_lhs => rw [he_eq]
    rw [homogCyclotomic_prime_pow_mul hp (e - 1) (a : ℤ) (b : ℤ) (by omega)]
    rfl
  rw [hred]
  have hne_ABp : ¬ (A = 2 ∧ B = 1 ∧ p = 3) := by
    rintro ⟨hA2, hB1', rfl⟩
    have hm2 : m = 2 := by have := Nat.le_of_dvd (by decide) hm_dvd; omega
    have ha2 : a = 2 := by
      have : 2 ≤ a := by omega
      have : a ≤ A := le_self_pow₀ (by omega) (pow_ne_zero _ (by decide))
      omega
    have hb1 : b = 1 := by omega
    have he1 : e = 1 := by
      by_contra hne1
      have hge3 : 3 ≤ 3 ^ (e - 1) := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      have : 8 ≤ A := le_trans (by norm_num : 8 ≤ 2 ^ 3) (by rw [show A = 2 ^ (3 ^ (e - 1)) by simp [A, ha2]]; exact Nat.pow_le_pow_right (by decide) hge3)
      omega
    exact hne ⟨ha2, hb1, by rw [he1, hm2]; norm_num⟩
  have hmul := homogCyclotomic_mul_prime_not_dvd hp (by omega : 0 < m) hndvd (A : ℤ) (B : ℤ) (by omega)
  have hnat_mul : (homogCyclotomic (p * m) A B).natAbs * (homogCyclotomic m A B).natAbs =
      (homogCyclotomic m (A ^ p) (B ^ p)).natAbs := by
    have := congr_arg Int.natAbs hmul
    simpa [Int.natAbs_mul] using this
  have hAp_gt_Bp : B ^ p < A ^ p := Nat.pow_lt_pow_left hAB (by omega)
  have hlo := (homogCyclotomic_norm_bounds (Nat.one_le_pow p B hB1) hAp_gt_Bp (by omega : 0 < m)).1
  have hhi := (homogCyclotomic_norm_bounds hB1 hAB (by omega : 0 < m)).2
  have hstep := pow_sub_pow_gt_mul_add hB1 hAB hp hp3 hne_ABp
  have htot_pos : 1 ≤ m.totient := Nat.totient_pos.mpr (by omega)
  have hpow_lt : (p * (A + B)) ^ m.totient < (A ^ p - B ^ p) ^ m.totient :=
    Nat.pow_lt_pow_left hstep (by omega)
  rw [mul_pow] at hpow_lt
  have hAB_pos : 0 < (A + B) ^ m.totient := Nat.pow_pos (by omega)
  have hprod_lt : p ^ m.totient * (A + B) ^ m.totient <
      (homogCyclotomic (p * m) A B).natAbs * (A + B) ^ m.totient := by
    calc p ^ m.totient * (A + B) ^ m.totient
        < (A ^ p - B ^ p) ^ m.totient := hpow_lt
      _ ≤ (homogCyclotomic m (A ^ p) (B ^ p)).natAbs := by simpa using hlo
      _ = (homogCyclotomic (p * m) A B).natAbs * (homogCyclotomic m A B).natAbs := hnat_mul.symm
      _ ≤ (homogCyclotomic (p * m) A B).natAbs * (A + B) ^ m.totient := Nat.mul_le_mul_left _ hhi
  have hp_pow_lt : p ^ m.totient < (homogCyclotomic (p * m) A B).natAbs :=
    Nat.lt_of_mul_lt_mul_right hprod_lt
  have hp_le_pow : p ≤ p ^ m.totient := le_self_pow₀ (by omega) (by omega)
  omega

end NumberTheory.BHV
