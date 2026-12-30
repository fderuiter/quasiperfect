import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import NumberTheory.Basic

/-!
# `EuclideanDomain` and `UniqueFactorizationMonoid` on `ℤ[√(-2)]`
-/

namespace NumberTheory.DiophantinePower

/-! ### Part 1: `EuclideanDomain` and `UniqueFactorizationMonoid` on `Zsqrtd (-2)` -/

/-- Explicit norm formula for `z : Zsqrtd (-2)`: `z.norm = z.re ^ 2 + 2 * z.im ^ 2`. -/
lemma norm_zsqrtd_neg_two (z : Zsqrtd (-2)) :
    z.norm = z.re ^ 2 + 2 * z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

/-- The norm on `Zsqrtd (-2)` is nonnegative. -/
lemma norm_nonneg_z2 (z : Zsqrtd (-2)) : 0 ≤ z.norm :=
  Zsqrtd.norm_nonneg (by norm_num : (-2 : ℤ) ≤ 0) z

/-- The norm on `Zsqrtd (-2)` vanishes if and only if the element is zero. -/
lemma norm_eq_zero_iff_z2 (z : Zsqrtd (-2)) : z.norm = 0 ↔ z = 0 :=
  Zsqrtd.norm_eq_zero_iff (by norm_num : (-2 : ℤ) < 0) z

/-- Every nonzero element of `Zsqrtd (-2)` has strictly positive norm. -/
lemma norm_pos_of_ne_zero_z2 {z : Zsqrtd (-2)} (hz : z ≠ 0) : 0 < z.norm := by
  have h0 : 0 ≤ z.norm := norm_nonneg_z2 z
  have hne : z.norm ≠ 0 := mt (norm_eq_zero_iff_z2 z).mp hz
  omega

/-- `Zsqrtd (-2)` has no zero divisors (hence is an integral domain). -/
instance instNoZeroDivisorsZsqrtdNegTwo : NoZeroDivisors (Zsqrtd (-2)) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have hn : x.norm * y.norm = 0 := by
      rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((norm_eq_zero_iff_z2 x).mp hx)
    · exact Or.inr ((norm_eq_zero_iff_z2 y).mp hy)

instance instIsDomainZsqrtdNegTwo : IsDomain (Zsqrtd (-2)) :=
  NoZeroDivisors.to_isDomain _

/-- Nearest-integer quotient `⌊(2a + b) / (2b)⌋` for `b > 0`. -/
def roundDiv (a b : ℤ) : ℤ :=
  (2 * a + b) / (2 * b)

/-- Nearest-integer rounding bound: for `b > 0`, `|2(a - roundDiv a b * b)| ≤ b`,
    equivalently `4 * (a - roundDiv a b * b) ^ 2 ≤ b ^ 2`. -/
lemma four_mul_roundDiv_rem_sq_le (a b : ℤ) (hb : 0 < b) :
    4 * (a - roundDiv a b * b) ^ 2 ≤ b ^ 2 := by
  unfold roundDiv
  have h2b : 0 < 2 * b := by omega
  have hmod_nonneg : 0 ≤ (2 * a + b) % (2 * b) := Int.emod_nonneg _ h2b.ne'
  have hmod_lt : (2 * a + b) % (2 * b) < 2 * b := Int.emod_lt_of_pos _ h2b
  have hdiv : 2 * b * ((2 * a + b) / (2 * b)) + (2 * a + b) % (2 * b) = 2 * a + b :=
    Int.mul_ediv_add_emod (2 * a + b) (2 * b)
  set r := (2 * a + b) % (2 * b)
  have h2diff : 2 * (a - ((2 * a + b) / (2 * b)) * b) = r - b := by linarith
  have hlo : -b ≤ r - b := by omega
  have hhi : r - b ≤ b := by omega
  have hsq : (r - b) ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith

/-- Quotient in `Zsqrtd (-2)` via nearest-integer division on `x * star y / y.norm`. -/
def divZ2 (x y : Zsqrtd (-2)) : Zsqrtd (-2) :=
  if y = 0 then 0
  else
    let p := x * star y
    ⟨roundDiv p.re y.norm, roundDiv p.im y.norm⟩

/-- Remainder in `Zsqrtd (-2)` paired with `divZ2`. -/
def modZ2 (x y : Zsqrtd (-2)) : Zsqrtd (-2) :=
  x - divZ2 x y * y

/-- Norm contraction for `modZ2`: `4 * (modZ2 x y).norm ≤ 3 * y.norm` for `y ≠ 0`. -/
lemma four_mul_norm_modZ2_le (x y : Zsqrtd (-2)) (hy : y ≠ 0) :
    4 * (modZ2 x y).norm ≤ 3 * y.norm := by
  have hn_pos : 0 < y.norm := norm_pos_of_ne_zero_z2 hy
  set p := x * star y
  set q : Zsqrtd (-2) := ⟨roundDiv p.re y.norm, roundDiv p.im y.norm⟩
  have hdiv_eq : divZ2 x y = q := by
    unfold divZ2
    simp only [if_neg hy, p, q]
  have hmul_star : modZ2 x y * star y = ⟨p.re - q.re * y.norm, p.im - q.im * y.norm⟩ := by
    have h1 : modZ2 x y * star y = x * star y - q * (y * star y) := by
      unfold modZ2
      rw [hdiv_eq]
      ring
    rw [h1, ← Zsqrtd.norm_eq_mul_conj]
    ext <;> simp [p, q]
  have hnorm_prod : (modZ2 x y).norm * y.norm =
      (p.re - q.re * y.norm) ^ 2 + 2 * (p.im - q.im * y.norm) ^ 2 := by
    have h := congr_arg Zsqrtd.norm hmul_star
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at h
    conv_rhs at h => rw [norm_zsqrtd_neg_two]
    exact h
  have hre : 4 * (p.re - q.re * y.norm) ^ 2 ≤ y.norm ^ 2 :=
    four_mul_roundDiv_rem_sq_le p.re y.norm hn_pos
  have him : 4 * (p.im - q.im * y.norm) ^ 2 ≤ y.norm ^ 2 :=
    four_mul_roundDiv_rem_sq_le p.im y.norm hn_pos
  have h4prod : 4 * ((modZ2 x y).norm * y.norm) ≤ 3 * (y.norm * y.norm) := by
    nlinarith
  nlinarith

/-- Strict norm decrease for `modZ2`: `(modZ2 x y).norm < y.norm` for `y ≠ 0`. -/
lemma norm_modZ2_lt (x y : Zsqrtd (-2)) (hy : y ≠ 0) :
    (modZ2 x y).norm < y.norm := by
  have hn_pos : 0 < y.norm := norm_pos_of_ne_zero_z2 hy
  have h4 := four_mul_norm_modZ2_le x y hy
  omega

/-- Self-contained `EuclideanDomain` instance on `Zsqrtd (-2)`. -/
noncomputable instance instEuclideanDomainZsqrtdNegTwo : EuclideanDomain (Zsqrtd (-2)) where
  quotient := divZ2
  quotient_zero x := by unfold divZ2; simp
  remainder := modZ2
  quotient_mul_add_remainder_eq a b := by
    unfold modZ2
    ring
  r x y := x.norm.natAbs < y.norm.natAbs
  r_wellFounded := InvImage.wf (fun z : Zsqrtd (-2) => z.norm.natAbs) wellFounded_lt
  remainder_lt a b hb := by
    have hlt : (modZ2 a b).norm < b.norm := norm_modZ2_lt a b hb
    have h0 : 0 ≤ (modZ2 a b).norm := norm_nonneg_z2 (modZ2 a b)
    have hb0 : 0 ≤ b.norm := norm_nonneg_z2 b
    omega
  mul_left_not_lt a b hb := by
    have hb_pos : 0 < b.norm := norm_pos_of_ne_zero_z2 hb
    have ha0 : 0 ≤ a.norm := norm_nonneg_z2 a
    have hmul : (a * b).norm = a.norm * b.norm := Zsqrtd.norm_mul a b
    have hle : a.norm ≤ a.norm * b.norm := by nlinarith
    intro hlt
    have hab0 : 0 ≤ (a * b).norm := norm_nonneg_z2 (a * b)
    omega

/-- `Zsqrtd (-2)` is a unique factorization domain (derived from `EuclideanDomain`). -/
instance instUniqueFactorizationMonoidZsqrtdNegTwo :
    UniqueFactorizationMonoid (Zsqrtd (-2)) :=
  inferInstance

/-- Unit characterization in `Zsqrtd (-2)`: the only units are `1` and `-1`. -/
@[ualbf_core_theorem]
theorem isUnit_iff_eq_one_or_neg_one (z : Zsqrtd (-2)) :
    IsUnit z ↔ z = 1 ∨ z = -1 := by
  constructor
  · intro hz
    have hnorm : z.norm = 1 :=
      (Zsqrtd.norm_eq_one_iff' (by norm_num : (-2 : ℤ) ≤ 0) z).mpr hz
    rw [norm_zsqrtd_neg_two] at hnorm
    have him : z.im = 0 := by
      by_contra hne
      have hsq : 1 ≤ z.im ^ 2 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have hre : 0 ≤ z.re ^ 2 := sq_nonneg z.re
      nlinarith
    rw [him] at hnorm
    have hre_sq : z.re ^ 2 = 1 := by linarith
    have hre_cases : z.re = 1 ∨ z.re = -1 := by
      have : (z.re - 1) * (z.re + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · left; omega
      · right; omega
    rcases hre_cases with h1 | hneg1
    · left
      ext <;> simp [h1, him]
    · right
      ext <;> simp [hneg1, him]
  · rintro (rfl | rfl)
    · exact isUnit_one
    · exact isUnit_one.neg


end NumberTheory.DiophantinePower
