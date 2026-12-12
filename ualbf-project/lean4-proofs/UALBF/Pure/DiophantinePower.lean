import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic
import UALBF.Basic

/-!
# Pure Diophantine Power Equations via `ℤ[√(-2)]` UFD

Layer 1 general number-theory module with ZERO `IsQuasiperfect` hypotheses and
ZERO imports from `UALBF.QPN.*`:

- `EuclideanDomain (Zsqrtd (-2))` and `UniqueFactorizationMonoid (Zsqrtd (-2))` via
  nearest-integer division satisfying `4 * norm r ≤ 3 * norm b < 4 * norm b`.
- `isUnit_iff_eq_one_or_neg_one`: units of `ℤ[√(-2)]` are precisely `±1`.
- `two_mul_sq_add_one_eq_cube_iff`: `2 * m ^ 2 + 1 = y ^ 3 ↔ m = 0 ∧ y = 1`.
- `two_mul_sq_add_one_eq_pow_five_iff`:
  `2 * m ^ 2 + 1 = y ^ 5 ↔ (m = 0 ∧ y = 1) ∨ (m = 11 ∧ y = 3)`.
- `sigma_prime_sq_not_square`: `¬ IsSquare (sigma (p ^ 2))` for every prime `p`.
- `sigma_prime_pow_four_isSquare_iff`: `IsSquare (sigma (p ^ 4)) ↔ p = 3` for every prime `p`.
-/

namespace UALBF.Pure.DiophantinePower

open UALBF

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

/-! ### Part 2: Coprime Factorization in `Zsqrtd (-2)` and Odd-Power Equations -/

/-- For every `m : ℕ`, `1 + m√(-2)` and `1 - m√(-2)` are relatively prime in `Zsqrtd (-2)`. -/
lemma isRelPrime_one_add_mul_sqrtd_conj (m : ℕ) :
    IsRelPrime (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)) (⟨1, -(m : ℤ)⟩ : Zsqrtd (-2)) := by
  intro d hd1 hd2
  have hsum : d ∣ (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)) + ⟨1, -(m : ℤ)⟩ := dvd_add hd1 hd2
  have htwo : (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)) + ⟨1, -(m : ℤ)⟩ = 2 := by
    ext <;> simp
  rw [htwo] at hsum
  obtain ⟨u, hu⟩ := hsum
  obtain ⟨v, hv⟩ := hd1
  have hn4 : d.norm ∣ 4 := by
    refine ⟨u.norm, ?_⟩
    have h := congr_arg Zsqrtd.norm hu
    rw [Zsqrtd.norm_mul] at h
    have h2n : (2 : Zsqrtd (-2)).norm = 4 := by
      rw [norm_zsqrtd_neg_two]; norm_num
    linarith
  have hn_odd : d.norm ∣ 1 + 2 * (m : ℤ) ^ 2 := by
    refine ⟨v.norm, ?_⟩
    have h := congr_arg Zsqrtd.norm hv
    rw [Zsqrtd.norm_mul, norm_zsqrtd_neg_two] at h
    simpa [norm_zsqrtd_neg_two] using h
  have hd_nonneg : 0 ≤ d.norm := norm_nonneg_z2 d
  have hd_le4 : d.norm ≤ 4 := Int.le_of_dvd (by norm_num) hn4
  have hd_eq1 : d.norm = 1 := by
    obtain ⟨k, hk⟩ := hn4
    obtain ⟨l, hl⟩ := hn_odd
    have hne0 : d.norm ≠ 0 := by
      intro h0; rw [h0] at hk; omega
    have hne2 : d.norm ≠ 2 := by
      intro h2; rw [h2] at hl; omega
    have hne3 : d.norm ≠ 3 := by
      intro h3; rw [h3] at hk; omega
    have hne4 : d.norm ≠ 4 := by
      intro h4; rw [h4] at hl; omega
    omega
  exact (Zsqrtd.norm_eq_one_iff' (by norm_num : (-2 : ℤ) ≤ 0) d).mp hd_eq1

/-- If `2 * m ^ 2 + 1 = y ^ n` with `n` odd, then `1 + m√(-2)` is an exact `n`-th power
    in `Zsqrtd (-2)`. -/
lemma exists_pow_eq_one_add_sqrtd {m y n : ℕ} (hn_odd : Odd n)
    (heq : 2 * m ^ 2 + 1 = y ^ n) :
    ∃ a b : ℤ, (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)) = (⟨a, b⟩ : Zsqrtd (-2)) ^ n := by
  have hmul : (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)) * ⟨1, -(m : ℤ)⟩ = ((y : ℤ) : Zsqrtd (-2)) ^ n := by
    have hcast : ((2 * m ^ 2 + 1 : ℕ) : ℤ) = ((y ^ n : ℕ) : ℤ) := by exact_mod_cast heq
    have hcast' : (1 + 2 * (m : ℤ) ^ 2 : ℤ) = (y : ℤ) ^ n := by
      push_cast at hcast
      linarith
    have hpow_int : ((y : ℤ) : Zsqrtd (-2)) ^ n = (((y : ℤ) ^ n : ℤ) : Zsqrtd (-2)) := by
      rw [Int.cast_pow]
    rw [hpow_int, ← hcast']
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast]
      ring
    · simp only [Zsqrtd.im_mul, Zsqrtd.im_intCast]
      ring
  have hcop : IsRelPrime (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)) (⟨1, -(m : ℤ)⟩ : Zsqrtd (-2)) :=
    isRelPrime_one_add_mul_sqrtd_conj m
  letI : GCDMonoid (Zsqrtd (-2)) := EuclideanDomain.gcdMonoid (Zsqrtd (-2))
  have hgcd : IsUnit (gcd (⟨1, (m : ℤ)⟩ : Zsqrtd (-2)) (⟨1, -(m : ℤ)⟩ : Zsqrtd (-2))) :=
    hcop (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  obtain ⟨w, hw⟩ :=
    exists_associated_pow_of_mul_eq_pow hgcd hmul
  obtain ⟨u, hu⟩ := hw
  have hu_cases : (u : Zsqrtd (-2)) = 1 ∨ (u : Zsqrtd (-2)) = -1 :=
    (isUnit_iff_eq_one_or_neg_one (u : Zsqrtd (-2))).mp u.isUnit
  rcases hu_cases with h1 | hneg1
  · refine ⟨w.re, w.im, ?_⟩
    rw [← hu, h1, mul_one]
  · refine ⟨-w.re, -w.im, ?_⟩
    have hneg_w : (⟨-w.re, -w.im⟩ : Zsqrtd (-2)) = -w := by ext <;> simp
    rw [hneg_w, hn_odd.neg_pow, ← hu, hneg1, mul_neg_one]

/-- Exact integer solutions to `2 * m ^ 2 + 1 = y ^ 3` over `ℕ`: only `(m, y) = (0, 1)`. -/
@[ualbf_core_theorem]
theorem two_mul_sq_add_one_eq_cube_iff {m y : ℕ} :
    2 * m ^ 2 + 1 = y ^ 3 ↔ m = 0 ∧ y = 1 := by
  constructor
  · intro heq
    obtain ⟨a, b, hab⟩ := exists_pow_eq_one_add_sqrtd (by decide : Odd 3) heq
    have hpow3 : (⟨a, b⟩ : Zsqrtd (-2)) ^ 3 =
        ⟨a * (a ^ 2 - 6 * b ^ 2), b * (3 * a ^ 2 - 2 * b ^ 2)⟩ := by
      rw [pow_succ, pow_succ, pow_one]
      ext <;> simp <;> ring
    rw [hpow3] at hab
    have hre : a * (a ^ 2 - 6 * b ^ 2) = 1 := (congr_arg Zsqrtd.re hab).symm
    have him : b * (3 * a ^ 2 - 2 * b ^ 2) = (m : ℤ) := (congr_arg Zsqrtd.im hab).symm
    have ha_cases : a = 1 ∨ a = -1 := by
      have hdvd : a ∣ 1 := ⟨a ^ 2 - 6 * b ^ 2, hre.symm⟩
      exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdvd)
    have hb0 : b = 0 := by
      rcases ha_cases with rfl | rfl
      · have : 6 * b ^ 2 = 0 := by linarith
        nlinarith
      · have : 6 * b ^ 2 = 2 := by linarith
        omega
    rw [hb0, zero_mul] at him
    have hm0 : m = 0 := by omega
    rw [hm0] at heq
    have hy1 : y = 1 := by
      have hy_le : y ≤ 1 := by
        by_contra hgt
        have hy2 : 2 ≤ y := by omega
        have : 8 ≤ y ^ 3 := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ y ^ 3 := Nat.pow_le_pow_left hy2 3
        omega
      have hy_ge : 1 ≤ y := by
        by_contra hlt
        have hy0 : y = 0 := by omega
        rw [hy0] at heq
        norm_num at heq
      omega
    exact ⟨hm0, hy1⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- Exact integer solutions to `2 * m ^ 2 + 1 = y ^ 5` over `ℕ`:
    only `(m, y) = (0, 1)` and `(m, y) = (11, 3)`. -/
@[ualbf_core_theorem]
theorem two_mul_sq_add_one_eq_pow_five_iff {m y : ℕ} :
    2 * m ^ 2 + 1 = y ^ 5 ↔ (m = 0 ∧ y = 1) ∨ (m = 11 ∧ y = 3) := by
  constructor
  · intro heq
    obtain ⟨a, b, hab⟩ := exists_pow_eq_one_add_sqrtd (by decide : Odd 5) heq
    have hpow5 : (⟨a, b⟩ : Zsqrtd (-2)) ^ 5 =
        ⟨a * (a ^ 4 - 20 * a ^ 2 * b ^ 2 + 20 * b ^ 4),
         b * (5 * a ^ 4 - 20 * a ^ 2 * b ^ 2 + 4 * b ^ 4)⟩ := by
      rw [show (5 : ℕ) = 4 + 1 by rfl, pow_succ, show (4 : ℕ) = 3 + 1 by rfl, pow_succ,
          show (3 : ℕ) = 2 + 1 by rfl, pow_succ, pow_two]
      ext <;> simp <;> ring
    rw [hpow5] at hab
    have hre : a * (a ^ 4 - 20 * a ^ 2 * b ^ 2 + 20 * b ^ 4) = 1 :=
      (congr_arg Zsqrtd.re hab).symm
    have him : b * (5 * a ^ 4 - 20 * a ^ 2 * b ^ 2 + 4 * b ^ 4) = (m : ℤ) :=
      (congr_arg Zsqrtd.im hab).symm
    have ha_cases : a = 1 ∨ a = -1 := by
      have hdvd : a ∣ 1 := ⟨a ^ 4 - 20 * a ^ 2 * b ^ 2 + 20 * b ^ 4, hre.symm⟩
      exact Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdvd)
    rcases ha_cases with rfl | rfl
    · have hbfact : 20 * b ^ 2 * (b ^ 2 - 1) = 0 := by linarith
      have hb_cases : b = 0 ∨ b = 1 ∨ b = -1 := by
        rcases mul_eq_zero.mp hbfact with h20b | hb1
        · left
          have : b ^ 2 = 0 := by omega
          exact sq_eq_zero_iff.mp this
        · right
          have : (b - 1) * (b + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h1 | hneg1
          · left; omega
          · right; omega
      rcases hb_cases with rfl | rfl | rfl
      · left
        have hm0 : m = 0 := by omega
        rw [hm0] at heq
        have hy1 : y = 1 := by
          have hy_le : y ≤ 1 := by
            by_contra hgt
            have hy2 : 2 ≤ y := by omega
            have : 32 ≤ y ^ 5 := by
              calc 32 = 2 ^ 5 := by norm_num
                _ ≤ y ^ 5 := Nat.pow_le_pow_left hy2 5
            omega
          have hy_ge : 1 ≤ y := by
            by_contra hlt
            have hy0 : y = 0 := by omega
            rw [hy0] at heq
            norm_num at heq
          omega
        exact ⟨hm0, hy1⟩
      · exfalso
        norm_num at him
        omega
      · right
        have hm11 : m = 11 := by
          norm_num at him
          omega
        rw [hm11] at heq
        have hy3 : y = 3 := by
          have hy_le : y ≤ 3 := by
            by_contra hgt
            have hy4 : 4 ≤ y := by omega
            have : 1024 ≤ y ^ 5 := by
              calc 1024 = 4 ^ 5 := by norm_num
                _ ≤ y ^ 5 := Nat.pow_le_pow_left hy4 5
            omega
          have hy_ge : 3 ≤ y := by
            by_contra hlt
            have hy2 : y ≤ 2 := by omega
            have : y ^ 5 ≤ 32 := by
              calc y ^ 5 ≤ 2 ^ 5 := Nat.pow_le_pow_left hy2 5
                _ = 32 := by norm_num
            omega
          omega
        exact ⟨hm11, hy3⟩
    · exfalso
      have : 20 * (b ^ 4 - b ^ 2) = -2 := by linarith
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### Part 3: Local Prime-Power Non-Square Theorems -/

/-- For every prime `p`, `σ(p ^ 2) = p ^ 2 + p + 1` is never a perfect square. -/
@[ualbf_core_theorem]
theorem sigma_prime_sq_not_square {p : ℕ} (hp : p.Prime) :
    ¬ IsSquare (sigma (p ^ 2)) := by
  have hsigma : sigma (p ^ 2) = p ^ 2 + p + 1 := by
    unfold sigma
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
    ring
  rw [hsigma]
  rintro ⟨k, hk⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hlt1 : p < k := by nlinarith
  have hlt2 : k < p + 1 := by nlinarith
  omega

/-- For a prime `p`, `σ(p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1` is a perfect square
    if and only if `p = 3` (where `σ(3 ^ 4) = 121 = 11 ^ 2`). -/
@[ualbf_core_theorem]
theorem sigma_prime_pow_four_isSquare_iff {p : ℕ} (hp : p.Prime) :
    IsSquare (sigma (p ^ 4)) ↔ p = 3 := by
  have hsigma : sigma (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
    unfold sigma
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  rw [hsigma]
  constructor
  · rintro ⟨k, hk⟩
    have hp2 : 2 ≤ p := hp.two_le
    have hlo : 2 * p ^ 2 + p < 2 * k := by nlinarith
    have hhi : 2 * k < 2 * p ^ 2 + p + 2 := by nlinarith
    have h2k : 2 * k = 2 * p ^ 2 + p + 1 := by omega
    have hquad : p ^ 2 = 2 * p + 3 := by nlinarith
    have hp_le3 : p ≤ 3 := by nlinarith
    have hp_ge3 : 3 ≤ p := by nlinarith
    omega
  · rintro rfl
    exact ⟨11, by norm_num⟩

end UALBF.Pure.DiophantinePower
