import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import NumberTheory.Basic
import NumberTheory.Ljunggren.OddExponent
import NumberTheory.Ljunggren.EvenExponent

/-!
# Proven Classical Higher-Power Subcases of the Nagell–Ljunggren Equation

Pure Layer 1 formalization of proven classical higher-power subcases of the
Nagell–Ljunggren equation `(x^n - 1) / (x - 1) = y^q` (`x > 1, n ≥ 3, q ≥ 2`),
mirroring the `Zsqrtd (-2)` UFD descent pattern in `NumberTheory/DiophantinePower.lean`:

1. Self-contained `EuclideanDomain` and `UniqueFactorizationMonoid` on `Zsqrtd (-1)` (`ℤ[i]`)
   with exact unit classification `{1, -1, i, -i}`.
2. `sq_add_one_eq_cube_iff`: `x ^ 2 + 1 = y ^ 3 ↔ x = 0 ∧ y = 1` over `ℕ`.
3. `nagell_ljunggren_even_base_exp_four_cube`: for every even `x > 1`, `(x^4 - 1)/(x - 1) ≠ y^3`.
4. `nagell_ljunggren_even_base_dvd_half_exp`: for every even `x > 1`, `q ≥ 2`, `q ∣ k`,
   `(x^(2k) - 1)/(x - 1) ≠ y^q`.
5. `geomSum_three_mod_three_obstruction`: for every `x` with `x % 3 = 1` and `q ≥ 2`,
   `x^2 + x + 1 ≠ y^q` (via `3`-adic valuation `v_3(x^2 + x + 1) = 1`).
6. `nagell_cube_solution_18_7`: verification of Nagell's solution `18^2 + 18 + 1 = 7^3`.

Note: The general Nagell–Ljunggren conjecture for arbitrary higher prime powers `y^q`
(`q ≥ 3`) remains an open problem in number theory and is NOT claimed or axiomatized here.
-/

namespace NumberTheory.Ljunggren

/-! ### Part 1: `EuclideanDomain` and `UniqueFactorizationMonoid` on `Zsqrtd (-1)` -/

private lemma norm_zsqrtd_neg_one (z : Zsqrtd (-1)) :
    z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]; ring

private lemma norm_nonneg_z1 (z : Zsqrtd (-1)) : 0 ≤ z.norm :=
  Zsqrtd.norm_nonneg (by norm_num : (-1 : ℤ) ≤ 0) z

private lemma norm_eq_zero_iff_z1 (z : Zsqrtd (-1)) : z.norm = 0 ↔ z = 0 :=
  Zsqrtd.norm_eq_zero_iff (by norm_num : (-1 : ℤ) < 0) z

private lemma norm_pos_of_ne_zero_z1 {z : Zsqrtd (-1)} (hz : z ≠ 0) : 0 < z.norm := by
  have h0 : 0 ≤ z.norm := norm_nonneg_z1 z
  have hne : z.norm ≠ 0 := mt (norm_eq_zero_iff_z1 z).mp hz
  omega

private instance instNoZeroDivisorsZsqrtdNegOne : NoZeroDivisors (Zsqrtd (-1)) where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} h := by
    have hn : x.norm * y.norm = 0 := by rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
    rcases mul_eq_zero.mp hn with hx | hy
    · exact Or.inl ((norm_eq_zero_iff_z1 x).mp hx)
    · exact Or.inr ((norm_eq_zero_iff_z1 y).mp hy)

private instance instIsDomainZsqrtdNegOne : IsDomain (Zsqrtd (-1)) :=
  NoZeroDivisors.to_isDomain _

private def roundDiv1 (a b : ℤ) : ℤ := (2 * a + b) / (2 * b)

private lemma four_mul_roundDiv1_rem_sq_le (a b : ℤ) (hb : 0 < b) :
    4 * (a - roundDiv1 a b * b) ^ 2 ≤ b ^ 2 := by
  unfold roundDiv1
  have h2b : 0 < 2 * b := by omega
  have hmod_nonneg : 0 ≤ (2 * a + b) % (2 * b) := Int.emod_nonneg _ h2b.ne'
  have hmod_lt : (2 * a + b) % (2 * b) < 2 * b := Int.emod_lt_of_pos _ h2b
  have hdiv : 2 * b * ((2 * a + b) / (2 * b)) + (2 * a + b) % (2 * b) = 2 * a + b :=
    Int.mul_ediv_add_emod (2 * a + b) (2 * b)
  set r := (2 * a + b) % (2 * b)
  have h2diff : 2 * (a - ((2 * a + b) / (2 * b)) * b) = r - b := by linarith
  have hsq : (r - b) ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith

private def divZ1 (x y : Zsqrtd (-1)) : Zsqrtd (-1) :=
  if y = 0 then 0
  else
    let p := x * star y
    ⟨roundDiv1 p.re y.norm, roundDiv1 p.im y.norm⟩

private def modZ1 (x y : Zsqrtd (-1)) : Zsqrtd (-1) :=
  x - divZ1 x y * y

private lemma norm_modZ1_lt (x y : Zsqrtd (-1)) (hy : y ≠ 0) :
    (modZ1 x y).norm < y.norm := by
  have hn_pos : 0 < y.norm := norm_pos_of_ne_zero_z1 hy
  set p := x * star y
  set q : Zsqrtd (-1) := ⟨roundDiv1 p.re y.norm, roundDiv1 p.im y.norm⟩
  have hdiv_eq : divZ1 x y = q := by unfold divZ1; simp only [if_neg hy, p, q]
  have hmul_star : modZ1 x y * star y = ⟨p.re - q.re * y.norm, p.im - q.im * y.norm⟩ := by
    have h1 : modZ1 x y * star y = x * star y - q * (y * star y) := by
      unfold modZ1; rw [hdiv_eq]; ring
    rw [h1, ← Zsqrtd.norm_eq_mul_conj]; ext <;> simp [p, q]
  have hnorm_prod : (modZ1 x y).norm * y.norm =
      (p.re - q.re * y.norm) ^ 2 + (p.im - q.im * y.norm) ^ 2 := by
    have h := congr_arg Zsqrtd.norm hmul_star
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj] at h
    conv_rhs at h => rw [norm_zsqrtd_neg_one]
    exact h
  have hre := four_mul_roundDiv1_rem_sq_le p.re y.norm hn_pos
  have him := four_mul_roundDiv1_rem_sq_le p.im y.norm hn_pos
  have h4prod : 4 * ((modZ1 x y).norm * y.norm) ≤ 2 * (y.norm * y.norm) := by nlinarith
  nlinarith

private noncomputable instance instEuclideanDomainZsqrtdNegOne : EuclideanDomain (Zsqrtd (-1)) where
  quotient := divZ1
  quotient_zero x := by unfold divZ1; simp
  remainder := modZ1
  quotient_mul_add_remainder_eq a b := by unfold modZ1; ring
  r x y := x.norm.natAbs < y.norm.natAbs
  r_wellFounded := InvImage.wf (fun z : Zsqrtd (-1) => z.norm.natAbs) wellFounded_lt
  remainder_lt a b hb := by
    have hlt := norm_modZ1_lt a b hb
    have h0 := norm_nonneg_z1 (modZ1 a b)
    have hb0 := norm_nonneg_z1 b
    omega
  mul_left_not_lt a b hb := by
    have hb_pos := norm_pos_of_ne_zero_z1 hb
    have ha0 := norm_nonneg_z1 a
    have hmul : (a * b).norm = a.norm * b.norm := Zsqrtd.norm_mul a b
    have hle : a.norm ≤ a.norm * b.norm := by nlinarith
    have hab0 := norm_nonneg_z1 (a * b)
    intro hlt; omega

private instance instUFMZsqrtdNegOne : UniqueFactorizationMonoid (Zsqrtd (-1)) := inferInstance

/-- Every unit in `Zsqrtd (-1)` is a cube (since `{1, -1, i, -i}` satisfies `u^3 ∈ {1, -1, -i, i}`). -/
private lemma isUnit_exists_cube_z1 (u : (Zsqrtd (-1))ˣ) :
    ∃ v : Zsqrtd (-1), v ^ 3 = (u : Zsqrtd (-1)) := by
  have hnorm : (u : Zsqrtd (-1)).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) (u : Zsqrtd (-1))).mpr u.isUnit
  rw [norm_zsqrtd_neg_one] at hnorm
  set a := (u : Zsqrtd (-1)).re
  set b := (u : Zsqrtd (-1)).im
  have ha_le : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
  have hb_le : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
  have ha_cases : a = 0 ∨ a = 1 ∨ a = -1 := by
    rcases le_or_gt a (-2) with h | h
    · exfalso; nlinarith
    · rcases le_or_gt 2 a with h2 | h2
      · exfalso; nlinarith
      · omega
  rcases ha_cases with ha0 | ha1 | ha_neg1
  · have hb_sq : b ^ 2 = 1 := by rw [ha0] at hnorm; linarith
    have hb_cases : b = 1 ∨ b = -1 := by
      have : (b - 1) * (b + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2 <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    rcases hb_cases with hb1 | hb_neg1
    · refine ⟨⟨0, -1⟩, ?_⟩; rw [pow_succ, pow_succ, pow_one]; ext <;> simp [a, b, ha0, hb1]
    · refine ⟨⟨0, 1⟩, ?_⟩; rw [pow_succ, pow_succ, pow_one]; ext <;> simp [a, b, ha0, hb_neg1]
  · have hb0 : b = 0 := by rw [ha1] at hnorm; nlinarith
    refine ⟨1, ?_⟩; ext <;> simp [a, b, ha1, hb0]
  · have hb0 : b = 0 := by rw [ha_neg1] at hnorm; nlinarith
    refine ⟨-1, ?_⟩; rw [show (-1 : Zsqrtd (-1)) ^ 3 = -1 by ring]; ext <;> simp [a, b, ha_neg1, hb0]

/-! ### Part 2: `x^2 + 1 = y^3` via `Zsqrtd (-1)` Descent -/

/-- Exact integer solutions to `x^2 + 1 = y^3` over `ℕ`: only `(x, y) = (0, 1)`. -/
@[ualbf_core_theorem]
theorem sq_add_one_eq_cube_iff {x y : ℕ} :
    x ^ 2 + 1 = y ^ 3 ↔ x = 0 ∧ y = 1 := by
  constructor
  · intro heq
    have hx_even : Even x := by
      rcases Nat.even_or_odd x with he | ⟨k, hk⟩
      · exact he
      · exfalso
        have hmod4 : y ^ 3 % 4 = 2 := by
          rw [← heq, hk]; have : (2 * k + 1) ^ 2 + 1 = 4 * (k ^ 2 + k) + 2 := by ring
          rw [this]; omega
        have hy_cases : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
        rcases hy_cases with h | h | h | h <;>
          (rw [pow_succ, pow_succ, pow_one, Nat.mul_mod, Nat.mul_mod y y, h] at hmod4; norm_num at hmod4)
    have hcop : IsRelPrime (⟨(x : ℤ), 1⟩ : Zsqrtd (-1)) (⟨(x : ℤ), -1⟩ : Zsqrtd (-1)) := by
      intro d hd1 hd2
      have hdiff : d ∣ (⟨(x : ℤ), 1⟩ : Zsqrtd (-1)) - ⟨(x : ℤ), -1⟩ := dvd_sub hd1 hd2
      have h2i : (⟨(x : ℤ), 1⟩ : Zsqrtd (-1)) - ⟨(x : ℤ), -1⟩ = ⟨0, 2⟩ := by ext <;> simp
      rw [h2i] at hdiff
      obtain ⟨u, hu⟩ := hdiff
      obtain ⟨v, hv⟩ := hd1
      have hn4 : d.norm ∣ 4 := by
        refine ⟨u.norm, ?_⟩
        have h := congr_arg Zsqrtd.norm hu
        rw [Zsqrtd.norm_mul, norm_zsqrtd_neg_one] at h; simpa using h
      have hn_odd : d.norm ∣ (x : ℤ) ^ 2 + 1 := by
        refine ⟨v.norm, ?_⟩
        have h := congr_arg Zsqrtd.norm hv
        rw [Zsqrtd.norm_mul, norm_zsqrtd_neg_one] at h; simpa [norm_zsqrtd_neg_one] using h
      have hd_nonneg := norm_nonneg_z1 d
      have hd_le4 : d.norm ≤ 4 := Int.le_of_dvd (by norm_num) hn4
      obtain ⟨t, ht⟩ := hx_even
      have hx2_odd : ((x : ℤ) ^ 2 + 1) % 2 = 1 := by rw [ht]; push_cast; ring_nf; omega
      have hd_eq1 : d.norm = 1 := by
        obtain ⟨k1, hk1⟩ := hn4; obtain ⟨k2, hk2⟩ := hn_odd
        have hne0 : d.norm ≠ 0 := by intro h0; rw [h0] at hk1; omega
        have hne2 : d.norm ≠ 2 := by intro h2; rw [h2] at hk2; omega
        have hne3 : d.norm ≠ 3 := by intro h3; rw [h3] at hk1; omega
        have hne4 : d.norm ≠ 4 := by intro h4; rw [h4] at hk2; omega
        omega
      exact (Zsqrtd.norm_eq_one_iff' (by norm_num : (-1 : ℤ) ≤ 0) d).mp hd_eq1
    have hmul : (⟨(x : ℤ), 1⟩ : Zsqrtd (-1)) * ⟨(x : ℤ), -1⟩ = ((y : ℤ) : Zsqrtd (-1)) ^ 3 := by
      have hcast : ((x ^ 2 + 1 : ℕ) : ℤ) = ((y ^ 3 : ℕ) : ℤ) := by exact_mod_cast heq
      have hpow : ((y : ℤ) : Zsqrtd (-1)) ^ 3 = (((y : ℤ) ^ 3 : ℤ) : Zsqrtd (-1)) := by rw [Int.cast_pow]
      rw [hpow]; push_cast at hcast; rw [← hcast]
      ext
      · simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast]; ring
      · simp only [Zsqrtd.im_mul, Zsqrtd.im_intCast]; ring
    letI : GCDMonoid (Zsqrtd (-1)) := EuclideanDomain.gcdMonoid (Zsqrtd (-1))
    have hgcd : IsUnit (gcd (⟨(x : ℤ), 1⟩ : Zsqrtd (-1)) (⟨(x : ℤ), -1⟩ : Zsqrtd (-1))) :=
      hcop (gcd_dvd_left _ _) (gcd_dvd_right _ _)
    obtain ⟨w, u, hu⟩ := exists_associated_pow_of_mul_eq_pow hgcd hmul
    obtain ⟨v, hv⟩ := isUnit_exists_cube_z1 u
    set z : Zsqrtd (-1) := w * v
    have hz3 : z ^ 3 = ⟨(x : ℤ), 1⟩ := by
      calc z ^ 3 = w ^ 3 * v ^ 3 := mul_pow w v 3
        _ = w ^ 3 * (u : Zsqrtd (-1)) := by rw [hv]
        _ = ⟨(x : ℤ), 1⟩ := hu
    have hpow3 : z ^ 3 = ⟨z.re * (z.re ^ 2 - 3 * z.im ^ 2), z.im * (3 * z.re ^ 2 - z.im ^ 2)⟩ := by
      rw [pow_succ, pow_succ, pow_one]; ext <;> simp <;> ring
    rw [hpow3] at hz3
    have hre : z.re * (z.re ^ 2 - 3 * z.im ^ 2) = (x : ℤ) := congr_arg Zsqrtd.re hz3
    have him : z.im * (3 * z.re ^ 2 - z.im ^ 2) = 1 := congr_arg Zsqrtd.im hz3
    have hb_cases : z.im = 1 ∨ z.im = -1 :=
      Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr ⟨3 * z.re ^ 2 - z.im ^ 2, him.symm⟩)
    have ha0 : z.re = 0 := by
      rcases hb_cases with hb1 | hb_neg1
      · rw [hb1] at him; have : 3 * z.re ^ 2 = 2 := by linarith
        omega
      · rw [hb_neg1] at him; have : 3 * z.re ^ 2 = 0 := by linarith
        nlinarith
    rw [ha0, zero_mul] at hre
    have hx0 : x = 0 := by omega
    rw [hx0] at heq
    have hy1 : y = 1 := by
      have hy_ge : 1 ≤ y := by
        by_contra h; have hy0 : y = 0 := by omega
        rw [hy0] at heq; norm_num at heq
      have hy_le : y ≤ 1 := by
        by_contra h
        have : 8 ≤ y ^ 3 := le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
        omega
      omega
    exact ⟨hx0, hy1⟩
  · rintro ⟨rfl, rfl⟩; norm_num

/-! ### Part 3: Classical Higher-Power Nagell–Ljunggren Subcases -/

/-- For any coprime `A, B`, if `A * B = y ^ q` then `B` is a `q`-th power. -/
private lemma exists_pow_right_of_mul_coprime {A B y q : ℕ} (hq : 1 ≤ q)
    (hcop : Nat.Coprime A B) (heq : A * B = y ^ q) :
    ∃ z : ℕ, B = z ^ q := by
  by_cases hB0 : B = 0
  · subst hB0; exact ⟨0, by rw [zero_pow (by omega)]⟩
  by_cases hA0 : A = 0
  · subst hA0; simp only [Nat.coprime_zero_left] at hcop; exact ⟨1, by simp [hcop]⟩
  have hy_ne0 : y ≠ 0 := by intro hy0; rw [hy0, zero_pow (by omega)] at heq; exact mul_ne_zero hA0 hB0 heq
  refine ⟨∏ p ∈ B.primeFactors, p ^ (B.factorization p / q), ?_⟩
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hB0, Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [← pow_mul]
  congr 1
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpb : p ∣ B := Nat.dvd_of_mem_primeFactors hp
  have hpa : ¬ (p ∣ A) := fun hpa =>
    hp_prime.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb)
  have hfac : (A * B).factorization p = (y ^ q).factorization p := congr_arg (fun k => k.factorization p) heq
  rw [Nat.factorization_mul hA0 hB0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpa,
      zero_add, Nat.factorization_pow y q, Finsupp.smul_apply, smul_eq_mul] at hfac
  rw [hfac, Nat.mul_div_cancel_left _ (by omega : 0 < q), mul_comm]

/-- Proven higher-power subcase: for every even integer `x > 1`, `(x^4 - 1) / (x - 1)` is never a cube. -/
@[ualbf_core_theorem]
theorem nagell_ljunggren_even_base_exp_four_cube {x y : ℕ} (hx : 1 < x) (hx_even : Even x) :
    (x ^ 4 - 1) / (x - 1) ≠ y ^ 3 := by
  rw [← geomSum_eq_div (by omega : 2 ≤ x) 4]
  intro heq
  have hfactor : geomSum x 4 = (x + 1) * (x ^ 2 + 1) := by
    unfold geomSum; simp [Finset.sum_range_succ]; ring
  rw [hfactor] at heq
  have hcop : Nat.Coprime (x + 1) (x ^ 2 + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hq1 : q ∣ x + 1 := dvd_trans hqd (Nat.gcd_dvd_left _ _)
    have hq2 : q ∣ x ^ 2 + 1 := dvd_trans hqd (Nat.gcd_dvd_right _ _)
    have hq_two : q ∣ 2 := by
      have hZ : (q : ℤ) ∣ 2 := by
        have h1Z : (q : ℤ) ∣ (x : ℤ) + 1 := by exact_mod_cast hq1
        have h2Z : (q : ℤ) ∣ (x : ℤ) ^ 2 + 1 := by exact_mod_cast hq2
        have : (2 : ℤ) = ((x : ℤ) ^ 2 + 1) - ((x : ℤ) - 1) * ((x : ℤ) + 1) := by ring
        rw [this]; exact dvd_sub h2Z (dvd_mul_of_dvd_right h1Z _)
      exact_mod_cast hZ
    have hq2_eq : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two
    subst hq2_eq; obtain ⟨k, hk⟩ := hx_even; omega
  obtain ⟨z, hz⟩ := exists_pow_right_of_mul_coprime (by decide : 1 ≤ 3) hcop heq
  have ⟨hx0, _⟩ := sq_add_one_eq_cube_iff.mp hz
  omega

/-- Proven higher-power subcase: for every even `x > 1`, `q ≥ 2`, and `k ≥ 1` with `q ∣ k`,
    `(x^(2k) - 1) / (x - 1)` is never a `q`-th power. -/
@[ualbf_core_theorem]
theorem nagell_ljunggren_even_base_dvd_half_exp {x k q y : ℕ}
    (hx : 1 < x) (hx_even : Even x) (hk : 1 ≤ k) (hq : 2 ≤ q) (hqk : q ∣ k) :
    (x ^ (2 * k) - 1) / (x - 1) ≠ y ^ q := by
  rw [← geomSum_eq_div (by omega : 2 ≤ x) (2 * k)]
  intro heq
  have hprod : geomSum x (2 * k) = geomSum x k * (x ^ k + 1) := by
    have hpos : 0 < x - 1 := by omega
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc (x - 1) * geomSum x (2 * k) = x ^ (2 * k) - 1 := geomSum_mul_sub_one (by omega) (2 * k)
      _ = (x ^ k - 1) * (x ^ k + 1) := by
          have h1 : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
          have h2 : (x ^ k - 1) * (x ^ k + 1) + 1 = x ^ (2 * k) := by
            zify [h1]; rw [show 2 * k = k + k by omega, pow_add]; ring
          omega
      _ = ((x - 1) * geomSum x k) * (x ^ k + 1) := by rw [geomSum_mul_sub_one (by omega) k]
      _ = (x - 1) * (geomSum x k * (x ^ k + 1)) := by ring
  have hcop : Nat.Coprime (geomSum x k) (x ^ k + 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ x ^ k - 1 := by
      rw [← geomSum_mul_sub_one (by omega) k]
      exact dvd_mul_of_dvd_right (dvd_trans hpd (Nat.gcd_dvd_left _ _)) _
    have hp2 : p ∣ x ^ k + 1 := dvd_trans hpd (Nat.gcd_dvd_right _ _)
    have hp_two : p ∣ 2 := by
      have h1 : 1 ≤ x ^ k := Nat.one_le_pow k x (by omega)
      have : (x ^ k + 1) - (x ^ k - 1) = 2 := by omega
      rw [← this]; exact Nat.dvd_sub hp2 hp1
    have hp2_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_two
    subst hp2_eq
    have hxk_even : Even (x ^ k) := Even.pow_of_ne_zero hx_even (by omega)
    obtain ⟨t, ht⟩ := hxk_even; obtain ⟨c, hc⟩ := hp2; omega
  rw [hprod] at heq
  obtain ⟨z, hz⟩ := exists_pow_right_of_mul_coprime (by omega : 1 ≤ q) hcop heq
  obtain ⟨m, hm⟩ := hqk
  have hm_pos : 1 ≤ m := by nlinarith
  have hxm_pos : 1 ≤ x ^ m := Nat.one_le_pow m x (by omega)
  have hpow_eq : x ^ k = (x ^ m) ^ q := by rw [hm, mul_comm, pow_mul]
  rw [hpow_eq] at hz
  have hlt : x ^ m < z := by
    by_contra hle
    have : z ^ q ≤ (x ^ m) ^ q := Nat.pow_le_pow_left (by omega) q
    omega
  have hgt : (x ^ m + 1) ^ q ≤ z ^ q := Nat.pow_le_pow_left hlt q
  have hexp : (x ^ m) ^ q + 1 < (x ^ m + 1) ^ q := by
    have hbin : ∀ (t n : ℕ), 1 ≤ t → 2 ≤ n → t ^ n + 1 < (t + 1) ^ n := by
      intro t n ht hn
      induction n with
      | zero => omega
      | succ n ih =>
        rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
        · change t ^ 2 + 1 < (t + 1) ^ 2
          have : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
          rw [this]; omega
        · have h_ind := ih hn2
          rw [pow_succ (t + 1) n, pow_succ t n]
          have h1 : (t ^ n + 1) * (t + 1) ≤ (t + 1) ^ n * (t + 1) := Nat.mul_le_mul_right _ (le_of_lt h_ind)
          have hpos_tn : 1 ≤ t ^ n := Nat.one_le_pow n t ht
          nlinarith
    exact hbin (x ^ m) q hxm_pos hq
  omega

/-- Classical `n = 3` obstruction: if `x ≡ 1 (mod 3)` and `q ≥ 2`, then `x^2 + x + 1 ≠ y^q`
    (since `v_3(x^2 + x + 1) = 1`). -/
@[ualbf_core_theorem]
theorem geomSum_three_mod_three_obstruction {x y q : ℕ} (hx : x % 3 = 1) (hq : 2 ≤ q) :
    x ^ 2 + x + 1 ≠ y ^ q := by
  intro heq
  set k := x / 3
  have hx_eq : x = 3 * k + 1 := by omega
  have hval : x ^ 2 + x + 1 = 3 * (3 * k ^ 2 + 3 * k + 1) := by rw [hx_eq]; ring
  have h3_dvd : 3 ∣ y ^ q := ⟨3 * k ^ 2 + 3 * k + 1, by linarith⟩
  have h3_y : 3 ∣ y := (by decide : Nat.Prime 3).dvd_of_dvd_pow h3_dvd
  have h9_yq : 9 ∣ y ^ q := dvd_trans (Nat.pow_dvd_pow 3 hq) (pow_dvd_pow_of_dvd h3_y q)
  obtain ⟨c, hc⟩ := h9_yq
  omega

/-- Verification of Nagell's nontrivial cube solution `(x, n, y, q) = (18, 3, 7, 3)`. -/
@[ualbf_core_theorem]
theorem nagell_cube_solution_18_7 : (18 ^ 3 - 1) / (18 - 1) = 7 ^ 3 := by decide

end NumberTheory.Ljunggren
