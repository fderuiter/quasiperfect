import NumberTheory.DiophantinePower.ZsqrtdNeg2

/-!
# Coprime Factorization in `ℤ[√(-2)]`, Cubic/Quintic Equations & Local Non-Square Theorems
-/

namespace NumberTheory.DiophantinePower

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


end NumberTheory.DiophantinePower
