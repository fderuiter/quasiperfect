import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import NumberTheory.Basic
import NumberTheory.Arithmetic
import NumberTheory.Ljunggren.Pell

/-!
# Ljunggren's Theorem for Odd Exponents and Arbitrary Integer Bases

Pure, upstreamable formalization of Ljunggren's theorem (1943) for the odd-exponent
geometric-sum equation `(x^(2a+1) - 1) / (x - 1) = y^2` for ANY integer `x ≥ 2` and `a ≥ 1`
(lifting the primality hypothesis `hp : p.Prime`), with ZERO `IsQuasiperfect` hypotheses.

## Main Results
- `ljunggren_pellU_eq_pow`: for any integer `x ≥ 3` and `a ≥ 1`, `pellU x k = x ^ a → x = 3 ∧ a = 2 ∧ k = 1`.
- `ljunggren_odd_exp_isSquare_iff`: for any integer `x ≥ 2` and `a ≥ 1`,
  `IsSquare ((x ^ (2 * a + 1) - 1) / (x - 1)) ↔ x = 3 ∧ a = 2`.
- `ljunggren_sigma_prime_pow_isSquare_iff`, `ljunggren_odd_prime_pow_eq_sq`,
  `ljunggren_sigma_prime_pow_exists_odd_val_prime`: backward-compatible prime-power corollaries.
-/

namespace NumberTheory.Ljunggren

open NumberTheory.Arithmetic

/-- Geometric sum `1 + x + x^2 + ... + x^(n - 1) = (x^n - 1) / (x - 1)` for `x ≥ 2`. -/
def geomSum (x n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, x ^ i

lemma geomSum_mul_sub_one {x : ℕ} (hx : 1 ≤ x) (n : ℕ) :
    (x - 1) * geomSum x n = x ^ n - 1 := by
  unfold geomSum
  have h1 := nat_geom_sum x n hx
  have h2 : 1 ≤ x ^ n := Nat.one_le_pow n x hx
  omega

lemma geomSum_eq_div {x : ℕ} (hx : 2 ≤ x) (n : ℕ) :
    geomSum x n = (x ^ n - 1) / (x - 1) := by
  have h := geomSum_mul_sub_one (by omega : 1 ≤ x) n
  rw [← h, Nat.mul_div_cancel_left _ (by omega : 0 < x - 1)]

lemma sigma_prime_pow_eq_geomSum {p a : ℕ} (hp : p.Prime) :
    sigma (p ^ (2 * a)) = geomSum p (2 * a + 1) := by
  unfold sigma geomSum
  exact Nat.sum_divisors_prime_pow hp

/-! ### Part 1: Lifting Primality from `pellU x k = x ^ a` -/

/-- If every prime factor of `m > 0` equals `q` (prime), then `m` is a power of `q`. -/
private lemma exists_pow_of_prime_dvd_eq {m q : ℕ} (hm : 0 < m) (hq : q.Prime)
    (hall : ∀ s : ℕ, s.Prime → s ∣ m → s = q) :
    ∃ e : ℕ, m = q ^ e := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm1 : m = 1
    · exact ⟨0, by simp [hm1]⟩
    · obtain ⟨s, hs_prime, hs_dvd⟩ := Nat.exists_prime_and_dvd hm1
      have hsq : s = q := hall s hs_prime hs_dvd
      rw [hsq] at hs_dvd
      obtain ⟨m', hm'⟩ := hs_dvd
      have hm'_pos : 0 < m' := by nlinarith [hq.two_le]
      have hm'_lt : m' < m := by nlinarith [hq.two_le]
      obtain ⟨e, he⟩ := ih m' hm'_lt hm'_pos fun t ht htd => hall t ht (dvd_trans htd ⟨q, by rw [hm', mul_comm]⟩)
      exact ⟨e + 1, by rw [hm', he, pow_succ']⟩

/-- General integer-base Pell-U equation: for ANY integer `x ≥ 3` and `a ≥ 1`,
    `pellU x k = x ^ a` implies `x = 3`, `a = 2`, and `k = 1`. -/
@[ualbf_core_theorem]
theorem ljunggren_pellU_eq_pow {x a k : ℕ}
    (hx3 : 3 ≤ x) (ha : 1 ≤ a) (heq : pellU x k = (x : ℤ) ^ a) :
    x = 3 ∧ a = 2 ∧ k = 1 := by
  have hk_ge1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0; rw [pellU_zero] at heq
    have : (3 : ℤ) ≤ (x : ℤ) ^ a :=
      le_trans (show (3 : ℤ) ≤ (x : ℤ) by exact_mod_cast hx3)
        (by simpa using pow_le_pow_right₀ (a := (x : ℤ)) (by omega) ha)
    omega
  -- Step 1: Every prime q ∣ 2k + 1 satisfies q ∣ x and q = 3
  have hprime_dvd_x_and_eq_three : ∀ q : ℕ, q.Prime → q ∣ 2 * k + 1 → q = 3 ∧ q ∣ x := by
    intro q hq hqdvd
    have hq_odd : q % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exfalso; have := dvd_trans (Nat.dvd_of_mod_eq_zero h0) hqdvd; omega
      · exact h1
    set r := q / 2
    have hq_eq : q = 2 * r + 1 := by omega
    have hur_dvd : pellU x r ∣ (x : ℤ) ^ a := by
      rw [← heq]; exact pellU_dvd_of_odd_dvd (by rwa [← hq_eq])
    have hur_pos : 0 < pellU x r := (pellUV_pos hx3 r).1
    have hur_ge : 4 * (x : ℤ) - 3 ≤ pellU x r := pellU_ge_one_step hx3 (by have := hq.two_le; omega)
    have hur_nat_dvd : (pellU x r).natAbs ∣ x ^ a := by
      exact_mod_cast Int.natAbs_dvd_natAbs.mpr hur_dvd
    -- Every prime factor s of pellU x r divides x, hence divides q, so s = q
    have hprime_of_ur : ∀ s : ℕ, s.Prime → s ∣ (pellU x r).natAbs → s = q := by
      intro s hs hsdvd
      have hs_dvd_x : s ∣ x := hs.dvd_of_dvd_pow (dvd_trans hsdvd hur_nat_dvd)
      have hs_dvd_urZ : (s : ℤ) ∣ pellU x r := by
        have h1 : (s : ℤ) ∣ ((pellU x r).natAbs : ℤ) := Int.ofNat_dvd.mpr hsdvd
        rwa [Int.natAbs_of_nonneg (le_of_lt hur_pos)] at h1
      have hs_dvd_sign_q : (s : ℤ) ∣ (-1 : ℤ) ^ r * (2 * (r : ℤ) + 1) := by
        have hmod := dvd_trans (Int.ofNat_dvd.mpr hs_dvd_x) (pellU_mod_x x r)
        simpa using dvd_sub hs_dvd_urZ hmod
      have hs_dvd_q : s ∣ q := by
        have hnat := Int.natAbs_dvd_natAbs.mpr hs_dvd_sign_q
        have hqZ : ((-1 : ℤ) ^ r * (2 * (r : ℤ) + 1)).natAbs = q := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; norm_num; omega
        rwa [hqZ] at hnat
      exact (Nat.prime_dvd_prime_iff_eq hs hq).mp hs_dvd_q
    have hur_ne1 : (pellU x r).natAbs ≠ 1 := by
      have hxZ : (3 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx3
      omega
    obtain ⟨s0, hs0_prime, hs0_dvd⟩ := Nat.exists_prime_and_dvd hur_ne1
    have hq_dvd_x : q ∣ x := by
      rw [← hprime_of_ur s0 hs0_prime hs0_dvd]
      exact hs0_prime.dvd_of_dvd_pow (dvd_trans hs0_dvd hur_nat_dvd)
    by_cases hq3 : q = 3
    · exact ⟨hq3, hq_dvd_x⟩
    · exfalso
      -- For q ≥ 5, pellU x r = q^e, and q^2 ∤ pellU x r by pellU_mod_x_sq
      obtain ⟨e, he⟩ := exists_pow_of_prime_dvd_eq (by omega) hq hprime_of_ur
      have hnot_q2 : ¬ ((q : ℤ) ^ 2 ∣ pellU x r) := by
        intro hq2_dvd
        have hq2_x2 : (q : ℤ) ^ 2 ∣ (x : ℤ) ^ 2 := pow_dvd_pow_of_dvd (Int.ofNat_dvd.mpr hq_dvd_x) 2
        have hmod2 := dvd_trans hq2_x2 (pellU_mod_x_sq x r)
        have hdiff : (q : ℤ) ^ 2 ∣ (-1 : ℤ) ^ r * (3 * (2 * (r : ℤ) + 1) -
            2 * (r : ℤ) * ((r : ℤ) + 1) * (2 * (r : ℤ) + 1) * (x : ℤ)) := by
          simpa using dvd_sub (dvd_mul_of_dvd_right hq2_dvd 3) hmod2
        have hqZ : (2 * (r : ℤ) + 1) = (q : ℤ) := by exact_mod_cast hq_eq.symm
        rw [hqZ] at hdiff
        obtain ⟨c, hc⟩ := hq_dvd_x
        have h3q : (q : ℤ) ^ 2 ∣ (-1 : ℤ) ^ r * (3 * (q : ℤ)) := by
          have hterm : (q : ℤ) ^ 2 ∣ (-1 : ℤ) ^ r * (2 * (r : ℤ) * ((r : ℤ) + 1) * (q : ℤ) * (x : ℤ)) := by
            refine ⟨(-1 : ℤ) ^ r * (2 * (r : ℤ) * ((r : ℤ) + 1) * (c : ℤ)), ?_⟩
            have hcZ : (x : ℤ) = (q : ℤ) * (c : ℤ) := by exact_mod_cast hc
            rw [hcZ]; ring
          convert dvd_add hdiff hterm using 1; ring
        obtain ⟨t, ht⟩ := (by simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h3q : q ^ 2 ∣ 3 * q)
        have hle3 : q ≤ 3 := Nat.le_of_dvd (by decide) ⟨t, by nlinarith [hq.two_le]⟩
        have := hq.two_le
        omega
      have he_le1 : e ≤ 1 := by
        by_contra hgt
        have h1 : ((q ^ 2 : ℕ) : ℤ) ∣ ((pellU x r).natAbs : ℤ) :=
          Int.ofNat_dvd.mpr (by rw [he]; exact Nat.pow_dvd_pow q (by omega))
        rw [Int.natAbs_of_nonneg (le_of_lt hur_pos)] at h1
        exact hnot_q2 (by simpa using h1)
      have hur_le_q : (pellU x r).natAbs ≤ q := by
        rw [he]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he_le1 with rfl | rfl <;> simp [hq.one_lt.le]
      have hq_le_x : q ≤ x := Nat.le_of_dvd (by omega) hq_dvd_x
      have hur_le_x : (pellU x r).natAbs ≤ x := le_trans hur_le_q hq_le_x
      have hur_le_xZ : ((pellU x r).natAbs : ℤ) ≤ (x : ℤ) := by exact_mod_cast hur_le_x
      have hur_eq_nat : ((pellU x r).natAbs : ℤ) = pellU x r := Int.natAbs_of_nonneg (le_of_lt hur_pos)
      have hxZ : (3 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx3
      omega
  -- Step 2: 3 ∣ 2k + 1 and 3 ∣ x, and every prime factor of 2k + 1 is 3
  obtain ⟨q0, hq0_prime, hq0_dvd⟩ := Nat.exists_prime_and_dvd (by omega : 2 * k + 1 ≠ 1)
  have ⟨hq0_eq3, hq0_dvd_x⟩ := hprime_dvd_x_and_eq_three q0 hq0_prime hq0_dvd
  subst hq0_eq3
  -- Step 3: Rule out 9 ∣ 2k + 1 using pellU x 4 = (4x - 3)(64x^3 - 96x^2 + 36x - 3)
  have hnot9 : ¬ (9 ∣ 2 * k + 1) := by
    intro h9
    have hu4_dvd : pellU x 4 ∣ (x : ℤ) ^ a := by
      rw [← heq]; exact pellU_dvd_of_odd_dvd (r := 4) h9
    set M : ℤ := 64 * (x : ℤ) ^ 3 - 96 * (x : ℤ) ^ 2 + 36 * (x : ℤ) - 3
    have hM_dvd : M ∣ (x : ℤ) ^ a := dvd_trans ⟨4 * (x : ℤ) - 3, by rw [pellU_four]; ring⟩ hu4_dvd
    have hxZ : (3 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx3
    have hM_ge : (969 : ℤ) ≤ M := by
      have : M = 4 * (x : ℤ) * (4 * (x : ℤ) - 3) ^ 2 - 3 := by dsimp only [M]; ring
      nlinarith
    have hM_nat_dvd : M.natAbs ∣ x ^ a := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hM_dvd
    have hM_primes : ∀ s : ℕ, s.Prime → s ∣ M.natAbs → s = 3 := by
      intro s hs hsdvd
      have hs_dvd_x : s ∣ x := hs.dvd_of_dvd_pow (dvd_trans hsdvd hM_nat_dvd)
      have hs_dvd_M : (s : ℤ) ∣ M := by
        have h1 : (s : ℤ) ∣ (M.natAbs : ℤ) := Int.ofNat_dvd.mpr hsdvd
        rwa [Int.natAbs_of_nonneg (by omega)] at h1
      have hs_dvd_3 : (s : ℤ) ∣ 3 := by
        have hx_dvd : (s : ℤ) ∣ (x : ℤ) := Int.ofNat_dvd.mpr hs_dvd_x
        have hdiff : (s : ℤ) ∣ 64 * (x : ℤ) ^ 3 - 96 * (x : ℤ) ^ 2 + 36 * (x : ℤ) :=
          dvd_add (dvd_sub (dvd_mul_of_dvd_right (dvd_pow hx_dvd (by decide)) 64)
            (dvd_mul_of_dvd_right (dvd_pow hx_dvd (by decide)) 96))
            (dvd_mul_of_dvd_right hx_dvd 36)
        have : (3 : ℤ) = (64 * (x : ℤ) ^ 3 - 96 * (x : ℤ) ^ 2 + 36 * (x : ℤ)) - M := by dsimp only [M]; ring
        rw [this]; exact dvd_sub hdiff hs_dvd_M
      exact (Nat.prime_dvd_prime_iff_eq hs (by decide : Nat.Prime 3)).mp
        (by exact_mod_cast Int.natAbs_dvd_natAbs.mpr hs_dvd_3)
    obtain ⟨e, he⟩ := exists_pow_of_prime_dvd_eq (by omega) (by decide : Nat.Prime 3) hM_primes
    have hnot9_M : ¬ ((9 : ℤ) ∣ M) := by
      intro h9M
      obtain ⟨c, hc⟩ := hq0_dvd_x
      have hcZ : (x : ℤ) = 3 * (c : ℤ) := by exact_mod_cast hc
      have hM_mod : M = 9 * (192 * (c : ℤ) ^ 3 - 96 * (c : ℤ) ^ 2 + 12 * (c : ℤ)) - 3 := by
        dsimp only [M]; rw [hcZ]; ring
      obtain ⟨t, ht⟩ := h9M
      omega
    have he_le1 : e ≤ 1 := by
      by_contra hgt
      have h1 : ((3 ^ 2 : ℕ) : ℤ) ∣ (M.natAbs : ℤ) :=
        Int.ofNat_dvd.mpr (by rw [he]; exact Nat.pow_dvd_pow 3 (by omega))
      rw [Int.natAbs_of_nonneg (by omega)] at h1
      exact hnot9_M (by simpa using h1)
    have hM_le3 : M.natAbs ≤ 3 := by
      rw [he]; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he_le1 with rfl | rfl <;> norm_num
    omega
  -- Step 4: Therefore 2k + 1 = 3, k = 1, and 4x - 3 = x^a forces x = 3, a = 2
  obtain ⟨m, hm⟩ := hq0_dvd
  have hm1 : m = 1 := by
    by_contra hne
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hq_eq3 : q = 3 := (hprime_dvd_x_and_eq_three q hq_prime (dvd_trans hq_dvd ⟨3, by omega⟩)).1
    subst hq_eq3; obtain ⟨c, hc⟩ := hq_dvd; exact hnot9 ⟨c, by omega⟩
  have hk1 : k = 1 := by omega
  subst hk1; rw [pellU_one] at heq
  have hxZ : (3 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx3
  rcases eq_or_lt_of_le ha with rfl | ha2
  · simp at heq; omega
  · rcases eq_or_lt_of_le (show 2 ≤ a by omega) with rfl | ha3
    · have : ((x : ℤ) - 1) * ((x : ℤ) - 3) = 0 := by linear_combination -heq
      rcases mul_eq_zero.mp this with h1 | h3
      · omega
      · exact ⟨by omega, rfl, rfl⟩
    · exfalso
      have hxa : (x : ℤ) ^ 3 ≤ (x : ℤ) ^ a := pow_le_pow_right₀ (by omega) (by omega)
      have hx2 : (9 : ℤ) ≤ (x : ℤ) ^ 2 := by nlinarith
      have hx3_gt : 4 * (x : ℤ) - 3 < (x : ℤ) ^ 3 := by nlinarith
      linarith

/-! ### Part 2: General Integer-Base Odd-Exponent Ljunggren Theorem -/

private lemma geomSum_odd_two_not_sq {a : ℕ} (ha : 1 ≤ a) :
    ¬ IsSquare (geomSum 2 (2 * a + 1)) := by
  rintro ⟨y, hy⟩
  have hy_sq : geomSum 2 (2 * a + 1) = y ^ 2 := by rw [hy, sq]
  have hgeom := geomSum_mul_sub_one (by decide : 1 ≤ 2) (2 * a + 1)
  have hsig : geomSum 2 (2 * a + 1) = 2 ^ (2 * a + 1) - 1 := by omega
  rw [hsig] at hy_sq
  have h4dvd : 4 ∣ 2 ^ (2 * a + 1) :=
    ⟨2 ^ (2 * a - 1), by rw [show 2 * a + 1 = 2 + (2 * a - 1) by omega, pow_add]; norm_num⟩
  have hpow_ge8 : 8 ≤ 2 ^ (2 * a + 1) :=
    le_trans (by norm_num : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  have hmod4 : y ^ 2 % 4 = 3 := by rw [← hy_sq]; obtain ⟨c, hc⟩ := h4dvd; omega
  have hy_cases : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  rcases hy_cases with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hmod4; norm_num at hmod4)

/-- If `A * B` is a square and `Nat.Coprime A B`, then `A` is a square. -/
lemma isSquare_left_of_mul_coprime {A B : ℕ} (hcop : Nat.Coprime A B) (hsq : IsSquare (A * B)) :
    IsSquare A := by
  by_cases hA0 : A = 0
  · subst hA0; exact ⟨0, by simp⟩
  by_cases hB0 : B = 0
  · subst hB0; simp only [Nat.coprime_zero_right] at hcop; exact ⟨1, by simp [hcop]⟩
  obtain ⟨y, hy⟩ := hsq
  have hy_sq : A * B = y ^ 2 := by rw [hy, sq]
  have hy_ne0 : y ≠ 0 := by intro hy0; rw [hy0] at hy_sq; exact mul_ne_zero hA0 hB0 (by simpa using hy_sq)
  refine ⟨Nat.gcd A y, ?_⟩
  have hpos_g : 0 < Nat.gcd A y := Nat.gcd_pos_of_pos_left y (Nat.pos_of_ne_zero hA0)
  have h1 : A ∣ Nat.gcd A y * Nat.gcd A y := by
    rw [← Nat.factorization_le_iff_dvd hA0 (Nat.mul_pos hpos_g hpos_g).ne']
    intro p
    rw [Nat.factorization_mul hpos_g.ne' hpos_g.ne',
        Finsupp.add_apply, Nat.factorization_gcd hA0 hy_ne0, Finsupp.inf_apply]
    have hfac : (A * B).factorization p = (y ^ 2).factorization p :=
      congr_arg (fun k => k.factorization p) hy_sq
    rw [Nat.factorization_mul hA0 hB0, Finsupp.add_apply,
        Nat.factorization_pow y 2, Finsupp.smul_apply, smul_eq_mul] at hfac
    by_cases hp : p.Prime
    · by_cases hpa : p ∣ A
      · have hpb : ¬ (p ∣ B) := fun hpb =>
          hp.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb)
        have hBfac : B.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpa]; omega
    · rw [Nat.factorization_eq_zero_of_not_prime A hp]; omega
  have h2 : Nat.gcd A y * Nat.gcd A y ∣ A := by
    have hg_dvd_A : Nat.gcd A y ∣ A := Nat.gcd_dvd_left A y
    have hg_dvd_y : Nat.gcd A y ∣ y := Nat.gcd_dvd_right A y
    have hsq_dvd_AB : Nat.gcd A y * Nat.gcd A y ∣ A * B := by
      rw [hy_sq, sq]; exact mul_dvd_mul hg_dvd_y hg_dvd_y
    have hcop_gB : Nat.Coprime (Nat.gcd A y * Nat.gcd A y) B :=
      (hcop.coprime_dvd_left hg_dvd_A).mul_left (hcop.coprime_dvd_left hg_dvd_A)
    exact hcop_gB.dvd_of_dvd_mul_right hsq_dvd_AB
  exact (Nat.dvd_antisymm h2 h1).symm

/-- For a square base `x = t^2`, `geomSum (t^2) (2a+1) = geomSum t (2a+1) * Q` where the two
    factors are coprime, so `IsSquare (geomSum (t^2) (2a+1))` implies `IsSquare (geomSum t (2a+1))`. -/
private lemma isSquare_geomSum_of_sq_base {t a : ℕ} (ht : 2 ≤ t)
    (hsq : IsSquare (geomSum (t ^ 2) (2 * a + 1))) :
    IsSquare (geomSum t (2 * a + 1)) := by
  set n := 2 * a + 1
  set A := geomSum t n
  have hA_mul : (t - 1) * A = t ^ n - 1 := geomSum_mul_sub_one (by omega) n
  have hsq_mul : (t ^ 2 - 1) * geomSum (t ^ 2) n = (t ^ 2) ^ n - 1 :=
    geomSum_mul_sub_one (by nlinarith) n
  have hB_dvd : t + 1 ∣ t ^ n + 1 := by
    have hZ : ((t : ℤ) + 1) ∣ (t : ℤ) ^ n + 1 := by
      have h1 : ((t : ℤ) - (-1 : ℤ)) ∣ (t : ℤ) ^ n - (-1 : ℤ) ^ n := sub_dvd_pow_sub_pow (t : ℤ) (-1) n
      have hneg : (-1 : ℤ) ^ n = -1 := by
        rw [show n = 2 * a + 1 by rfl, pow_succ, pow_mul]; norm_num
      rw [hneg] at h1; simpa [sub_neg_eq_add] using h1
    exact_mod_cast hZ
  obtain ⟨B, hB⟩ := hB_dvd
  have hprod : geomSum (t ^ 2) n = A * B := by
    have ht2_sub : t ^ 2 - 1 = (t - 1) * (t + 1) := by
      have : (t - 1) * (t + 1) + 1 = t ^ 2 := by zify [show 1 ≤ t by omega]; ring
      omega
    have ht2n_sub : (t ^ 2) ^ n - 1 = (t ^ n - 1) * (t ^ n + 1) := by
      have h1 : 1 ≤ t ^ n := Nat.one_le_pow n t (by omega)
      have h2 : (t ^ n - 1) * (t ^ n + 1) + 1 = (t ^ 2) ^ n := by
        zify [h1]; rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
      omega
    have hpos : 0 < t ^ 2 - 1 := by
      have : 4 ≤ t ^ 2 := by nlinarith
      omega
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc (t ^ 2 - 1) * geomSum (t ^ 2) n = (t ^ 2) ^ n - 1 := hsq_mul
      _ = (t ^ n - 1) * (t ^ n + 1) := ht2n_sub
      _ = ((t - 1) * A) * ((t + 1) * B) := by rw [← hA_mul, hB]
      _ = ((t - 1) * (t + 1)) * (A * B) := by ring
      _ = (t ^ 2 - 1) * (A * B) := by rw [← ht2_sub]
  have hA_odd : Odd A := by
    rcases Nat.even_or_odd t with ht_even | ht_odd
    · exact even_sum_pow_of_even ht_even
    · exact (odd_sum_pow_of_odd ht_odd).mpr ⟨a, by omega⟩
  have hcop : Nat.Coprime A B := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hqA : q ∣ A := dvd_trans hq_dvd (Nat.gcd_dvd_left A B)
    have hqB : q ∣ B := dvd_trans hq_dvd (Nat.gcd_dvd_right A B)
    have hq_sub : q ∣ t ^ n - 1 := by rw [← hA_mul]; exact dvd_mul_of_dvd_right hqA _
    have hq_add : q ∣ t ^ n + 1 := by rw [hB]; exact dvd_mul_of_dvd_right hqB _
    have hq_two : q ∣ 2 := by
      have h1 : 1 ≤ t ^ n := Nat.one_le_pow n t (by omega)
      have hdiff : (t ^ n + 1) - (t ^ n - 1) = 2 := by omega
      rw [← hdiff]; exact Nat.dvd_sub hq_add hq_sub
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_two
    subst hq2
    obtain ⟨m, hm⟩ := hA_odd; obtain ⟨c, hc⟩ := hqA; omega
  rw [hprod] at hsq
  exact isSquare_left_of_mul_coprime hcop hsq

/-- **General Odd-Exponent Ljunggren Theorem**:
    For every integer `x ≥ 2` and `a ≥ 1`, `(x^(2a+1) - 1) / (x - 1)` is a perfect square
    if and only if `x = 3` and `a = 2`. -/
@[ualbf_core_theorem]
theorem ljunggren_odd_exp_isSquare_iff {x a : ℕ} (hx : 2 ≤ x) (ha : 1 ≤ a) :
    IsSquare (geomSum x (2 * a + 1)) ↔ x = 3 ∧ a = 2 := by
  constructor
  · intro hsq
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hx2 : x = 2
      · subst hx2; exact False.elim (geomSum_odd_two_not_sq ha hsq)
      · have hx3 : 3 ≤ x := by omega
        by_cases hx_sq : IsSquare x
        · obtain ⟨t, ht⟩ := hx_sq
          have ht_eq : x = t ^ 2 := by rw [ht, sq]
          have ht2 : 2 ≤ t := by nlinarith
          have ht_lt : t < x := by nlinarith
          rw [ht_eq] at hsq
          have ⟨ht3, ha2⟩ := ih t ht_lt ht2 (isSquare_geomSum_of_sq_base ht2 hsq)
          subst ht3; subst ha2
          exfalso
          have h7381 : geomSum (3 ^ 2) (2 * 2 + 1) = 7381 := by decide
          rw [h7381] at hsq
          obtain ⟨y, hy⟩ := hsq
          have hlo : y ≤ 85 := by nlinarith
          have hhi : 86 ≤ y := by nlinarith
          omega
        · obtain ⟨y, hy⟩ := hsq
          have hy_sq : geomSum x (2 * a + 1) = y ^ 2 := by rw [hy, sq]
          have hgeom := geomSum_mul_sub_one (by omega : 1 ≤ x) (2 * a + 1)
          rw [hy_sq] at hgeom
          have h1le : 1 ≤ x ^ (2 * a + 1) := Nat.one_le_pow _ x (by omega)
          have hpell_uv : (x : ℤ) * ((x ^ a : ℕ) : ℤ) ^ 2 - ((x : ℤ) - 1) * (y : ℤ) ^ 2 = 1 := by
            have hZ : ((x - 1 : ℕ) : ℤ) * ((y ^ 2 : ℕ) : ℤ) = ((x ^ (2 * a + 1) - 1 : ℕ) : ℤ) := by
              exact_mod_cast hgeom
            rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_sub h1le] at hZ; push_cast at hZ
            have hpow : (x : ℤ) ^ (2 * a + 1) = (x : ℤ) * ((x : ℤ) ^ a) ^ 2 := by
              rw [pow_succ, pow_mul]; ring
            push_cast; linarith
          set u : ℕ := x ^ a
          set X : ℤ := 2 * (x : ℤ) * (u : ℤ) ^ 2 - 1
          set Y : ℕ := 2 * u * y
          have hX_pos : 0 < X := by
            have hxZ : (3 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx3
            have huZ : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast Nat.one_le_pow a x (by omega)
            dsimp only [X]; nlinarith
          have hPell : X ^ 2 - (x : ℤ) * ((x : ℤ) - 1) * (Y : ℤ) ^ 2 = 1 := by
            have hY : (Y : ℤ) = 2 * (u : ℤ) * (y : ℤ) := by push_cast [Y]; ring
            rw [hY]; dsimp only [X]; linear_combination 4 * (x : ℤ) * (u : ℤ) ^ 2 * hpell_uv
          obtain ⟨m, hmX, _⟩ := pell_descent hx3 Y X hX_pos hPell
          rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
          · exfalso
            rw [show m = 2 * k by omega, pellX_two_mul] at hmX
            have hxu2 : (x : ℤ) * (u : ℤ) ^ 2 = pellX x k ^ 2 := by dsimp only [X] at hmX; linarith
            have hnat : x * u ^ 2 = (pellX x k).natAbs ^ 2 := by
              simpa [Int.natAbs_mul, Int.natAbs_pow] using congr_arg Int.natAbs hxu2
            have hu_ne0 : u ≠ 0 := pow_ne_zero a (by omega)
            have hx_isSq : IsSquare x := by
              have hdiv : u ∣ (pellX x k).natAbs := by
                have hsq_dvd : u ^ 2 ∣ (pellX x k).natAbs ^ 2 := ⟨x, by linarith⟩
                exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hsq_dvd
              obtain ⟨c, hc⟩ := hdiv
              refine ⟨c, ?_⟩
              have h1 : x * u ^ 2 = (c * c) * u ^ 2 := by rw [hnat, hc]; ring
              exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < u ^ 2) h1
            exact hx_sq hx_isSq
          · rw [hk, (pell_two_mul_add_one x k).1] at hmX
            have hu_eq : pellU x k = (x : ℤ) ^ a := by
              have hxZ : (3 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx3
              have hu_sq : (u : ℤ) ^ 2 = pellU x k ^ 2 := by dsimp only [X] at hmX; nlinarith
              have hur_pos : 0 < pellU x k := (pellUV_pos hx3 k).1
              have hu_pos : (0 : ℤ) ≤ (u : ℤ) := Int.natCast_nonneg u
              have : (u : ℤ) = pellU x k := by nlinarith
              rw [← this]; push_cast [u]; rfl
            obtain ⟨hx_eq, ha_eq, _⟩ := ljunggren_pellU_eq_pow hx3 ha hu_eq
            exact ⟨hx_eq, ha_eq⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨11, ?_⟩
    decide

/-! ### Part 3: Backward-Compatible Prime-Power Corollaries -/

/-- **Ljunggren's Theorem (1943) for Odd Prime-Power Divisor Sums**:
    For every prime `p` and `a ≥ 1`, `σ(p^(2a)) = (p^(2a+1) - 1)/(p - 1)` is a perfect square
    if and only if `p = 3` and `a = 2` (where `σ(3^4) = 121 = 11^2`). -/
@[ualbf_core_theorem]
theorem ljunggren_sigma_prime_pow_isSquare_iff {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    IsSquare (sigma (p ^ (2 * a))) ↔ p = 3 ∧ a = 2 := by
  rw [sigma_prime_pow_eq_geomSum hp]
  exact ljunggren_odd_exp_isSquare_iff hp.two_le ha

/-- Explicit solution form of Ljunggren's theorem: if `σ(p^(2a)) = y^2` with `p` prime
    and `a ≥ 1`, then `p = 3`, `a = 2`, and `y = 11`. -/
@[ualbf_core_theorem]
theorem ljunggren_odd_prime_pow_eq_sq {p a y : ℕ} (hp : p.Prime) (ha : 1 ≤ a)
    (h : sigma (p ^ (2 * a)) = y ^ 2) :
    p = 3 ∧ a = 2 ∧ y = 11 := by
  obtain ⟨rfl, rfl⟩ := (ljunggren_sigma_prime_pow_isSquare_iff hp ha).mp ⟨y, by rw [h, sq]⟩
  have h121 : sigma (3 ^ (2 * 2)) = 121 := by
    rw [sigma_prime_pow_eq_geomSum (by decide : Nat.Prime 3)]; decide
  rw [h121] at h
  exact ⟨rfl, rfl, by nlinarith⟩

/-- Every prime-power divisor sum `σ(p^(2a))` with `(p, a) ≠ (3, 2)` and `a ≥ 1` has at least
    one prime factor `q` with odd `q`-adic valuation (forcing `rad_2(σ(p^(2a))) > 1`). -/
@[ualbf_core_theorem]
theorem ljunggren_sigma_prime_pow_exists_odd_val_prime {p a : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hne : ¬ (p = 3 ∧ a = 2)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ sigma (p ^ (2 * a)) ∧ (sigma (p ^ (2 * a))).factorization q % 2 = 1 := by
  set S := sigma (p ^ (2 * a))
  have hS_ne0 : S ≠ 0 := by
    unfold S sigma; rw [Nat.sum_divisors_prime_pow hp]
    have h0 : 0 ∈ Finset.range (2 * a + 1) := Finset.mem_range.mpr (by omega)
    have h1 : 1 ≤ ∑ i ∈ Finset.range (2 * a + 1), p ^ i :=
      le_trans (by simp) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0)
    omega
  by_contra h_all_even
  have heven : ∀ q ∈ S.primeFactors, Even (S.factorization q) := by
    intro q hq
    have hmod : S.factorization q % 2 ≠ 1 :=
      fun h1 => h_all_even ⟨q, Nat.prime_of_mem_primeFactors hq, Nat.dvd_of_mem_primeFactors hq, h1⟩
    exact Nat.even_iff.mpr (by omega)
  have hsq : IsSquare S := by
    refine ⟨∏ q ∈ S.primeFactors, q ^ (S.factorization q / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hS_ne0, Finsupp.prod, Nat.support_factorization]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    obtain ⟨t, ht⟩ := heven q hq
    rw [ht, show (t + t) / 2 = t by omega, ← pow_add]
  exact hne ((ljunggren_sigma_prime_pow_isSquare_iff hp ha).mp hsq)

end NumberTheory.Ljunggren
