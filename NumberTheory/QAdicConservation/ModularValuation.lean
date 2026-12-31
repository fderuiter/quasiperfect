import NumberTheory.Attributes
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

/-!
# Pure Modular Valuation Criteria for Arbitrary Linear Forms `a * N + b`

General Layer 1 modular `q`-adic valuation equivalences at arbitrary depth `k`
for linear forms `a * N + b` with `¬ (q ∣ a)` and `a * N + b ≠ 0`, together with
specializations to `2 * N + 1` and backward-compatible corollaries at `v_q = 0`,
`v_q = 1`, `mod 9`, and `mod 27` (ZERO `IsQuasiperfect` hypotheses):

- `linear_pow_dvd_iff_mod_eq`:
  for `q.Prime`, `¬ (q ∣ a)`, and canonical root `r < q ^ k` with `q ^ k ∣ a * r + b`,
  `q ^ k ∣ a * N + b ↔ N % q ^ k = r`.
- `factorization_linear_eq_iff`:
  `(a * N + b).factorization q = k ↔ (a * (N % q ^ k) + b) % q ^ k = 0 ∧ (a * (N % q ^ (k + 1)) + b) % q ^ (k + 1) ≠ 0`.
- `factorization_linear_eq_iff_mod_root`:
  `(a * N + b).factorization q = k ↔ N % q ^ k = r₁ ∧ N % q ^ (k + 1) ≠ r₂`.
- `factorization_two_mul_add_one_eq_iff`:
  for odd prime `q`, `(2 * N + 1).factorization q = k ↔ N % q ^ k = q ^ k / 2 ∧ N % q ^ (k + 1) ≠ q ^ (k + 1) / 2`.
- Backward-compatible corollaries `factorization_two_mul_add_one_eq_one_of_mod`,
  `factorization_two_mul_add_one_three_eq_one_of_mod_nine`,
  `factorization_two_mul_add_one_three_ge_two_of_mod_nine_four`,
  `factorization_two_mul_add_one_three_eq_two_of_mod_27`, and
  `factorization_two_mul_add_one_eq_zero_of_mod`.
-/

namespace NumberTheory.QAdicConservation

/-! ### Part 1: Arbitrary Linear Forms `a * N + b` at Arbitrary Depth `k` -/

/-- Congruence reduction for a linear form `a * N + b` modulo `m`:
    `m ∣ a * N + b ↔ (a * (N % m) + b) % m = 0`. -/
theorem linear_dvd_iff_mod_eq_zero {a b N m : ℕ} :
    m ∣ a * N + b ↔ (a * (N % m) + b) % m = 0 := by
  have hmod : (a * N + b) % m = (a * (N % m) + b) % m := by
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  rw [Nat.dvd_iff_mod_eq_zero, hmod]

/-- **General `k`-th exact valuation equivalence (residue form)** for an arbitrary
    linear form `a * N + b ≠ 0` and any prime `q`:
    `v_q(a * N + b) = k ↔ (a * (N % q^k) + b) % q^k = 0 ∧ (a * (N % q^(k+1)) + b) % q^(k+1) ≠ 0`. -/
@[ualbf_core_theorem]
theorem factorization_linear_eq_iff {a b N q k : ℕ}
    (hq : q.Prime) (hne : a * N + b ≠ 0) :
    (a * N + b).factorization q = k ↔
      (a * (N % q ^ k) + b) % q ^ k = 0 ∧
      (a * (N % q ^ (k + 1)) + b) % q ^ (k + 1) ≠ 0 := by
  simp only [ne_eq, ← linear_dvd_iff_mod_eq_zero, hq.pow_dvd_iff_le_factorization hne]
  omega

/-- **Unique canonical root characterization modulo `q ^ k`**:
    if `q` is prime, `¬ (q ∣ a)`, and `r < q ^ k` satisfies `q ^ k ∣ a * r + b`, then
    `q ^ k ∣ a * N + b ↔ N % q ^ k = r`. -/
@[ualbf_core_theorem]
theorem linear_pow_dvd_iff_mod_eq {a b N q k r : ℕ}
    (hq : q.Prime) (hndvd : ¬ (q ∣ a))
    (hr_lt : r < q ^ k) (hr : q ^ k ∣ a * r + b) :
    q ^ k ∣ a * N + b ↔ N % q ^ k = r := by
  constructor
  · intro hdvd
    have hcop : Nat.Coprime (q ^ k) a := (hq.coprime_iff_not_dvd.mpr hndvd).pow_left k
    have hsub : q ^ k ∣ a * (N % q ^ k) + b :=
      Nat.dvd_of_mod_eq_zero (linear_dvd_iff_mod_eq_zero.mp hdvd)
    rcases le_total (N % q ^ k) r with hle | hle
    · have hdiff : a * (r - N % q ^ k) = (a * r + b) - (a * (N % q ^ k) + b) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdvd_diff : q ^ k ∣ a * (r - N % q ^ k) := by
        rw [hdiff]
        exact Nat.dvd_sub hr hsub
      have hdvd_sub : q ^ k ∣ r - N % q ^ k := hcop.dvd_of_dvd_mul_left hdvd_diff
      have hlt : r - N % q ^ k < q ^ k := lt_of_le_of_lt (Nat.sub_le r _) hr_lt
      have hzero : r - N % q ^ k = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub hlt
      omega
    · have hdiff : a * (N % q ^ k - r) = (a * (N % q ^ k) + b) - (a * r + b) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have hdvd_diff : q ^ k ∣ a * (N % q ^ k - r) := by
        rw [hdiff]
        exact Nat.dvd_sub hsub hr
      have hdvd_sub : q ^ k ∣ N % q ^ k - r := hcop.dvd_of_dvd_mul_left hdvd_diff
      have hN_lt : N % q ^ k < q ^ k := Nat.mod_lt N (pow_pos hq.pos k)
      have hlt : N % q ^ k - r < q ^ k := lt_of_le_of_lt (Nat.sub_le _ _) hN_lt
      have hzero : N % q ^ k - r = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub hlt
      omega
  · intro hmod
    rw [linear_dvd_iff_mod_eq_zero, hmod]
    exact Nat.mod_eq_zero_of_dvd hr

/-- **Lower-bound valuation equivalence for linear forms `a * N + b`** via a canonical
    root `r < q ^ k` satisfying `q ^ k ∣ a * r + b`:
    `k ≤ (a * N + b).factorization q ↔ N % q ^ k = r`. -/
@[ualbf_core_theorem]
theorem factorization_linear_ge_iff_mod_root {a b N q k r : ℕ}
    (hq : q.Prime) (hndvd : ¬ (q ∣ a)) (hne : a * N + b ≠ 0)
    (hr_lt : r < q ^ k) (hr : q ^ k ∣ a * r + b) :
    k ≤ (a * N + b).factorization q ↔ N % q ^ k = r := by
  rw [← hq.pow_dvd_iff_le_factorization hne]
  exact linear_pow_dvd_iff_mod_eq hq hndvd hr_lt hr

/-- **General `k`-th exact valuation equivalence (canonical root form)** for an arbitrary
    linear form `a * N + b ≠ 0` with `¬ (q ∣ a)`:
    given canonical roots `r₁ < q ^ k` with `q ^ k ∣ a * r₁ + b` and `r₂ < q ^ (k + 1)`
    with `q ^ (k + 1) ∣ a * r₂ + b`,
    `(a * N + b).factorization q = k ↔ N % q ^ k = r₁ ∧ N % q ^ (k + 1) ≠ r₂`. -/
@[ualbf_core_theorem]
theorem factorization_linear_eq_iff_mod_root {a b N q k r₁ r₂ : ℕ}
    (hq : q.Prime) (hndvd : ¬ (q ∣ a)) (hne : a * N + b ≠ 0)
    (hr₁_lt : r₁ < q ^ k) (hr₁ : q ^ k ∣ a * r₁ + b)
    (hr₂_lt : r₂ < q ^ (k + 1)) (hr₂ : q ^ (k + 1) ∣ a * r₂ + b) :
    (a * N + b).factorization q = k ↔ N % q ^ k = r₁ ∧ N % q ^ (k + 1) ≠ r₂ := by
  simp only [ne_eq, ← linear_pow_dvd_iff_mod_eq hq hndvd hr₁_lt hr₁,
    ← linear_pow_dvd_iff_mod_eq hq hndvd hr₂_lt hr₂,
    hq.pow_dvd_iff_le_factorization hne]
  omega

/-- **Zero-valuation equivalence for linear forms `a * N + b`** via a canonical root
    `r < q` satisfying `q ∣ a * r + b`:
    `(a * N + b).factorization q = 0 ↔ N % q ≠ r`. -/
@[ualbf_core_theorem]
theorem factorization_linear_eq_zero_iff_mod_root {a b N q r : ℕ}
    (hq : q.Prime) (hndvd : ¬ (q ∣ a)) (hne : a * N + b ≠ 0)
    (hr_lt : r < q) (hr : q ∣ a * r + b) :
    (a * N + b).factorization q = 0 ↔ N % q ≠ r := by
  have h := factorization_linear_eq_iff_mod_root (k := 0) (r₁ := 0) (r₂ := r)
    hq hndvd hne (by simp) (by simp) (by simpa using hr_lt) (by simpa using hr)
  simpa [Nat.mod_one] using h

/-! ### Part 2: Specialization to `2 * N + 1` at Arbitrary Depth `k` -/

private lemma odd_pow_half_spec {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2) (k : ℕ) :
    q ^ k / 2 < q ^ k ∧ q ^ k ∣ 2 * (q ^ k / 2) + 1 := by
  have hodd : Odd (q ^ k) := (hq.odd_of_ne_two hq_odd).pow
  obtain ⟨m, hm⟩ := hodd
  have hpos : 0 < q ^ k := pow_pos hq.pos k
  refine ⟨by omega, ?_⟩
  have hEq : 2 * (q ^ k / 2) + 1 = q ^ k := by omega
  rw [hEq]

/-- **Lower-bound `k`-th valuation equivalence for `2 * N + 1`**:
    for any odd prime `q` and any `k : ℕ`,
    `k ≤ (2 * N + 1).factorization q ↔ N % q ^ k = q ^ k / 2`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_ge_iff {N q k : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) :
    k ≤ (2 * N + 1).factorization q ↔ N % q ^ k = q ^ k / 2 := by
  have hndvd : ¬ (q ∣ 2) := fun h => hq_odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  obtain ⟨hlt, hdvd⟩ := odd_pow_half_spec hq hq_odd k
  exact factorization_linear_ge_iff_mod_root hq hndvd (by omega) hlt hdvd

/-- **General exact `k`-th valuation equivalence for `2 * N + 1`**:
    for any odd prime `q` and any `k : ℕ` (in particular `k ≥ 1`),
    `(2 * N + 1).factorization q = k ↔ N % q ^ k = q ^ k / 2 ∧ N % q ^ (k + 1) ≠ q ^ (k + 1) / 2`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_eq_iff {N q k : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) :
    (2 * N + 1).factorization q = k ↔
      N % q ^ k = q ^ k / 2 ∧ N % q ^ (k + 1) ≠ q ^ (k + 1) / 2 := by
  have hndvd : ¬ (q ∣ 2) := fun h => hq_odd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  obtain ⟨hlt1, hdvd1⟩ := odd_pow_half_spec hq hq_odd k
  obtain ⟨hlt2, hdvd2⟩ := odd_pow_half_spec hq hq_odd (k + 1)
  exact factorization_linear_eq_iff_mod_root hq hndvd (by omega) hlt1 hdvd1 hlt2 hdvd2

/-! ### Part 3: Backward-Compatible Low-Depth Corollaries for `2 * N + 1` -/

/-- Modular criterion for exact valuation `v_q(2N + 1) = 1`:
    for any odd prime `q`, if `N % q = q / 2` and `N % q^2 ≠ q^2 / 2`, then
    `(2 * N + 1).factorization q = 1`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_eq_one_of_mod {N q : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2)
    (hmod1 : N % q = q / 2) (hmod2 : N % (q ^ 2) ≠ q ^ 2 / 2) :
    (2 * N + 1).factorization q = 1 :=
  (factorization_two_mul_add_one_eq_iff (k := 1) hq hq_odd).mpr
    ⟨by simpa using hmod1, by simpa using hmod2⟩

/-- When `N % 9 ∈ {1, 7}`, exact 3-adic valuation `v_3(2N + 1) = 1`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_three_eq_one_of_mod_nine {N : ℕ}
    (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    (2 * N + 1).factorization 3 = 1 :=
  factorization_two_mul_add_one_eq_one_of_mod Nat.prime_three (by decide)
    (by rcases hmod with h | h <;> omega) (by rcases hmod with h | h <;> omega)

/-- When `N % 9 = 4`, exact 3-adic valuation satisfies `v_3(2N + 1) ≥ 2`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_three_ge_two_of_mod_nine_four {N : ℕ} (hmod : N % 9 = 4) :
    2 ≤ (2 * N + 1).factorization 3 :=
  (factorization_two_mul_add_one_ge_iff (k := 2) Nat.prime_three (by decide)).mpr hmod

/-- When `N % 27 ∈ {4, 22}`, exact 3-adic valuation is `v_3(2N + 1) = 2`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_three_eq_two_of_mod_27 {N : ℕ}
    (hmod : N % 27 = 4 ∨ N % 27 = 22) :
    (2 * N + 1).factorization 3 = 2 :=
  (factorization_two_mul_add_one_eq_iff (k := 2) Nat.prime_three (by decide)).mpr
    ⟨by rcases hmod with h | h <;> omega, by rcases hmod with h | h <;> omega⟩

/-- Modular criterion for zero valuation `v_q(2N + 1) = 0`:
    for any odd prime `q`, if `N % q ≠ q / 2`, then `(2 * N + 1).factorization q = 0`. -/
@[ualbf_core_theorem]
theorem factorization_two_mul_add_one_eq_zero_of_mod {N q : ℕ}
    (hq : q.Prime) (hq_odd : q ≠ 2) (hmod : N % q ≠ q / 2) :
    (2 * N + 1).factorization q = 0 :=
  (factorization_two_mul_add_one_eq_iff (k := 0) hq hq_odd).mpr
    ⟨by simp [Nat.mod_one], by simpa using hmod⟩

end NumberTheory.QAdicConservation
