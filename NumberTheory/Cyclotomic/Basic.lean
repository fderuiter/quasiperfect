import NumberTheory.Basic
import NumberTheory.Arithmetic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclotomic Expansion of `σ(p^(2e))` & Evaluation Bounds
-/

namespace NumberTheory.Cyclotomic

open NumberTheory.Arithmetic
open Finset Nat Polynomial

/--
  Cyclotomic expansion of σ(p^{2e}).
  σ(p^{2e}) factors exactly into ∏_{d | 2e+1, d>1} Φ_d(p).
-/
lemma sigma_prime_pow_cyclotomic (p e : ℕ) (hp : p.Prime) :
  sigma (p ^ (2 * e)) = ∏ d ∈ (2 * e + 1).divisors \ {1}, (eval (p : ℤ) (cyclotomic d ℤ)).natAbs := by
  -- Step 1: σ(p^{2e}) = ∑ k in range(2e+1), p^k
  have h_sigma : sigma (p ^ (2 * e)) = ∑ x ∈ Finset.range (2 * e + 1), p ^ x := by
    unfold sigma
    exact sum_divisors_prime_pow hp
  rw [h_sigma]
  -- Step 2: Use the polynomial identity ∏_{d | n, d ≠ 1} Φ_d(X) = ∑_{i < n} X^i
  have h_pos : 0 < 2 * e + 1 := by omega
  have h_poly : ∏ i ∈ (2 * e + 1).divisors.erase 1, cyclotomic i ℤ =
      ∑ i ∈ Finset.range (2 * e + 1), X ^ i :=
    prod_cyclotomic_eq_geom_sum h_pos ℤ
  -- Step 3: Evaluate the polynomial identity at (p : ℤ)
  have h_eval : eval (↑p : ℤ) (∏ i ∈ (2 * e + 1).divisors.erase 1, cyclotomic i ℤ) =
      eval (↑p : ℤ) (∑ i ∈ Finset.range (2 * e + 1), X ^ i) := by
    rw [h_poly]
  rw [eval_prod] at h_eval
  rw [eval_geom_sum] at h_eval
  -- h_eval : ∏ i ∈ (2*e+1).divisors.erase 1, eval ↑p (cyclotomic i ℤ) = ∑ i ∈ range (2*e+1), ↑p ^ i
  -- Step 4: Convert divisors.erase 1 to divisors \ {1}
  rw [← Finset.sdiff_singleton_eq_erase] at h_eval
  -- Step 5: The ℤ geometric sum = ℕ geometric sum cast up
  have h_cast : (∑ x ∈ Finset.range (2 * e + 1), (p : ℤ) ^ x) =
      ↑(∑ x ∈ Finset.range (2 * e + 1), p ^ x) := by
    push_cast
    rfl
  rw [h_cast] at h_eval
  -- Step 6: Each cyclotomic polynomial eval at p ≥ 2 is positive
  have hp_cast_gt1 : (1 : ℤ) < (p : ℤ) := by
    have := hp.two_le; omega
  have h_each_pos : ∀ d ∈ (2 * e + 1).divisors \ {1},
      0 < eval (↑p : ℤ) (cyclotomic d ℤ) := by
    intro d hd
    exact Polynomial.cyclotomic_pos' d hp_cast_gt1
  -- natAbs distributes over the product
  have h_natAbs_prod : (∏ d ∈ (2 * e + 1).divisors \ {1},
      eval (↑p : ℤ) (cyclotomic d ℤ)).natAbs =
      ∏ d ∈ (2 * e + 1).divisors \ {1},
      (eval (↑p : ℤ) (cyclotomic d ℤ)).natAbs :=
    map_prod Int.natAbsHom _ _
  -- The product is positive, so natAbs is the identity (modulo cast)
  have _h_prod_pos : 0 < ∏ d ∈ (2 * e + 1).divisors \ {1},
      eval (↑p : ℤ) (cyclotomic d ℤ) :=
    Finset.prod_pos h_each_pos
  -- Combine: sum = natAbs(prod) = prod of natAbs
  have h_sum_eq : (↑(∑ x ∈ Finset.range (2 * e + 1), p ^ x) : ℤ) =
      ∏ d ∈ (2 * e + 1).divisors \ {1}, eval (↑p : ℤ) (cyclotomic d ℤ) :=
    h_eval.symm
  rw [← h_natAbs_prod, ← h_sum_eq, Int.natAbs_natCast]

/--
  Every cyclotomic factor `|Φ_d(p)|` with `d ∣ 2e + 1` and `1 < d`
  divides `σ(p^{2e})`.
-/
lemma cyclotomic_eval_dvd_sigma_pp (p e d : ℕ) (hp : p.Prime)
    (hd : d ∣ 2 * e + 1) (hd1 : 1 < d) :
    (eval (p : ℤ) (cyclotomic d ℤ)).natAbs ∣ sigma (p ^ (2 * e)) := by
  rw [sigma_prime_pow_cyclotomic p e hp]
  have hmem : d ∈ (2 * e + 1).divisors \ {1} := by
    rw [Finset.mem_sdiff, Nat.mem_divisors, Finset.mem_singleton]
    exact ⟨⟨hd, by omega⟩, by omega⟩
  exact Finset.dvd_prod_of_mem _ hmem

/--
  For a prime index `d`, `|Φ_d(p)|` equals the geometric sum `∑ i < d, p^i`.
-/
lemma cyclotomic_prime_eval_natAbs (p d : ℕ) (hd : d.Prime) :
    (eval (p : ℤ) (cyclotomic d ℤ)).natAbs = ∑ i ∈ Finset.range d, p ^ i := by
  haveI : Fact d.Prime := ⟨hd⟩
  rw [Polynomial.cyclotomic_prime ℤ d, Polynomial.eval_geom_sum]
  have hcast : (∑ i ∈ Finset.range d, (p : ℤ) ^ i) = ↑(∑ i ∈ Finset.range d, p ^ i) := by
    push_cast
    rfl
  rw [hcast, Int.natAbs_natCast]

/--
  The sum of divisors of `p^{2e}`.
  Since `p` is prime, this evaluates precisely to the geometric sum
  `1 + p + p^2 + ... + p^{2e}`.
-/
def sigma_prime_pow (p e : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * e + 1), p ^ i

/-! ### Zsigmondy's Theorem — Decomposed Proof via Cyclotomic Polynomials

The proof proceeds by analyzing the factorization `a^n - 1 = ∏_{d | n} Φ_d(a)`.
A "primitive prime divisor" of `a^n - 1` is a prime dividing `Φ_n(a)` but not `n`.

The chain of sub-results:
- **Lower bound** on `|Φ_n(a)|` showing it grows with `n`.
- **Φ_n(a) > 1** implies it has a prime factor.
- **Primitivity**: any prime `q | Φ_n(a)` with `q ∤ n` is primitive.
- **GCD structure**: distinct cyclotomic evaluations share only primes dividing `n`.
- **Valuation-1**: if `q | Φ_n(a)` and `q | n`, then `q` appears with multiplicity exactly 1.
- **Non-exceptional verification**: `(p, 1, 2e+1)` is never an exceptional case.
- **Final assembly**.
-/

/--
  Lower bound on Φ_n(p).

  For a prime `p ≥ 2` and `n ≥ 3`, the cyclotomic polynomial evaluation
  satisfies `Φ_n(p) ≥ (p - 1)^{φ(n)}`.

  This follows from the product formula `Φ_n(p) = ∏_{ζ} (p - ζ)` and
  the triangle inequality `|p - ζ| ≥ p - 1` for each root on the unit circle.
-/
lemma cyclotomic_eval_lower_bound (p n : ℕ) (hp : p.Prime) (hn : 3 ≤ n) :
    (p - 1) ^ n.totient ≤ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs := by
  -- Mathlib provides the strict bound: (p-1)^φ(n) < |Φ_n(p)| for n > 1 and p ≠ 1
  have hn' : 1 < n := by omega
  have hp_ne_one : p ≠ 1 := Nat.Prime.one_lt hp |>.ne'
  exact le_of_lt (Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn' hp_ne_one)

/--
  Φ_n(p) > 1 for primes p and n ≥ 3.

  Since `p ≥ 2` we have `p - 1 ≥ 1`, so `(p-1)^{φ(n)} ≥ 1`.
  Combined with `φ(n) ≥ 2` for `n ≥ 3`, we get `Φ_n(p) ≥ (p-1)^2 ≥ 1`.
-/
lemma cyclotomic_eval_gt_one (p n : ℕ) (hp : p.Prime) (hn : 3 ≤ n) :
    1 < (eval (p : ℤ) (cyclotomic n ℤ)).natAbs := by
  -- Chain: 1 ≤ (p-1)^φ(n) < |Φ_n(p)|
  have hn' : 1 < n := by omega
  have hp_ne_one : p ≠ 1 := hp.one_lt.ne'
  have h_strict := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn' hp_ne_one
  have h_pm1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have h_base : 1 ≤ (p - 1) ^ n.totient := Nat.one_le_pow _ _ h_pm1
  exact lt_of_le_of_lt h_base h_strict

/--
  Φ_n(p) divides p^n - 1.

  Immediate from the cyclotomic factorization `p^n - 1 = ∏_{d | n} Φ_d(p)`.
-/
lemma cyclotomic_eval_dvd_pow_sub_one (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    (eval (p : ℤ) (cyclotomic n ℤ)).natAbs ∣ p ^ n - 1 := by
  -- Step 1: ∏_{d | n} Φ_d(X) = X^n - 1
  have h_prod := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn ℤ
  -- Step 2: Evaluate at (p : ℤ)
  have h_eval_eq : ∏ d ∈ n.divisors, eval (↑p : ℤ) (cyclotomic d ℤ)
      = (↑p : ℤ) ^ n - 1 := by
    have h := congr_arg (eval (↑p : ℤ)) h_prod
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at h
    exact h
  -- Step 3: Φ_n(p) divides the product since n ∈ n.divisors
  have h_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
  have h_dvd_int : eval (↑p : ℤ) (cyclotomic n ℤ) ∣ (↑p : ℤ) ^ n - 1 :=
    h_eval_eq ▸ Finset.dvd_prod_of_mem _ h_mem
  -- Step 4: Transfer to natAbs
  have h_natAbs_dvd := Int.natAbs_dvd_natAbs.mpr h_dvd_int
  -- Step 5: natAbs((↑p)^n - 1) = p^n - 1
  have h_pos : 1 ≤ p ^ n := Nat.one_le_pow _ p hp.one_lt.le
  have h_cast_eq : (↑(p ^ n - 1 : ℕ) : ℤ) = (↑p : ℤ) ^ n - 1 := by
    rw [Nat.cast_sub h_pos]; push_cast; ring
  rw [show ((↑p : ℤ) ^ n - 1).natAbs = p ^ n - 1 from by
    rw [← h_cast_eq, Int.natAbs_natCast]] at h_natAbs_dvd
  exact h_natAbs_dvd


end NumberTheory.Cyclotomic
