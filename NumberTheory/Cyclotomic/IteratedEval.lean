import NumberTheory.Cyclotomic.Primitivity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Iterated Cyclotomic Evaluation & Geometric-Sum Valuation
-/

namespace NumberTheory.Cyclotomic

open NumberTheory.Arithmetic
open Finset Nat Polynomial

/-! ### Valuation-1 Lemma: Exact Divisibility of Φ_n(p)

When `q | Φ_n(p)` and `q | n`, the prime `q` appears with multiplicity
exactly 1. The proof decomposes into:
- **Fermat congruence**: `p^q ≡ p (mod q)` for prime `q`.
- **Polynomial congruence**: `f(a) ≡ f(b) (mod q)` when `a ≡ b`.
- **Expansion identity**: `Φ_m(p^q) = Φ_{mq}(p) · Φ_m(p)` when `q ∤ m`.
- **Isolation**: only `Φ_{mq}(p)` among the product is divisible by `q`.
- **Step lemma**: combining the above to show `q ∤ Φ_{mq}(p)`.
- **Iteration**: across q-powers to show `q² ∤ Φ_n(p)`.
-/

/--
  Fermat's little theorem (ZMod version).
  For prime `q`, `(p : ZMod q) ^ q = (p : ZMod q)`.
-/
lemma zmod_pow_prime_eq_self (q : ℕ) (hq : q.Prime) (a : ZMod q) :
    a ^ q = a := by
  haveI : Fact q.Prime := ⟨hq⟩
  exact ZMod.pow_card a

/--
  Polynomial evaluation respects Fermat congruence.
  For prime `q` and any polynomial `f ∈ ℤ[X]`, `f(p^q) ≡ f(p) (mod q)`.
  Follows from `p^q ≡ p (mod q)` (Fermat).
-/
lemma eval_pow_prime_congr_zmod (q : ℕ) (hq : q.Prime) (p : ℕ) (f : ℤ[X]) :
    (q : ℤ) ∣ (eval ((p : ℤ) ^ q) f - eval (p : ℤ) f) := by
  haveI : Fact q.Prime := ⟨hq⟩
  -- It suffices to show the difference is zero in ZMod q
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- Cast both evaluations to ZMod q
  push_cast
  -- Use the ring hom compatibility: cast(eval a f) = eval (cast a) (map cast f)
  rw [int_cast_eval_eq_eval_map_cast, int_cast_eval_eq_eval_map_cast]
  -- Normalize the coercion: (↑((↑p : ℤ) ^ q) : ZMod q) = ((↑p : ZMod q) ^ q)
  simp only [Int.cast_pow, Int.cast_natCast]
  -- By Fermat's little theorem: (↑p : ZMod q)^q = (↑p : ZMod q)
  rw [ZMod.pow_card]
  ring

/--
  Expansion identity for cyclotomic polynomials.
  When `q ∤ m` (with `q` prime):
    `Φ_m(p) · Φ_{mq}(p) = Φ_m(p^q)`.
  Direct evaluation of `cyclotomic_expand_eq_cyclotomic_mul`.
-/
lemma cyclotomic_expand_eval (p m q : ℕ) (hq : q.Prime) (hqm : ¬(q ∣ m)) :
    eval (p : ℤ) (cyclotomic m ℤ) * eval (p : ℤ) (cyclotomic (m * q) ℤ) =
    eval ((p : ℤ) ^ q) (cyclotomic m ℤ) := by
  have h_expand := Polynomial.cyclotomic_expand_eq_cyclotomic_mul hq hqm ℤ
  -- expand R q (cyclotomic m R) = cyclotomic (m * q) R * cyclotomic m R
  have h_eval := congr_arg (eval (p : ℤ)) h_expand
  rw [eval_mul] at h_eval
  -- eval p (expand q (Φ_m)) = Φ_m(p^q)
  rw [Polynomial.expand_eval] at h_eval
  -- h_eval : Φ_m(p^q) = Φ_{mq}(p) * Φ_m(p)
  linarith


/--
  Single-step valuation lemma.

  If `q ∤ m`, `q ∤ Φ_m(p)`, and `Φ_m(p^q) ≡ Φ_m(p) (mod q)`, then
  from `Φ_m(p^q) = Φ_{mq}(p) · Φ_m(p)`, we deduce `q ∤ Φ_{mq}(p)`.

  *Proof:* `Φ_{mq}(p) · Φ_m(p) = Φ_m(p^q) ≡ Φ_m(p) (mod q)`.
  So `Φ_m(p) · (Φ_{mq}(p) - 1) ≡ 0 (mod q)`.
  Since `q` is prime and `q ∤ Φ_m(p)`, we get `Φ_{mq}(p) ≡ 1 (mod q)`.
  In particular, `q ∤ Φ_{mq}(p)`.
-/
lemma cyclotomic_step_not_dvd (p m q : ℕ)
    (hq_prime : q.Prime) (hqm : ¬(q ∣ m))
    (hq_not_dvd_base : ¬(q ∣ (eval (p : ℤ) (cyclotomic m ℤ)).natAbs))
    (_hm_pos : 0 < m) :
    ¬(q ∣ (eval (p : ℤ) (cyclotomic (m * q) ℤ)).natAbs) := by
  -- Work in ℤ. Let Φm = eval p (cyclotomic m ℤ), Φmq = eval p (cyclotomic (m*q) ℤ).
  set Φm := eval (p : ℤ) (cyclotomic m ℤ) with hΦm_def
  set Φmq := eval (p : ℤ) (cyclotomic (m * q) ℤ) with hΦmq_def
  -- Step 1: Φm * Φmq = Φm(p^q) (expansion identity)
  have h_expand : Φm * Φmq = eval ((p : ℤ) ^ q) (cyclotomic m ℤ) :=
    cyclotomic_expand_eval p m q hq_prime hqm
  -- Step 2: q | (Φm(p^q) - Φm) (Fermat congruence)
  have h_fermat : (q : ℤ) ∣ (eval ((p : ℤ) ^ q) (cyclotomic m ℤ) - Φm) :=
    eval_pow_prime_congr_zmod q hq_prime p (cyclotomic m ℤ)
  -- Step 3: q | (Φm * Φmq - Φm) = Φm * (Φmq - 1)
  have h_factor : (q : ℤ) ∣ (Φm * (Φmq - 1)) := by
    have : Φm * (Φmq - 1) = Φm * Φmq - Φm := by ring
    rw [this, h_expand]
    exact h_fermat
  -- Step 4: q ∤ Φm (as integers)
  have hq_not_dvd_Φm : ¬((q : ℤ) ∣ Φm) := by
    intro h_dvd
    apply hq_not_dvd_base
    rw [hΦm_def]
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h_dvd)
  -- Step 5: Since q is prime and q ∤ Φm, by Euclid: q | (Φmq - 1)
  have hq_dvd_sub : (q : ℤ) ∣ (Φmq - 1) := by
    have hq_int_prime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
    exact (hq_int_prime.dvd_or_dvd h_factor).resolve_left hq_not_dvd_Φm
  -- Step 6: Φmq ≡ 1 (mod q), so q ∤ Φmq
  intro h_dvd_mq
  apply hq_not_dvd_base
  -- If q | Φmq then q | (Φmq - (Φmq - 1)) = 1, contradiction
  have hq_dvd_Φmq : (q : ℤ) ∣ Φmq := by
    rw [hΦmq_def]
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h_dvd_mq)
  have hq_dvd_one : (q : ℤ) ∣ 1 := by
    have : (1 : ℤ) = Φmq - (Φmq - 1) := by ring
    rw [this]
    exact dvd_sub hq_dvd_Φmq hq_dvd_sub
  have _hq_le_one : q ≤ 1 := by
    have := Int.le_of_dvd one_pos hq_dvd_one
    exact_mod_cast this
  exact absurd hq_prime.one_lt (by omega)

/--
  Iterated step: q does not divide Φ_{m·q^k} for k ≥ 1.

  By iterating the single-step valuation lemma and the Fermat congruence for the `expand` case,
  if `q ∤ Φ_m(p)` and `q ∤ m`, then for all `k ≥ 1`:
  `q ∤ Φ_{m · q^k}(p)`.

  *Proof:*
  - Base case `k = 1`: By `cyclotomic_step_not_dvd`.
  - Inductive step `k → k+1` (for `k ≥ 1`):
    `Φ_{m·q^{k+1}}(p) = Φ_{m·q^k}(p^q)` (from `cyclotomic_expand_eq_cyclotomic`
    since `q | m·q^k`), and `Φ_{m·q^k}(p^q) ≡ Φ_{m·q^k}(p) (mod q)` by Fermat.
    So `q ∤ Φ_{m·q^k}(p)` implies `q ∤ Φ_{m·q^{k+1}}(p)`.
-/
lemma cyclotomic_iterated_not_dvd (p m q : ℕ) (k : ℕ)
    (hq_prime : q.Prime) (hqm : ¬(q ∣ m))
    (hq_not_dvd_base : ¬(q ∣ (eval (p : ℤ) (cyclotomic m ℤ)).natAbs))
    (hm_pos : 0 < m) (hk : 1 ≤ k) :
    ¬(q ∣ (eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ)).natAbs) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk_zero : k = 0
    · -- Base case: k = 0, so succ k = 1, and m * q^1 = m * q
      rw [hk_zero, pow_one]
      exact cyclotomic_step_not_dvd p m q hq_prime hqm hq_not_dvd_base hm_pos
    · -- Inductive step: k ≥ 1, so succ k ≥ 2
      -- IH: q ∤ Φ_{m·q^k}(p)
      have ih' := ih (by omega : 1 ≤ k)
      -- Identity: expand q (Φ_{m·q^k}) = Φ_{m·q^{k+1}} since q | m·q^k
      have hq_dvd_mqk : q ∣ m * q ^ k := dvd_mul_of_dvd_right (dvd_pow_self q (by omega : k ≠ 0)) m
      have h_expand := Polynomial.cyclotomic_expand_eq_cyclotomic hq_prime hq_dvd_mqk ℤ
      -- expand gives: Φ_{m·q^k}(p^q) = Φ_{m·q^k · q}(p) = Φ_{m·q^{k+1}}(p)
      have h_eval := congr_arg (eval (p : ℤ)) h_expand
      rw [Polynomial.expand_eval] at h_eval
      -- h_eval : eval (p^q) (Φ_{m·q^k}) = eval p (Φ_{m·q^k · q})
      -- Rewrite m * q^k * q = m * q^(k+1)
      have h_index : m * q ^ k * q = m * q ^ (k + 1) := by ring
      rw [h_index] at h_eval
      -- Fermat: Φ_{m·q^k}(p^q) ≡ Φ_{m·q^k}(p) (mod q)
      have hq_dvd_diff : (q : ℤ) ∣ eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ) - eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ) := by
        have h := eval_pow_prime_congr_zmod q hq_prime p (cyclotomic (m * q ^ k) ℤ)
        rw [h_eval] at h
        exact h
      -- If q | Φ_{m·q^{k+1}}(p), then since q | (Φ_{m·q^{k+1}}(p) - Φ_{m·q^k}(p)),
      -- we'd get q | Φ_{m·q^k}(p), contradicting ih'.
      intro h_dvd
      apply ih'
      -- q divides the natAbs of Φ_{m·q^k}(p)
      have hq_dvd_int : (q : ℤ) ∣ eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ) :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h_dvd)

      -- q | Φ_{m·q^{k+1}}(p) and q | (Φ_{m·q^{k+1}}(p) - Φ_{m·q^k}(p))
      -- implies q | Φ_{m·q^k}(p)
      have hq_dvd_mqk_eval : (q : ℤ) ∣ eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ) := by
        have h_sub := dvd_sub hq_dvd_int hq_dvd_diff
        have h_eq : eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ) -
            (eval (p : ℤ) (cyclotomic (m * q ^ (k + 1)) ℤ) -
             eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ)) = eval (p : ℤ) (cyclotomic (m * q ^ k) ℤ) := by ring
        rw [h_eq] at h_sub
        exact h_sub
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hq_dvd_mqk_eval)

/--
  Binomial truncation modulo q².

  For any `q h : ℤ` and `i : ℕ`:
    `q² | ((1 + q·h)^i - 1 - i·q·h)`.

  *Proof:* By induction on `i`.
  - Base: `(1+qh)^0 - 1 - 0 = 0`. ✓
  - Step: `(1+qh)^{i+1} = (1+qh)^i · (1+qh) = (1 + iqh + q²r)(1+qh)`
    `= 1 + (i+1)qh + q²(ih² + r(1+qh))`.
-/
lemma binomial_mod_sq (q h : ℤ) : ∀ (i : ℕ),
    (q ^ 2) ∣ ((1 + q * h) ^ i - 1 - ↑i * q * h) := by
  intro i
  induction i with
  | zero => simp
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    -- hr : (1 + q*h)^n - 1 - n*q*h = q²*r
    -- So (1+q*h)^n = 1 + n*q*h + q²*r
    have h_pow : (1 + q * h) ^ n = 1 + ↑n * q * h + q ^ 2 * r := by linarith
    use ↑n * h ^ 2 + r * (1 + q * h)
    rw [pow_succ, h_pow]
    push_cast
    ring

/--
  LTE core: the geometric sum has exact q-valuation 1.

  For an odd prime `q` and integer `x` with `q | (x - 1)`:
    `q | (1 + x + x² + ⋯ + x^{q-1})` but `q² ∤ (1 + x + ⋯ + x^{q-1})`.

  *Proof:* Write `x = 1 + q·h`. By `binomial_mod_sq`:
    `x^i = 1 + i·q·h + q²·r_i`,
  so `Σ x^i = q + q·h·Σi + q²·Σr_i`.
  Since `Σ_{i=0}^{q-1} i = q(q-1)/2` and `q` is odd, `q | q·h·Σi` twice,
  giving `q² | q·h·Σi`. So `Σ x^i ≡ q (mod q²)`.
  Then `q | q` ✓ and `q² ∤ q` (since `q ≥ 3 > 1`).
-/
lemma geom_sum_prime_valuation_one (q : ℕ) (x : ℤ) (hq : q.Prime) (hq_odd : q ≠ 2)
    (hqx : (q : ℤ) ∣ (x - 1)) :
    (q : ℤ) ∣ (∑ i ∈ Finset.range q, x ^ i) ∧
    ¬((q : ℤ) ^ 2 ∣ (∑ i ∈ Finset.range q, x ^ i)) := by
  -- Step 1: Write x = 1 + q*h
  obtain ⟨h, hh⟩ := hqx
  have hx : x = 1 + (q : ℤ) * h := by linarith
  -- Step 2: Each x^i ≡ 1 + i*q*h (mod q²), via binomial_mod_sq
  -- From binomial_mod_sq: q² | (x^i - 1 - i*q*h) for each i.
  -- So Σ x^i = Σ(1 + i*q*h) + q²*(stuff) = q + q*h*(Σi) + q²*(stuff).
  -- We need: q² | (Σ x^i - q), which requires q² | q*h*(Σi).
  -- Since Σ_{i=0}^{q-1} i = q*(q-1)/2 and q is odd:
  --   q*h*Σi = q*h*q*(q-1)/2 = q²*h*(q-1)/2, which is divisible by q².
  --
  -- Strategy: show q² | (Σ x^i - q) directly.
  have key : (q : ℤ) ^ 2 ∣ ((∑ i ∈ Finset.range q, x ^ i) - ↑q) := by
    -- Show: q² | Σ(x^i - 1 - i*q*h) + q*h*Σi
    -- First part: q² | Σ(x^i - 1 - i*q*h) by summing binomial_mod_sq
    have h_binom_sum : (q : ℤ) ^ 2 ∣
        (∑ i ∈ Finset.range q, (x ^ i - 1 - ↑i * (q : ℤ) * h)) := by
      rw [hx]
      apply Finset.dvd_sum
      intro i _
      exact binomial_mod_sq (q : ℤ) h i
    -- Second part: q² | q*h*(Σ_{i=0}^{q-1} i)
    -- Σ_{i=0}^{q-1} i * 2 = q * (q-1) (by sum_range_id_mul_two)
    -- q is odd, so 2 | (q-1), so (q-1)/2 is an integer.
    -- q * h * Σi = q * h * q*(q-1)/2 = q² * h * (q-1)/2
    have h_sum_idx : (q : ℤ) ^ 2 ∣ ((q : ℤ) * h * ∑ i ∈ Finset.range q, (i : ℤ)) := by
      -- Use: 2 * Σi = q * (q-1)
      have h_gauss : (∑ i ∈ Finset.range q, (i : ℕ)) * 2 = q * (q - 1) :=
        Finset.sum_range_id_mul_two q
      -- Since q is odd, (q-1) is even, let (q-1) = 2*k
      have hq_ge_2 : 2 ≤ q := hq.two_le
      have hq_odd' : Odd q := Nat.Prime.odd_of_ne_two hq hq_odd
      have h_even : 2 ∣ (q - 1) := by
        obtain ⟨k, hk⟩ := hq_odd'
        omega
      obtain ⟨k, hk⟩ := h_even
      -- Σi = q * k (from 2*Σi = q*(q-1) = q*2k, so Σi = q*k)
      have h_sum_val : (∑ i ∈ Finset.range q, (i : ℕ)) = q * k := by
        have : (∑ i ∈ Finset.range q, (i : ℕ)) * 2 = q * (2 * k) := by rw [hk] at h_gauss; exact h_gauss
        nlinarith
      -- q * h * Σi = q * h * q * k = q² * h * k
      use h * ↑k
      rw [show (∑ i ∈ Finset.range q, (i : ℤ)) = ↑(∑ i ∈ Finset.range q, (i : ℕ)) from by push_cast; rfl]
      rw [h_sum_val]
      push_cast
      ring
    -- Combine: Σ x^i - q = Σ(x^i - 1 - i*q*h) + q*h*Σi
    -- Need to show: Σ x^i - q = Σ(x^i - 1 - i*q*h) + q*h*Σi
    have h_split : (∑ i ∈ Finset.range q, x ^ i) - ↑q =
        (∑ i ∈ Finset.range q, (x ^ i - 1 - ↑i * (q : ℤ) * h)) +
        (q : ℤ) * h * ∑ i ∈ Finset.range q, (i : ℤ) := by
      -- Factor out the q*h*Σi from Σ(i*q*h)
      have hfact : ∑ i ∈ Finset.range q, (↑i * (q : ℤ) * h) =
          (q : ℤ) * h * ∑ i ∈ Finset.range q, (i : ℤ) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
      -- Σ x^i = Σ((x^i - 1 - i*q*h) + i*q*h + 1)
      have hsplit2 : ∀ i ∈ Finset.range q,
          x ^ i - 1 = (x ^ i - 1 - ↑i * (q : ℤ) * h) + ↑i * (q : ℤ) * h := by
        intro i _; ring
      -- Σ(x^i) - q = Σ(x^i - 1) = Σ(x^i-1-i*q*h) + Σ(i*q*h)
      have hstep1 : (∑ i ∈ Finset.range q, x ^ i) - ↑q =
          ∑ i ∈ Finset.range q, (x ^ i - 1) := by
        rw [show (↑q : ℤ) = ∑ _i ∈ Finset.range q, (1 : ℤ) from by
          simp [Finset.sum_const, Finset.card_range]]
        rw [← Finset.sum_sub_distrib]
      calc (∑ i ∈ Finset.range q, x ^ i) - ↑q
          = ∑ i ∈ Finset.range q, (x ^ i - 1) := hstep1
        _ = ∑ i ∈ Finset.range q, ((x ^ i - 1 - ↑i * (q : ℤ) * h) + ↑i * (q : ℤ) * h) :=
            Finset.sum_congr rfl hsplit2
        _ = (∑ i ∈ Finset.range q, (x ^ i - 1 - ↑i * (q : ℤ) * h)) +
            ∑ i ∈ Finset.range q, (↑i * (q : ℤ) * h) :=
            Finset.sum_add_distrib
        _ = (∑ i ∈ Finset.range q, (x ^ i - 1 - ↑i * (q : ℤ) * h)) +
            (q : ℤ) * h * ∑ i ∈ Finset.range q, (i : ℤ) := by rw [hfact]
    rw [h_split]
    exact dvd_add h_binom_sum h_sum_idx
  -- Step 3: Derive both conclusions from key
  constructor
  · -- q | Σ x^i: Since Σ x^i = q + q²*stuff, and q | q and q | q².
    obtain ⟨k, hk⟩ := key
    rw [show (∑ i ∈ Finset.range q, x ^ i) = ↑q + (q : ℤ) ^ 2 * k from by linarith]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : 2 ≠ 0)) _)
  · -- q² ∤ Σ x^i: If q² | Σ x^i and q² | (Σ x^i - q), then q² | q.
    -- But q² ∤ q since q ≥ 3.
    intro h_sq_dvd
    have hq_dvd_q : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
      have := dvd_sub h_sq_dvd key
      simp at this
      exact this
    -- q² | q is impossible for q ≥ 2: |q²| > |q|
    have hq_ge_2 := hq.two_le
    have hq_pos : (0 : ℤ) < q := Int.natCast_pos.mpr (Nat.Prime.pos hq)
    have hq_sq_gt : (q : ℤ) ^ 2 > (q : ℤ) := by
      have : (q : ℤ) ≥ 2 := by exact_mod_cast hq_ge_2
      nlinarith
    exact absurd (Int.le_of_dvd hq_pos hq_dvd_q) (not_le.mpr hq_sq_gt)


end NumberTheory.Cyclotomic
