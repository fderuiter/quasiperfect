import NumberTheory.Cyclotomic.Basic

/-!
# Primitivity of Cyclotomic Prime Divisors & GCD Structure
-/

namespace NumberTheory.Cyclotomic

open NumberTheory.Arithmetic
open Finset Nat Polynomial

/-! ### Primitivity of Cyclotomic Prime Divisors

If `q | Φ_n(p)` and `q ∤ n`, then `q` is a primitive prime divisor of `p^n - 1`.
The proof uses `isRoot_cyclotomic_iff` to show `(p : ZMod q)` is a primitive
`n`-th root of unity, which blocks `q | p^k - 1` for `0 < k < n`.
-/

/--
  Ring hom compatibility for cyclotomic evaluation.

  For the ring hom `Int.castRingHom (ZMod q)`, casting `eval a f` over ℤ
  equals evaluating the mapped polynomial at the cast of `a`.
-/
lemma int_cast_eval_eq_eval_map_cast (q : ℕ) (a : ℤ) (f : ℤ[X]) :
    ((eval a f : ℤ) : ZMod q) =
    eval ((a : ℤ) : ZMod q) (Polynomial.map (Int.castRingHom (ZMod q)) f) := by
  rw [Polynomial.eval_map]
  induction f using Polynomial.induction_on' with
  | add _ _ hp hq =>
    simp only [Polynomial.eval₂_add, Polynomial.eval_add, Int.cast_add, hp, hq]
  | monomial _ _ =>
    simp only [Polynomial.eval₂_monomial, Polynomial.eval_monomial,
               Int.cast_mul, Int.cast_pow, mul_comm]
    congr 1

/--
  Reduction to ZMod: divisibility implies root.

  If `q | |Φ_n(p)|` as natural numbers, then `(p : ZMod q)` is a root
  of `cyclotomic n (ZMod q)`.
-/
lemma eval_cyclotomic_zmod_eq_zero (p n q : ℕ)
    (hq_prime : q.Prime)
    (hq_dvd_phi : q ∣ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs) :
    eval ((p : ℕ) : ZMod q) (cyclotomic n (ZMod q)) = 0 := by
  haveI : Fact q.Prime := ⟨hq_prime⟩
  -- Step 1: q | natAbs(x) → (q : ℤ) | x → (x : ZMod q) = 0
  have h_zmod_zero : ((eval (↑p : ℤ) (cyclotomic n ℤ) : ℤ) : ZMod q) = 0 := by
    have h_int_dvd : (↑q : ℤ) ∣ eval (↑p : ℤ) (cyclotomic n ℤ) :=
      Int.dvd_natAbs.mp (by exact_mod_cast hq_dvd_phi)
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h_int_dvd
  -- Step 2: cast(eval a p) = eval (cast a) (map cast p) = eval (↑p) (Φ_n (ZMod q))
  rw [int_cast_eval_eq_eval_map_cast, Polynomial.map_cyclotomic] at h_zmod_zero
  -- Step 3: (↑p : ℤ) : ZMod q = (p : ℕ) : ZMod q
  simp only [Int.cast_natCast] at h_zmod_zero
  exact h_zmod_zero

/--
  From root to primitive root.

  If `(p : ZMod q)` is a root of `cyclotomic n (ZMod q)` and `q ∤ n`,
  then `IsPrimitiveRoot (↑p : ZMod q) n`.
-/
lemma isPrimitiveRoot_of_dvd_cyclotomic (p n q : ℕ)
    (_hp : p.Prime) (_hn : 1 < n)
    (hq_prime : q.Prime)
    (hq_dvd_phi : q ∣ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs)
    (hq_ndvd_n : ¬(q ∣ n)) :
    IsPrimitiveRoot ((p : ℕ) : ZMod q) n := by
  haveI : Fact q.Prime := ⟨hq_prime⟩
  -- Step 1: (↑p : ZMod q) is a root of cyclotomic n (ZMod q)
  have h_root : IsRoot (cyclotomic n (ZMod q)) ((p : ℕ) : ZMod q) :=
    eval_cyclotomic_zmod_eq_zero p n q hq_prime hq_dvd_phi
  -- Step 2: NeZero (n : ZMod q) from q ∤ n
  have h_ne : (n : ZMod q) ≠ 0 := by
    intro h_eq
    apply hq_ndvd_n
    exact (ZMod.natCast_eq_zero_iff _ _).mp h_eq
  haveI : NeZero ((n : ℕ) : ZMod q) := ⟨h_ne⟩
  -- Step 3: Apply isRoot_cyclotomic_iff
  exact (isRoot_cyclotomic_iff).mp h_root

/--
  Primitive root blocks divisibility.

  If `(p : ZMod q)` is a primitive `n`-th root of unity, then for
  any `0 < k < n`, `q ∤ p^k - 1`.

  *Proof:* If `q | p^k - 1` then `(p : ZMod q)^k = 1`. By
  `IsPrimitiveRoot`, `n | k`. But `0 < k < n` contradicts `n ≤ k`.
-/
lemma not_dvd_pow_sub_one_of_primitiveRoot (p n q k : ℕ)
    (hp : p.Prime)
    (hq_prime : q.Prime)
    (hprim : IsPrimitiveRoot ((p : ℕ) : ZMod q) n)
    (hk_pos : 0 < k) (hk_lt : k < n) :
    ¬(q ∣ p ^ k - 1) := by
  haveI : Fact q.Prime := ⟨hq_prime⟩
  intro hq_dvd_k
  -- Cast q | p^k - 1 to (p : ZMod q)^k = 1
  have h_le : 1 ≤ p ^ k := Nat.one_le_pow _ p hp.one_lt.le
  have h_cast_zero : ((p ^ k - 1 : ℕ) : ZMod q) = 0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_k
  have h_sub : ((p ^ k - 1 : ℕ) : ZMod q) =
      ((p ^ k : ℕ) : ZMod q) - ((1 : ℕ) : ZMod q) := Nat.cast_sub h_le
  rw [h_sub] at h_cast_zero
  push_cast at h_cast_zero
  have h_pow_one : ((p : ℕ) : ZMod q) ^ k = 1 := sub_eq_zero.mp h_cast_zero
  -- IsPrimitiveRoot gives orderOf = n, so n | k follows from orderOf_dvd_of_pow_eq_one
  have h_ord : orderOf ((p : ℕ) : ZMod q) = n := hprim.eq_orderOf.symm
  have h_ord_dvd : orderOf ((p : ℕ) : ZMod q) ∣ k := orderOf_dvd_of_pow_eq_one h_pow_one
  rw [h_ord] at h_ord_dvd
  -- But 0 < k < n contradicts n | k
  have : n ≤ k := Nat.le_of_dvd hk_pos h_ord_dvd
  omega

/--
  Primes dividing Φ_n(a) that do not divide n are primitive.
  Assembled from the ZMod reduction, primitive root, and blocking lemmas.
-/
lemma prime_dvd_cyclotomic_is_primitive (p n q : ℕ)
    (hp : p.Prime) (hn : 3 ≤ n)
    (hq_prime : q.Prime)
    (hq_dvd_phi : q ∣ (eval (p : ℤ) (cyclotomic n ℤ)).natAbs)
    (hq_ndvd_n : ¬(q ∣ n)) :
    q ∣ p ^ n - 1 ∧ ∀ k, 0 < k → k < n → ¬(q ∣ p ^ k - 1) := by
  constructor
  · -- Part 1: q | p^n - 1 via Φ_n(p) | p^n - 1 and transitivity
    exact dvd_trans hq_dvd_phi (cyclotomic_eval_dvd_pow_sub_one p n hp (by omega))
  · -- Part 2: ∀ k, 0 < k → k < n → ¬(q | p^k - 1)
    -- Obtain IsPrimitiveRoot via ZMod reduction + root-to-primitive-root
    have hprim := isPrimitiveRoot_of_dvd_cyclotomic p n q hp (by omega : 1 < n)
      hq_prime hq_dvd_phi hq_ndvd_n
    -- Apply the blocking lemma for each k
    exact fun k hk_pos hk_lt =>
      not_dvd_pow_sub_one_of_primitiveRoot p n q k hp hq_prime hprim hk_pos hk_lt

/--
  GCD of cyclotomic evaluations divides the index.

  For distinct divisors `d₁ | n` and `d₂ | n` with `d₁ ≠ d₂`, any prime
  `q` dividing both `Φ_{d₁}(p)` and `Φ_{d₂}(p)` must divide `n`.

  *Proof:* If `q ∤ d₁` and `q ∤ d₂`, then `(p : ZMod q)` is a primitive
  `d₁`-th and `d₂`-th root, forcing `d₁ = d₂` (both equal `orderOf p`),
  contradicting `d₁ ≠ d₂`.
-/
lemma cyclotomic_eval_gcd_dvd_index (p n d₁ d₂ : ℕ)
    (_hp : p.Prime)
    (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (hd_ne : d₁ ≠ d₂)
    (q : ℕ) (hq_prime : q.Prime)
    (hq₁ : q ∣ (eval (p : ℤ) (cyclotomic d₁ ℤ)).natAbs)
    (hq₂ : q ∣ (eval (p : ℤ) (cyclotomic d₂ ℤ)).natAbs) :
    q ∣ n := by
  -- Strategy: show q | d₁ or q | d₂ by contradiction using multiplicative orders.
  -- If q ∤ d₁ and q ∤ d₂, then (p : ZMod q) is a primitive d₁-th AND d₂-th root,
  -- so d₁ = d₂ (both equal orderOf (p : ZMod q)), contradicting hd_ne.
  haveI : Fact q.Prime := ⟨hq_prime⟩
  -- First handle degenerate cases: d₁ = 0 or d₂ = 0.
  -- cyclotomic 0 ℤ = 1 so eval p (cyclotomic 0 ℤ) = 1, and q ∤ 1.
  have hd₁_pos : 0 < d₁ := by
    by_contra h
    push Not at h
    interval_cases d₁
    simp [Polynomial.cyclotomic_zero, Polynomial.eval_one] at hq₁
    -- hq₁ : q = 1, contradicts q.Prime
    exact absurd hq₁ (by have := hq_prime.two_le; omega)
  have hd₂_pos : 0 < d₂ := by
    by_contra h
    push Not at h
    interval_cases d₂
    simp [Polynomial.cyclotomic_zero, Polynomial.eval_one] at hq₂
    -- hq₂ : q = 1, contradicts q.Prime
    exact absurd hq₂ (by have := hq_prime.two_le; omega)
  -- Main argument: q must divide d₁ or d₂.
  suffices h : q ∣ d₁ ∨ q ∣ d₂ by
    rcases h with hqd₁ | hqd₂
    · exact dvd_trans hqd₁ hd₁
    · exact dvd_trans hqd₂ hd₂
  -- Prove by contradiction: assume q ∤ d₁ ∧ q ∤ d₂
  by_contra h_neither
  push Not at h_neither
  obtain ⟨hq_nd₁, hq_nd₂⟩ := h_neither
  -- (p : ZMod q) is a root of cyclotomic d₁ (ZMod q) and cyclotomic d₂ (ZMod q)
  have hroot₁ : IsRoot (cyclotomic d₁ (ZMod q)) ((p : ℕ) : ZMod q) :=
    eval_cyclotomic_zmod_eq_zero p d₁ q hq_prime hq₁
  have hroot₂ : IsRoot (cyclotomic d₂ (ZMod q)) ((p : ℕ) : ZMod q) :=
    eval_cyclotomic_zmod_eq_zero p d₂ q hq_prime hq₂
  -- Since q ∤ d₁, we have NeZero (d₁ : ZMod q)
  have hne₁ : (d₁ : ZMod q) ≠ 0 := by
    intro h; exact hq_nd₁ (by
      exact (ZMod.natCast_eq_zero_iff _ _).mp h)
  haveI : NeZero (d₁ : ZMod q) := ⟨hne₁⟩
  -- Since q ∤ d₂, we have NeZero (d₂ : ZMod q)
  have hne₂ : (d₂ : ZMod q) ≠ 0 := by
    intro h; exact hq_nd₂ (by
      exact (ZMod.natCast_eq_zero_iff _ _).mp h)
  haveI : NeZero (d₂ : ZMod q) := ⟨hne₂⟩
  -- By isRoot_cyclotomic_iff, (p : ZMod q) is a primitive d₁-th and d₂-th root
  have hprim₁ : IsPrimitiveRoot ((p : ℕ) : ZMod q) d₁ :=
    isRoot_cyclotomic_iff.mp hroot₁
  have hprim₂ : IsPrimitiveRoot ((p : ℕ) : ZMod q) d₂ :=
    isRoot_cyclotomic_iff.mp hroot₂
  -- IsPrimitiveRoot gives orderOf = d₁ and orderOf = d₂
  have hord₁ : orderOf ((p : ℕ) : ZMod q) = d₁ := hprim₁.eq_orderOf.symm
  have hord₂ : orderOf ((p : ℕ) : ZMod q) = d₂ := hprim₂.eq_orderOf.symm
  -- Therefore d₁ = d₂, contradicting hd_ne
  exact hd_ne (hord₁.symm.trans hord₂)


end NumberTheory.Cyclotomic
