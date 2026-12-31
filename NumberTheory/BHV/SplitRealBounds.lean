import NumberTheory.BHV.SplitReal

/-!
# Generalized Two-Base Zsigmondy & Split-Real BHV Tail Bounds

Exports general fixed-support and bounded-primes tail bounds for ALL coprime bases `1 ≤ b < a`
(including Mersenne pairs `a = b + 1`) and ALL indices `3 ≤ n` (odd or even) with
`(a, b, n) ≠ (2, 1, 6)`, backed directly by `zsigmondy_two_base`.

ZERO `IsQuasiperfect` hypotheses.
-/

namespace NumberTheory.BHV

/-- Generalized split-real primitive-divisor theorem for ALL coprime `1 ≤ b < a` and `3 ≤ n`
    with `(a, b, n) ≠ (2, 1, 6)` (covering even indices and Mersenne pairs `a = b + 1`). -/
@[ualbf_core_theorem]
theorem bhv_split_real_primitive_divisor_general {a b n : ℕ}
    (hb : 1 ≤ b) (hab : b < a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n)
    (hne : ¬ (a = 2 ∧ b = 1 ∧ n = 6)) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor (a + b) (a * b) n q ∧ q % n = 1 :=
  zsigmondy_two_base hb hab hcop hn hne

/-- Generalized fixed-support bound for ALL coprime `1 ≤ b < a` and `3 ≤ n` with
    `(a, b, n) ≠ (2, 1, 6)`: if every prime factor of `U_n(a + b, a * b)` lies in `S`,
    then `S` contains a primitive prime divisor `q ≡ 1 (mod n)` with `n < q`. -/
@[ualbf_core_theorem]
theorem zsigmondy_two_base_fixed_support_bound {a b n : ℕ} {S : Finset ℕ}
    (hb : 1 ≤ b) (hab : b < a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n)
    (hne : ¬ (a = 2 ∧ b = 1 ∧ n = 6))
    (hsupp : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU (a + b) (a * b) n → q ∈ S) :
    ∃ q ∈ S, IsPrimitivePrimeDivisor (a + b) (a * b) n q ∧ q % n = 1 ∧ n < q := by
  obtain ⟨q, hprim, hmod⟩ := zsigmondy_two_base hb hab hcop hn hne
  exact ⟨q, hsupp q hprim.1 hprim.2.1, hprim, hmod, lt_of_prime_mod_eq_one hprim.1 hmod⟩

/-- Alias of `zsigmondy_two_base_fixed_support_bound` in the `bhv_split_real_*` family. -/
@[ualbf_core_theorem]
theorem bhv_split_real_fixed_support_bound_general {a b n : ℕ} {S : Finset ℕ}
    (hb : 1 ≤ b) (hab : b < a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n)
    (hne : ¬ (a = 2 ∧ b = 1 ∧ n = 6))
    (hsupp : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU (a + b) (a * b) n → q ∈ S) :
    ∃ q ∈ S, IsPrimitivePrimeDivisor (a + b) (a * b) n q ∧ q % n = 1 ∧ n < q :=
  zsigmondy_two_base_fixed_support_bound hb hab hcop hn hne hsupp

/-- Generalized bounded-primes tail bound for ALL coprime `1 ≤ b < a` and `3 ≤ n` with
    `(a, b, n) ≠ (2, 1, 6)`: if every prime factor of `U_n(a + b, a * b)` is `≤ B`,
    then `n < B`. -/
@[ualbf_core_theorem]
theorem zsigmondy_two_base_bounded_primes_tail_bound {a b n B : ℕ}
    (hb : 1 ≤ b) (hab : b < a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n)
    (hne : ¬ (a = 2 ∧ b = 1 ∧ n = 6))
    (hbound : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU (a + b) (a * b) n → q ≤ B) :
    n < B := by
  obtain ⟨q, hprim, hmod⟩ := zsigmondy_two_base hb hab hcop hn hne
  exact lt_of_lt_of_le (lt_of_prime_mod_eq_one hprim.1 hmod) (hbound q hprim.1 hprim.2.1)

/-- Alias of `zsigmondy_two_base_bounded_primes_tail_bound` in the `bhv_split_real_*` family. -/
@[ualbf_core_theorem]
theorem bhv_split_real_bounded_primes_tail_bound_general {a b n B : ℕ}
    (hb : 1 ≤ b) (hab : b < a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n)
    (hne : ¬ (a = 2 ∧ b = 1 ∧ n = 6))
    (hbound : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU (a + b) (a * b) n → q ≤ B) :
    n < B :=
  zsigmondy_two_base_bounded_primes_tail_bound hb hab hcop hn hne hbound

/-- Mersenne-pair fixed-support bound (`a = b + 1`, `b ≥ 1`, `n ≥ 3`, `(b, n) ≠ (1, 6)`). -/
@[ualbf_core_theorem]
theorem zsigmondy_mersenne_fixed_support_bound {b n : ℕ} {S : Finset ℕ}
    (hb : 1 ≤ b) (hn : 3 ≤ n) (hne : ¬ (b = 1 ∧ n = 6))
    (hsupp : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU ((b + 1 : ℕ) + b) ((b + 1 : ℕ) * b) n → q ∈ S) :
    ∃ q ∈ S, IsPrimitivePrimeDivisor ((b + 1 : ℕ) + b) ((b + 1 : ℕ) * b) n q ∧ q % n = 1 ∧ n < q :=
  zsigmondy_two_base_fixed_support_bound (a := b + 1) hb (by omega) (by simp) hn
    (fun ⟨_, hb1, hn6⟩ => hne ⟨hb1, hn6⟩) hsupp

/-- Mersenne-pair bounded-primes tail bound (`a = b + 1`, `b ≥ 1`, `n ≥ 3`, `(b, n) ≠ (1, 6)`). -/
@[ualbf_core_theorem]
theorem zsigmondy_mersenne_bounded_primes_tail_bound {b n B : ℕ}
    (hb : 1 ≤ b) (hn : 3 ≤ n) (hne : ¬ (b = 1 ∧ n = 6))
    (hbound : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU ((b + 1 : ℕ) + b) ((b + 1 : ℕ) * b) n → q ≤ B) :
    n < B :=
  zsigmondy_two_base_bounded_primes_tail_bound (a := b + 1) hb (by omega) (by simp) hn
    (fun ⟨_, hb1, hn6⟩ => hne ⟨hb1, hn6⟩) hbound

end NumberTheory.BHV
