import NumberTheory.Basic
import NumberTheory.Arithmetic
import NumberTheory.Cyclotomic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Pure Multiplicative-Order Divisibility and Exact Valuations of `σ(p^k)`

General number-theoretic equivalences and exact `q`-adic valuation formulas for
`σ(p^k) = ∑_{i=0}^{k} p^i` for a prime `p`, with ZERO `IsQuasiperfect` hypotheses:
- `prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one`:
  if `q ∣ (p - 1)`, then `q ∣ σ(p^k) ↔ q ∣ (k + 1)`.
- `prime_dvd_sigma_prime_pow_iff_orderOf_dvd`:
  if `q ≠ p` and `¬ (q ∣ (p - 1))`, then `q ∣ σ(p^k) ↔ orderOf (p : ZMod q) ∣ (k + 1)`.
- `factorization_sigma_prime_pow_of_dvd_sub_one`:
  for odd prime `q ∣ (p - 1)`, `v_q(σ(p^k)) = v_q(k + 1)`.
- `factorization_sigma_prime_pow_of_orderOf_dvd`:
  for odd prime `q ≠ p`, `q ∤ (p - 1)`, and `d = orderOf (p : ZMod q) ∣ (k + 1)`,
  `v_q(σ(p^k)) = v_q(p^d - 1) + v_q(k + 1)`.
- `factorization_sigma_prime_pow_three_eq_zero_of_mod_three_eq_two`:
  if `p ≡ 2 (mod 3)` and `2 ∣ e`, then `v_3(σ(p^e)) = 0`.
-/

namespace NumberTheory.MultiplicativeOrder

open NumberTheory.Arithmetic
open NumberTheory.Cyclotomic

/-- When `q ∣ (p - 1)`, `p ≡ 1 (mod q)`, so `σ(p^k) = ∑_{i=0}^k p^i ≡ k + 1 (mod q)`,
    and therefore `q ∣ σ(p^k) ↔ q ∣ (k + 1)`. -/
@[ualbf_core_theorem]
theorem prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one
    {p q k : ℕ} (hp : p.Prime) (_hq : q.Prime) (hdvd : q ∣ p - 1) :
    q ∣ sigma (p ^ k) ↔ q ∣ k + 1 := by
  have hsigma : sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  have hp1 : (p : ZMod q) = 1 := by
    have hsub : ((p - 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (p - 1) q).mpr hdvd
    have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    conv_lhs => rw [hp_eq]
    push_cast
    rw [hsub, zero_add]
  have hcast : ((sigma (p ^ k) : ℕ) : ZMod q) = ((k + 1 : ℕ) : ZMod q) := by
    rw [hsigma]
    push_cast
    simp [hp1]
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, hcast]

/-- When `q ≠ p` and `¬ (q ∣ (p - 1))`, the geometric-sum identity
    `(p - 1) * σ(p^k) + 1 = p^(k + 1)` in `ZMod q` yields
    `q ∣ σ(p^k) ↔ orderOf (p : ZMod q) ∣ (k + 1)`. -/
@[ualbf_core_theorem]
theorem prime_dvd_sigma_prime_pow_iff_orderOf_dvd
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (_hne : q ≠ p) (hndvd : ¬ (q ∣ p - 1)) :
    q ∣ sigma (p ^ k) ↔ orderOf (p : ZMod q) ∣ k + 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hsigma : sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  have hgeom : (p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1) := by
    rw [hsigma]
    exact nat_geom_sum p (k + 1) hp.one_le
  have hgeom_z :
      ((p - 1 : ℕ) : ZMod q) * ((sigma (p ^ k) : ℕ) : ZMod q) + 1 = (p : ZMod q) ^ (k + 1) := by
    have h := congrArg (fun n : ℕ => (n : ZMod q)) hgeom
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
  have hp1_ne : ((p - 1 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff (p - 1) q).mp h0)
  rw [← ZMod.natCast_eq_zero_iff, orderOf_dvd_iff_pow_eq_one]
  constructor
  · intro h0
    rw [← hgeom_z, h0, mul_zero, zero_add]
  · intro hpow
    have hmul : ((p - 1 : ℕ) : ZMod q) * ((sigma (p ^ k) : ℕ) : ZMod q) = 0 := by
      have h1 : ((p - 1 : ℕ) : ZMod q) * ((sigma (p ^ k) : ℕ) : ZMod q) + 1 = 0 + 1 := by
        rw [hgeom_z, hpow, zero_add]
      exact add_right_cancel h1
    exact (mul_eq_zero.mp hmul).resolve_left hp1_ne

/-- Sufficient modular-power criterion for `q ∣ σ(p^k)`:
    if `q` is prime with `¬ (q ∣ (p - 1))` and `p^(k + 1) % q = 1`, then `q ∣ σ(p^k)`. -/
@[ualbf_core_theorem]
theorem prime_dvd_sigma_prime_pow_of_mod_pow_eq_one
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hndvd : ¬ (q ∣ p - 1))
    (hpow : p ^ (k + 1) % q = 1) :
    q ∣ sigma (p ^ k) := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hsigma : sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  have hgeom : (p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1) := by
    rw [hsigma]
    exact nat_geom_sum p (k + 1) hp.one_le
  have hgeom_z :
      ((p - 1 : ℕ) : ZMod q) * ((sigma (p ^ k) : ℕ) : ZMod q) + 1 = (p : ZMod q) ^ (k + 1) := by
    have h := congrArg (fun n : ℕ => (n : ZMod q)) hgeom
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using h
  have hpow_z : (p : ZMod q) ^ (k + 1) = 1 := by
    have h1 : ((p ^ (k + 1) : ℕ) : ZMod q) = ((p ^ (k + 1) % q : ℕ) : ZMod q) :=
      (ZMod.natCast_mod (p ^ (k + 1)) q).symm
    rw [hpow] at h1
    simpa [Nat.cast_pow] using h1
  have hp1_ne : ((p - 1 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff (p - 1) q).mp h0)
  have hmul : ((p - 1 : ℕ) : ZMod q) * ((sigma (p ^ k) : ℕ) : ZMod q) = 0 := by
    have h1 : ((p - 1 : ℕ) : ZMod q) * ((sigma (p ^ k) : ℕ) : ZMod q) + 1 = 0 + 1 := by
      rw [hgeom_z, hpow_z, zero_add]
    exact add_right_cancel h1
  exact (ZMod.natCast_eq_zero_iff (sigma (p ^ k)) q).mp ((mul_eq_zero.mp hmul).resolve_left hp1_ne)

/-! ### Exact Odd-Prime `q`-adic Valuations of `σ(p^k)` -/

private lemma sigma_prime_pow_pos {p k : ℕ} (hp : p.Prime) : 0 < sigma (p ^ k) := by
  have hsigma : sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  rw [hsigma]
  have h0 : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  have hle : p ^ 0 ≤ ∑ i ∈ Finset.range (k + 1), p ^ i :=
    Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) h0
  simpa using hle

private lemma mul_sigma_prime_pow_eq_pow_sub_one {p k : ℕ} (hp : p.Prime) :
    (p - 1) * sigma (p ^ k) = p ^ (k + 1) - 1 := by
  have hsigma : sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
    unfold sigma
    exact Nat.sum_divisors_prime_pow hp
  have hgeom : (p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1) := by
    rw [hsigma]
    exact nat_geom_sum p (k + 1) hp.one_le
  omega

/-- Exact Layer 1 `q`-adic valuation of `σ(p^k)` when `q ∣ (p - 1)`:
    for any odd prime `q` dividing `p - 1`, `v_q(σ(p^k)) = v_q(k + 1)`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow_of_dvd_sub_one
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq_odd : q ≠ 2) (hdvd : q ∣ p - 1) :
    (sigma (p ^ k)).factorization q = (k + 1).factorization q := by
  have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hsig_ne : sigma (p ^ k) ≠ 0 := (sigma_prime_pow_pos hp).ne'
  have hmul : ((p - 1) * sigma (p ^ k)).factorization q =
      (p - 1).factorization q + (sigma (p ^ k)).factorization q := by
    rw [Nat.factorization_mul hp1_ne hsig_ne, Finsupp.add_apply]
  rw [mul_sigma_prime_pow_eq_pow_sub_one hp] at hmul
  have hlte := lte_pow_sub_one hq hq_odd hp.one_lt (by omega : 0 < k + 1) hdvd
  omega

/-- Exact Layer 1 `q`-adic valuation of `σ(p^k)` when `q ≠ p`, `¬ (q ∣ (p - 1))`,
    and `d = orderOf (p : ZMod q)` divides `k + 1`:
    `v_q(σ(p^k)) = v_q(p^d - 1) + v_q(k + 1)`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow_of_orderOf_dvd
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq_odd : q ≠ 2)
    (hne : q ≠ p) (hndvd : ¬ (q ∣ p - 1)) (hord : orderOf (p : ZMod q) ∣ k + 1) :
    (sigma (p ^ k)).factorization q =
      (p ^ orderOf (p : ZMod q) - 1).factorization q + (k + 1).factorization q := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hsig_ne : sigma (p ^ k) ≠ 0 := (sigma_prime_pow_pos hp).ne'
  have hmul : (p ^ (k + 1) - 1).factorization q = (sigma (p ^ k)).factorization q := by
    have h1 : ((p - 1) * sigma (p ^ k)).factorization q =
        (p - 1).factorization q + (sigma (p ^ k)).factorization q := by
      rw [Nat.factorization_mul hp1_ne hsig_ne, Finsupp.add_apply]
    rw [mul_sigma_prime_pow_eq_pow_sub_one hp, Nat.factorization_eq_zero_of_not_dvd hndvd,
      zero_add] at h1
    exact h1
  set d := orderOf (p : ZMod q)
  have hp_ne_zero : (p : ZMod q) ≠ 0 := by
    intro h0
    have hqp : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp)
  have hd_dvd_q1 : d ∣ q - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one hp_ne_zero
  have hd_pos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hpos
    · rw [hd0, zero_dvd_iff] at hd_dvd_q1
      have := hq.two_le
      omega
    · exact hpos
  have hd_not_dvd_q : ¬ (q ∣ d) := by
    intro hqd
    have hle : d ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hd_dvd_q1
    have hqle : q ≤ d := Nat.le_of_dvd hd_pos hqd
    omega
  obtain ⟨m, hm⟩ := hord
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hm
    · exact hpos
  have hpd_gt1 : 1 < p ^ d := one_lt_pow₀ hp.one_lt hd_pos.ne'
  have hq_dvd_pd : q ∣ p ^ d - 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hpow1 : (p : ZMod q) ^ d = 1 := pow_orderOf_eq_one (p : ZMod q)
    have hcast : ((p ^ d - 1 : ℕ) : ZMod q) = ((p ^ d : ℕ) : ZMod q) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p ^ d), Nat.cast_one]
    rw [hcast, Nat.cast_pow, hpow1, sub_self]
  have hlte := lte_pow_sub_one hq hq_odd hpd_gt1 hm_pos hq_dvd_pd
  have hpow_eq : (p ^ d) ^ m = p ^ (k + 1) := by
    rw [← pow_mul, ← hm]
  rw [hpow_eq] at hlte
  have hm_val : (k + 1).factorization q = m.factorization q := by
    rw [hm, Nat.factorization_mul hd_pos.ne' hm_pos.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hd_not_dvd_q, zero_add]
  rw [← hmul, hlte, hm_val]

/-- When `q ≠ p`, `¬ (q ∣ (p - 1))`, and `orderOf (p : ZMod q) ∤ (k + 1)`,
    `v_q(σ(p^k)) = 0`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow_eq_zero_of_not_orderOf_dvd
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1)) (hnord : ¬ (orderOf (p : ZMod q) ∣ k + 1)) :
    (sigma (p ^ k)).factorization q = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp hq hne hndvd]
  exact hnord

/-- Unified Layer 1 `q`-adic valuation formula for `σ(p^k)` when `q` is an odd prime
    with `q ≠ p` and `¬ (q ∣ (p - 1))`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow_of_not_dvd_sub_one
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq_odd : q ≠ 2)
    (hne : q ≠ p) (hndvd : ¬ (q ∣ p - 1)) :
    (sigma (p ^ k)).factorization q =
      if orderOf (p : ZMod q) ∣ k + 1 then
        (p ^ orderOf (p : ZMod q) - 1).factorization q + (k + 1).factorization q
      else 0 := by
  by_cases hord : orderOf (p : ZMod q) ∣ k + 1
  · simp only [hord, ↓reduceIte]
    exact factorization_sigma_prime_pow_of_orderOf_dvd hp hq hq_odd hne hndvd hord
  · simp only [hord, ↓reduceIte]
    exact factorization_sigma_prime_pow_eq_zero_of_not_orderOf_dvd hp hq hne hndvd hord

/-- For any prime `p` and exponent `k`, `p ∤ σ(p^k)`, so `v_p(σ(p^k)) = 0`. -/
theorem factorization_sigma_prime_pow_self {p k : ℕ} (hp : p.Prime) :
    (sigma (p ^ k)).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro hdvd
  have hgeom : (p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1) := by
    have hsigma : sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
      unfold sigma
      exact Nat.sum_divisors_prime_pow hp
    rw [hsigma]
    exact nat_geom_sum p (k + 1) hp.one_le
  have h1 : p ∣ (p - 1) * sigma (p ^ k) := dvd_mul_of_dvd_right hdvd (p - 1)
  have h2 : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
  rw [← hgeom] at h2
  have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.not_dvd_one h3

/-! ### Exact 2-adic Valuation of `σ(p^k)` -/

/-- Exact 2-adic valuation of `σ(2^k)`: since `σ(2^k) = 2^{k+1} - 1` is odd, `v_2(σ(2^k)) = 0`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_two_pow {k : ℕ} :
    (sigma (2 ^ k)).factorization 2 = 0 :=
  factorization_sigma_prime_pow_self Nat.prime_two

/-- Exact 2-adic valuation of `σ(p^k)` for any odd prime `p`:
    - if `k + 1` is even (i.e. `k` is odd), `v_2(σ(p^k)) = v_2(p + 1) + v_2(k + 1) - 1`;
    - if `k + 1` is odd (i.e. `k` is even), `v_2(σ(p^k)) = 0`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow_two_of_odd
    {p k : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) :
    (sigma (p ^ k)).factorization 2 =
      if Even (k + 1) then
        (p + 1).factorization 2 + (k + 1).factorization 2 - 1
      else 0 := by
  have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
  have hsig_ne : sigma (p ^ k) ≠ 0 := (sigma_prime_pow_pos hp).ne'
  have hmul : (p ^ (k + 1) - 1).factorization 2 =
      (p - 1).factorization 2 + (sigma (p ^ k)).factorization 2 := by
    rw [← mul_sigma_prime_pow_eq_pow_sub_one hp, Nat.factorization_mul hp1_ne hsig_ne,
      Finsupp.add_apply]
  have hlte := lte_pow_sub_one_two hp.one_lt (hp.odd_of_ne_two hp_odd) (by omega : 0 < k + 1)
  by_cases heven : Even (k + 1)
  · simp only [heven, ↓reduceIte] at hlte ⊢
    have h2dvd : 2 ∣ k + 1 := by obtain ⟨m, hm⟩ := heven; omega
    have hk_ge1 : 1 ≤ (k + 1).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)).mp (by simpa using h2dvd)
    omega
  · simp only [heven, ↓reduceIte] at hlte ⊢
    omega

/-- Unified Layer 1 2-adic valuation formula for `σ(p^k)` for every prime `p`:
    - `v_2(σ(2^k)) = 0`;
    - for odd prime `p`, `v_2(σ(p^k)) = v_2(p + 1) + v_2(k + 1) - 1` when `Even (k + 1)`
      and `0` otherwise. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow_two {p k : ℕ} (hp : p.Prime) :
    (sigma (p ^ k)).factorization 2 =
      if p = 2 then 0
      else if Even (k + 1) then
        (p + 1).factorization 2 + (k + 1).factorization 2 - 1
      else 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    simp only [↓reduceIte]
    exact factorization_sigma_two_pow
  · simp only [hp2, ↓reduceIte]
    exact factorization_sigma_prime_pow_two_of_odd hp hp2

/-- For any prime `p ≡ 2 (mod 3)` and even exponent `e`, `v_3(σ(p^e)) = 0`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow_three_eq_zero_of_mod_three_eq_two
    {p e : ℕ} (hp : p.Prime) (hmod : p % 3 = 2) (heven : 2 ∣ e) :
    (sigma (p ^ e)).factorization 3 = 0 := by
  have hne : (3 : ℕ) ≠ p := by omega
  have hndvd : ¬ (3 ∣ p - 1) := by omega
  have hp_cast : (p : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod, hmod]
    rfl
  have hord : orderOf (p : ZMod 3) = 2 := by
    rw [hp_cast]
    exact orderOf_eq_prime (by decide) (by decide)
  have hnord : ¬ (orderOf (p : ZMod 3) ∣ e + 1) := by
    rw [hord]
    obtain ⟨k, rfl⟩ := heven
    omega
  exact factorization_sigma_prime_pow_eq_zero_of_not_orderOf_dvd
    hp Nat.prime_three hne hndvd hnord

end NumberTheory.MultiplicativeOrder
