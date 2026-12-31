import NumberTheory.Basic
import NumberTheory.Arithmetic
import NumberTheory.Cyclotomic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# Pure Multiplicative-Order Divisibility and Exact Valuations of `geomSum` and `σ(p^k)`

General number-theoretic equivalences and exact `q`-adic valuation formulas for
`geomSum x n = ∑_{i=0}^{n-1} x^i` (`x ≥ 2`, `n ≥ 1`) and `σ(p^k) = geomSum p (k + 1)`
for any primes `p` and `q`, with ZERO `IsQuasiperfect` hypotheses:
- `prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one`:
  if `q ∣ (p - 1)`, then `q ∣ σ(p^k) ↔ q ∣ (k + 1)`.
- `prime_dvd_sigma_prime_pow_iff_orderOf_dvd`:
  if `q.Prime` and `¬ (q ∣ (p - 1))`, then `q ∣ σ(p^k) ↔ orderOf (p : ZMod q) ∣ (k + 1)`.
- `factorization_geomSum`:
  unified exact `q`-adic valuation of `geomSum x n` for arbitrary integer base `x ≥ 2`,
  length `n ≥ 1`, and prime `q`.
- `factorization_sigma_prime_pow`:
  unified exact `q`-adic valuation of `σ(p^k)` covering all primes `p` and `q` in one theorem.
- Specialized corollaries `factorization_sigma_prime_pow_of_dvd_sub_one`,
  `factorization_sigma_prime_pow_of_orderOf_dvd`,
  `factorization_sigma_prime_pow_of_not_dvd_sub_one`, `factorization_sigma_prime_pow_self`,
  `factorization_sigma_prime_pow_two`, and
  `factorization_sigma_prime_pow_three_eq_zero_of_mod_three_eq_two`.
-/

namespace NumberTheory.MultiplicativeOrder

open NumberTheory.Arithmetic
open NumberTheory.Cyclotomic

/-- When `q ∣ (p - 1)`, `p ≡ 1 (mod q)`, so `σ(p^k) = ∑_{i=0}^k p^i ≡ k + 1 (mod q)`,
    and therefore `q ∣ σ(p^k) ↔ q ∣ (k + 1)` for any modulus `q`. -/
@[ualbf_core_theorem]
theorem prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one
    {p q k : ℕ} (hp : p.Prime) (hdvd : q ∣ p - 1) :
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

/-- When `q` is prime and `¬ (q ∣ (p - 1))`, the geometric-sum identity
    `(p - 1) * σ(p^k) + 1 = p^(k + 1)` in `ZMod q` yields
    `q ∣ σ(p^k) ↔ orderOf (p : ZMod q) ∣ (k + 1)`. -/
@[ualbf_core_theorem]
theorem prime_dvd_sigma_prime_pow_iff_orderOf_dvd
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hndvd : ¬ (q ∣ p - 1)) :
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
  rw [prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp hq hndvd, orderOf_dvd_iff_pow_eq_one]
  have h1 : ((p ^ (k + 1) : ℕ) : ZMod q) = ((p ^ (k + 1) % q : ℕ) : ZMod q) :=
    (ZMod.natCast_mod (p ^ (k + 1)) q).symm
  rw [hpow] at h1
  simpa [Nat.cast_pow] using h1

/-! ### General-Base `geomSum` and Unified `σ(p^k)` Exact `q`-adic Valuations -/

/-- **General-base exact `q`-adic valuation of geometric sums**:
    for any integer base `x ≥ 2`, length `n ≥ 1`, and prime `q`:
    - if `q ∣ x`, `v_q(geomSum x n) = 0`;
    - if `q = 2` and `2 ∤ x`, `v_2(geomSum x n) = v_2(x + 1) + v_2(n) - 1` when `Even n`, else `0`;
    - if `q` is an odd prime with `q ∣ x - 1`, `v_q(geomSum x n) = v_q(n)`;
    - if `q` is an odd prime with `q ∤ x` and `q ∤ x - 1`,
      `v_q(geomSum x n) = v_q(x^d - 1) + v_q(n)` when `d = orderOf (x : ZMod q) ∣ n`, else `0`. -/
@[ualbf_core_theorem]
theorem factorization_geomSum {x n q : ℕ}
    (hx : 2 ≤ x) (hn : 1 ≤ n) (hq : q.Prime) :
    (geomSum x n).factorization q =
      if q ∣ x then 0
      else if q = 2 then
        if Even n then (x + 1).factorization 2 + n.factorization 2 - 1 else 0
      else if q ∣ x - 1 then
        n.factorization q
      else if orderOf (x : ZMod q) ∣ n then
        (x ^ orderOf (x : ZMod q) - 1).factorization q + n.factorization q
      else 0 := by
  have hx1_ne : x - 1 ≠ 0 := by omega
  have hgs_ne : geomSum x n ≠ 0 := (geomSum_pos hn).ne'
  have hmul : (x ^ n - 1).factorization q =
      (x - 1).factorization q + (geomSum x n).factorization q := by
    rw [← geomSum_mul_sub_one (by omega : 1 ≤ x) n, Nat.factorization_mul hx1_ne hgs_ne,
      Finsupp.add_apply]
  by_cases hqx : q ∣ x
  · simp only [hqx, ↓reduceIte]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hqg
    have hgeom : (x - 1) * geomSum x n + 1 = x ^ n := nat_geom_sum x n (by omega)
    have h1 : q ∣ (x - 1) * geomSum x n := dvd_mul_of_dvd_right hqg (x - 1)
    have h2 : q ∣ x ^ n := dvd_pow hqx (by omega)
    rw [← hgeom] at h2
    exact hq.not_dvd_one ((Nat.dvd_add_right h1).mp h2)
  · simp only [hqx, ↓reduceIte]
    by_cases hq2 : q = 2
    · subst hq2
      simp only [↓reduceIte]
      have hx_odd : Odd x := Nat.not_even_iff_odd.mp (fun ⟨m, hm⟩ => hqx ⟨m, by omega⟩)
      have hlte := lte_pow_sub_one_two (by omega : 1 < x) hx_odd (by omega : 0 < n)
      by_cases heven : Even n
      · simp only [heven, ↓reduceIte] at hlte ⊢
        have h2n : 2 ∣ n := by obtain ⟨m, hm⟩ := heven; omega
        have hn_ge1 : 1 ≤ n.factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h2n)
        omega
      · simp only [heven, ↓reduceIte] at hlte ⊢
        omega
    · simp only [hq2, ↓reduceIte]
      by_cases hdvd : q ∣ x - 1
      · simp only [hdvd, ↓reduceIte]
        have hlte := lte_pow_sub_one hq hq2 (by omega : 1 < x) (by omega : 0 < n) hdvd
        omega
      · simp only [hdvd, ↓reduceIte]
        haveI : Fact q.Prime := ⟨hq⟩
        have hmul0 : (x ^ n - 1).factorization q = (geomSum x n).factorization q := by
          rw [hmul, Nat.factorization_eq_zero_of_not_dvd hdvd, zero_add]
        set d := orderOf (x : ZMod q)
        by_cases hord : d ∣ n
        · simp only [hord, ↓reduceIte]
          have hx_ne0 : (x : ZMod q) ≠ 0 := by
            intro h0
            exact hqx ((ZMod.natCast_eq_zero_iff x q).mp h0)
          have hd_dvd_q1 : d ∣ q - 1 := by
            rw [orderOf_dvd_iff_pow_eq_one]
            exact ZMod.pow_card_sub_one_eq_one hx_ne0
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
            · simp at hm; omega
            · exact hpos
          have hxd_gt1 : 1 < x ^ d := one_lt_pow₀ (by omega : 1 < x) hd_pos.ne'
          have hq_dvd_xd : q ∣ x ^ d - 1 := by
            rw [← ZMod.natCast_eq_zero_iff]
            have hpow1 : (x : ZMod q) ^ d = 1 := pow_orderOf_eq_one (x : ZMod q)
            have hcast : ((x ^ d - 1 : ℕ) : ZMod q) = ((x ^ d : ℕ) : ZMod q) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ x ^ d), Nat.cast_one]
            rw [hcast, Nat.cast_pow, hpow1, sub_self]
          have hlte := lte_pow_sub_one hq hq2 hxd_gt1 hm_pos hq_dvd_xd
          have hpow_eq : (x ^ d) ^ m = x ^ n := by rw [← pow_mul, ← hm]
          rw [hpow_eq] at hlte
          have hm_val : n.factorization q = m.factorization q := by
            rw [hm, Nat.factorization_mul hd_pos.ne' hm_pos.ne', Finsupp.add_apply,
              Nat.factorization_eq_zero_of_not_dvd hd_not_dvd_q, zero_add]
          rw [← hmul0, hlte, hm_val]
        · simp only [hord, ↓reduceIte]
          rw [← hmul0]
          apply Nat.factorization_eq_zero_of_not_dvd
          intro hq_xn
          apply hord
          rw [orderOf_dvd_iff_pow_eq_one]
          have hcast : ((x ^ n - 1 : ℕ) : ZMod q) = 0 :=
            (ZMod.natCast_eq_zero_iff (x ^ n - 1) q).mpr hq_xn
          have h1le : 1 ≤ x ^ n := Nat.one_le_pow n x (by omega)
          rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one] at hcast
          exact sub_eq_zero.mp hcast

/-- **Unified Layer 1 exact `q`-adic valuation of `σ(p^k)` for all primes `p` and `q`**:
    derived directly from `factorization_geomSum` via `σ(p^k) = geomSum p (k + 1)`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (sigma (p ^ k)).factorization q =
      if q = p then 0
      else if q = 2 then
        if Even (k + 1) then (p + 1).factorization 2 + (k + 1).factorization 2 - 1 else 0
      else if q ∣ p - 1 then
        (k + 1).factorization q
      else if orderOf (p : ZMod q) ∣ k + 1 then
        (p ^ orderOf (p : ZMod q) - 1).factorization q + (k + 1).factorization q
      else 0 := by
  rw [sigma_prime_pow_eq_geomSum_succ hp,
    factorization_geomSum hp.two_le (Nat.succ_pos k) hq]
  simp only [Nat.prime_dvd_prime_iff_eq hq hp]

/-! ### Specialized Corollaries for `σ(p^k)` -/

/-- Exact Layer 1 `q`-adic valuation of `σ(p^k)` when `q ∣ (p - 1)`:
    for any odd prime `q` dividing `p - 1`, `v_q(σ(p^k)) = v_q(k + 1)`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow_of_dvd_sub_one
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq_odd : q ≠ 2) (hdvd : q ∣ p - 1) :
    (sigma (p ^ k)).factorization q = (k + 1).factorization q := by
  have hne : q ≠ p := by
    rintro rfl
    have h1 : q ∣ 1 := by
      have hsub : q ∣ q - 1 := hdvd
      have hq_eq : q = (q - 1) + 1 := (Nat.sub_add_cancel hq.one_le).symm
      exact (Nat.dvd_add_right hsub).mp (hq_eq ▸ dvd_refl q)
    exact hq.not_dvd_one h1
  rw [factorization_sigma_prime_pow hp hq]
  simp only [hne, hq_odd, hdvd, ↓reduceIte]

/-- Exact Layer 1 `q`-adic valuation of `σ(p^k)` when `q ≠ p`, `¬ (q ∣ (p - 1))`,
    and `d = orderOf (p : ZMod q)` divides `k + 1`:
    `v_q(σ(p^k)) = v_q(p^d - 1) + v_q(k + 1)`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow_of_orderOf_dvd
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (hq_odd : q ≠ 2)
    (hne : q ≠ p) (hndvd : ¬ (q ∣ p - 1)) (hord : orderOf (p : ZMod q) ∣ k + 1) :
    (sigma (p ^ k)).factorization q =
      (p ^ orderOf (p : ZMod q) - 1).factorization q + (k + 1).factorization q := by
  rw [factorization_sigma_prime_pow hp hq]
  simp only [hne, hq_odd, hndvd, hord, ↓reduceIte]

/-- When `q ≠ p`, `¬ (q ∣ (p - 1))`, and `orderOf (p : ZMod q) ∤ (k + 1)`,
    `v_q(σ(p^k)) = 0`. -/
@[ualbf_core_theorem]
theorem factorization_sigma_prime_pow_eq_zero_of_not_orderOf_dvd
    {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (_hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1)) (hnord : ¬ (orderOf (p : ZMod q) ∣ k + 1)) :
    (sigma (p ^ k)).factorization q = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [prime_dvd_sigma_prime_pow_iff_orderOf_dvd hp hq hndvd]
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
  rw [factorization_sigma_prime_pow hp hq]
  simp only [hne, hq_odd, hndvd, ↓reduceIte]

/-- For any prime `p` and exponent `k`, `p ∤ σ(p^k)`, so `v_p(σ(p^k)) = 0`. -/
theorem factorization_sigma_prime_pow_self {p k : ℕ} (hp : p.Prime) :
    (sigma (p ^ k)).factorization p = 0 := by
  rw [factorization_sigma_prime_pow hp hp]
  simp only [↓reduceIte]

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
  rw [factorization_sigma_prime_pow hp Nat.prime_two]
  have hne : (2 : ℕ) ≠ p := hp_odd.symm
  simp only [hne, ↓reduceIte]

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
