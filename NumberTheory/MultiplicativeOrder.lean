import NumberTheory.Basic
import NumberTheory.Arithmetic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-!
# Pure Multiplicative-Order Divisibility of `σ(p^k)`

General number-theoretic equivalences characterizing when a prime `q` divides
`σ(p^k) = ∑_{i=0}^{k} p^i` for a prime `p`, with ZERO `IsQuasiperfect` hypotheses:
- `prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one`:
  if `q ∣ (p - 1)`, then `q ∣ σ(p^k) ↔ q ∣ (k + 1)`.
- `prime_dvd_sigma_prime_pow_iff_orderOf_dvd`:
  if `q ≠ p` and `¬ (q ∣ (p - 1))`, then `q ∣ σ(p^k) ↔ orderOf (p : ZMod q) ∣ (k + 1)`.
-/

namespace UALBF.Pure.MultiplicativeOrder

open UALBF
open UALBF.Pure.Arithmetic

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

end UALBF.Pure.MultiplicativeOrder
