import UALBF.Basic
import UALBF.Pure.Arithmetic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Multiplicative Order Characterization of Prime Divisors of σ(p^k)

Pure Layer 1 number-theoretic lemmas characterizing when a prime `q` divides
`σ(p^k) = ∑_{i=0}^k p^i` for a prime `p`:
- If `q ∣ (p - 1)`, then `q ∣ σ(p^k) ↔ q ∣ (k + 1)`.
- If `q ≠ p` and `¬ (q ∣ (p - 1))`, then `q ∣ σ(p^k) ↔ orderOf (p : ZMod q) ∣ (k + 1)`.

Zero `IsQuasiperfect` hypotheses; all results are general number theory.
-/

namespace UALBF.Pure.MultiplicativeOrder

open UALBF
open UALBF.Pure.Arithmetic

/-- Divisor-sum of a prime power expressed as a geometric sum. -/
lemma sigma_prime_pow_eq_geom_sum {p k : ℕ} (hp : p.Prime) :
    sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  unfold sigma
  exact Nat.sum_divisors_prime_pow hp

/-- Geometric sum identity for `sigma (p ^ k)`:
    `(p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1)`. -/
lemma mul_sub_one_sigma_prime_pow_add_one {p k : ℕ} (hp : p.Prime) :
    (p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1) := by
  rw [sigma_prime_pow_eq_geom_sum hp]
  exact nat_geom_sum p (k + 1) hp.one_lt.le

/-- If `q ∣ (p - 1)` for primes `p, q`, then `q ∣ σ(p^k) ↔ q ∣ (k + 1)`. -/
theorem prime_dvd_sigma_prime_pow_iff_dvd_of_dvd_sub_one {p q k : ℕ}
    (hp : p.Prime) (_hq : q.Prime) (hdvd : q ∣ p - 1) :
    q ∣ sigma (p ^ k) ↔ q ∣ k + 1 := by
  have hp_cast : (p : ZMod q) = 1 := by
    have hsub : ((p - 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (p - 1) q).mpr hdvd
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_lt.le).symm
    calc (p : ZMod q) = (((p - 1) + 1 : ℕ) : ZMod q) := by rw [← hp1]
      _ = ((p - 1 : ℕ) : ZMod q) + 1 := by push_cast; rfl
      _ = 0 + 1 := by rw [hsub]
      _ = 1 := zero_add 1
  have hsig_cast : ((sigma (p ^ k) : ℕ) : ZMod q) = ((k + 1 : ℕ) : ZMod q) := by
    rw [sigma_prime_pow_eq_geom_sum hp]
    push_cast
    simp [hp_cast]
  rw [← ZMod.natCast_eq_zero_iff, hsig_cast, ZMod.natCast_eq_zero_iff]

/-- If `q` is a prime with `¬ (q ∣ (p - 1))`, then `q ∣ σ(p^k)` iff `(p : ZMod q) ^ (k + 1) = 1`. -/
lemma prime_dvd_sigma_prime_pow_iff_zmod_pow_eq_one {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hndvd : ¬ (q ∣ p - 1)) :
    q ∣ sigma (p ^ k) ↔ (p : ZMod q) ^ (k + 1) = 1 := by
  haveI : Fact q.Prime := ⟨hq⟩
  have hgeom : ((p - 1 : ℕ) : ZMod q) * ((sigma (p ^ k) : ℕ) : ZMod q) + 1 =
      (p : ZMod q) ^ (k + 1) := by
    have h := congrArg (fun n : ℕ => (n : ZMod q)) (mul_sub_one_sigma_prime_pow_add_one (k := k) hp)
    push_cast at h
    exact h
  have hne0 : ((p - 1 : ℕ) : ZMod q) ≠ 0 := by
    intro h0
    exact hndvd ((ZMod.natCast_eq_zero_iff (p - 1) q).mp h0)
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro hsig0
    rw [← hgeom, hsig0, mul_zero, zero_add]
  · intro hpow1
    have hmul0 : ((p - 1 : ℕ) : ZMod q) * ((sigma (p ^ k) : ℕ) : ZMod q) = 0 := by
      have : ((p - 1 : ℕ) : ZMod q) * ((sigma (p ^ k) : ℕ) : ZMod q) + 1 = 0 + 1 := by
        rw [hgeom, hpow1, zero_add]
      exact add_right_cancel this
    exact (mul_eq_zero.mp hmul0).resolve_left hne0

/-- Universal multiplicative-order characterization of prime divisors of `σ(p^k)`:
    if `p, q` are distinct primes with `¬ (q ∣ (p - 1))`, then
    `q ∣ σ(p^k) ↔ orderOf (p : ZMod q) ∣ (k + 1)`. -/
theorem prime_dvd_sigma_prime_pow_iff_orderOf_dvd {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (_hne : q ≠ p) (hndvd : ¬ (q ∣ p - 1)) :
    q ∣ sigma (p ^ k) ↔ orderOf (p : ZMod q) ∣ k + 1 := by
  rw [prime_dvd_sigma_prime_pow_iff_zmod_pow_eq_one hp hq hndvd, orderOf_dvd_iff_pow_eq_one]

/-- Natural-number modular exponentiation corollary: if `p, q` are primes with `¬ (q ∣ (p - 1))`
    and `p ^ (k + 1) % q = 1`, then `q ∣ σ(p^k)`. -/
lemma prime_dvd_sigma_prime_pow_of_pow_mod_eq_one {p q k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hndvd : ¬ (q ∣ p - 1))
    (hpow : p ^ (k + 1) % q = 1) :
    q ∣ sigma (p ^ k) := by
  rw [prime_dvd_sigma_prime_pow_iff_zmod_pow_eq_one hp hq hndvd]
  have hcast : ((p ^ (k + 1) : ℕ) : ZMod q) = ((p ^ (k + 1) % q : ℕ) : ZMod q) :=
    (ZMod.natCast_mod (p ^ (k + 1)) q).symm
  rw [← Nat.cast_pow, hcast, hpow, Nat.cast_one]

end UALBF.Pure.MultiplicativeOrder
