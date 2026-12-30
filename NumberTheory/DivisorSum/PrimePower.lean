import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import NumberTheory.DivisorSum.Basic

/-!
# Prime-Power Divisor-Sum Valuation, Smoothness, Congruence, and Rational Bounds

Pure Layer 1 lemmas for `σ(p ^ e)` with zero domain-specific hypotheses:
- Nilpotent binomial helper (`one_add_pow_of_sq_zero`)
- `r`-adic valuation cap `v_r(σ(p^(r - 1))) ≤ 1` (`sigma_pp_factorization_r_le_one`)
- Strict monotonicity and smooth prime-power factorization (`sigma_pp_strictMono`,
  `sigma_pp_eq_prod_of_smooth`)
- Modulo-8 and modulo-3 congruences (`odd_sq_mod_8`, `sigma_pp_even_mod_8`,
  `sigma_pp_mod_3_of_mod_1`)
- Rational abundancy bounds (`sigma_pp_div_le_one_add_inv_pred`,
  `abundancy_index_eq_prod_primeFactors`).
-/

namespace UALBF.Pure.DivisorSum

open NumberTheory

/-! ### Valuation Cap and Smoothness Factorization -/

/-- First-order binomial expansion `(1 + x) ^ j = 1 + j * x` when `x ^ 2 = 0`. -/
lemma one_add_pow_of_sq_zero {R : Type*} [CommRing R] {x : R} (hx : x ^ 2 = 0) :
    ∀ j : ℕ, (1 + x) ^ j = 1 + (j : R) * x
  | 0 => by simp
  | j + 1 => by
    rw [pow_succ, one_add_pow_of_sq_zero hx j]
    push_cast
    have hx2 : x * x = 0 := by simpa [pow_two] using hx
    calc (1 + (j : R) * x) * (1 + x)
        = 1 + ((j : R) + 1) * x + (j : R) * (x * x) := by ring
      _ = 1 + ((j : R) + 1) * x := by rw [hx2, mul_zero, add_zero]

/-- For any prime `p` and odd prime `r ≥ 3`, `v_r(σ(p^(r - 1))) ≤ 1`. -/
lemma sigma_pp_factorization_r_le_one {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hr3 : 3 ≤ r) :
    (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hr2_dvd : r ^ 2 ∣ sigma (p ^ (r - 1)) :=
    dvd_trans (Nat.pow_dvd_pow r hgt) (Nat.ordProj_dvd (sigma (p ^ (r - 1))) r)
  have hr_dvd_sig : r ∣ sigma (p ^ (r - 1)) :=
    dvd_trans (dvd_pow_self r (by decide : 2 ≠ 0)) hr2_dvd
  have hr_dvd_sub : r ∣ p - 1 := by
    by_contra hndvd
    haveI : Fact r.Prime := ⟨hr⟩
    have hr_dvd_pow : r ∣ p ^ r - 1 := by
      have hmul := sigma_pp_mul_sub_one (e := r - 1) hp
      rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hmul
      rw [← hmul]
      exact dvd_mul_of_dvd_left hr_dvd_sig (p - 1)
    have hp_pow_zmod : (p : ZMod r) ^ r = 1 := by
      have h1 : ((p ^ r - 1 : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff (p ^ r - 1) r).mpr hr_dvd_pow
      have hpow1 : 1 ≤ p ^ r := Nat.one_le_pow _ _ hp.one_lt.le
      rw [Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at h1
      exact sub_eq_zero.mp h1
    have hp_ne_zero : (p : ZMod r) ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by omega : r ≠ 0)] at hp_pow_zmod
      exact zero_ne_one hp_pow_zmod
    have hp_fermat : (p : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp_ne_zero
    set d := orderOf (p : ZMod r)
    have hd_dvd_r : d ∣ r := orderOf_dvd_of_pow_eq_one hp_pow_zmod
    have hd_dvd_r1 : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one hp_fermat
    have hd_ne_one : d ≠ 1 := by
      intro h1
      have hp1 : (p : ZMod r) = 1 := by simpa [d] using orderOf_eq_one_iff.mp h1
      have hsub0 : ((p - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one, hp1, sub_self]
      exact hndvd ((ZMod.natCast_eq_zero_iff (p - 1) r).mp hsub0)
    have hd_eq_r : d = r := (hr.eq_one_or_self_of_dvd d hd_dvd_r).resolve_left hd_ne_one
    rw [hd_eq_r] at hd_dvd_r1
    have hle : r ≤ r - 1 := Nat.le_of_dvd (by omega) hd_dvd_r1
    omega
  obtain ⟨k, hk⟩ := hr_dvd_sub
  have hp_eq : p = 1 + k * r := by
    have hp1 : 1 ≤ p := hp.one_lt.le
    rw [mul_comm] at hk
    omega
  set x : ZMod (r ^ 2) := (k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))
  have hr2_z : (r : ZMod (r ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self (r ^ 2)
  have hx2 : x ^ 2 = 0 := by
    dsimp only [x]
    calc ((k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) ^ 2
        = (k : ZMod (r ^ 2)) ^ 2 * (r : ZMod (r ^ 2)) ^ 2 := by ring
      _ = 0 := by rw [hr2_z, mul_zero]
  have hp_zmod : (p : ZMod (r ^ 2)) = 1 + x := by
    rw [hp_eq]
    push_cast
    rfl
  have hsig_zmod : (sigma (p ^ (r - 1)) : ZMod (r ^ 2)) = (r : ZMod (r ^ 2)) := by
    rw [sigma_pp_eq_geom hp, Nat.sub_add_cancel (by omega : 1 ≤ r)]
    push_cast
    have hterm : ∀ j ∈ Finset.range r, (p : ZMod (r ^ 2)) ^ j = 1 + (j : ZMod (r ^ 2)) * x := by
      intro j _
      rw [hp_zmod]
      exact one_add_pow_of_sq_zero hx2 j
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one, ← Finset.sum_mul]
    have hsum_nat : ∑ j ∈ Finset.range r, j = r * ((r - 1) / 2) := by
      have h2 := Finset.sum_range_id_mul_two r
      have hr_odd : Odd r := hr.odd_of_ne_two (by omega)
      obtain ⟨t, ht⟩ := hr_odd
      have hdiv : (r - 1) / 2 = t := by omega
      have hmul : r * (r - 1) = (r * t) * 2 := by
        have hsub : r - 1 = 2 * t := by omega
        rw [hsub]
        ring
      rw [hdiv]
      omega
    have hsum_cast : (∑ j ∈ Finset.range r, (j : ZMod (r ^ 2))) =
        ((r * ((r - 1) / 2) : ℕ) : ZMod (r ^ 2)) := by
      rw [← hsum_nat, Nat.cast_sum]
    rw [hsum_cast]
    dsimp only [x]
    push_cast
    have hzero :
        (r : ZMod (r ^ 2)) * (((r - 1) / 2 : ℕ) : ZMod (r ^ 2)) *
          ((k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2))) = 0 := by
      calc (r : ZMod (r ^ 2)) * (((r - 1) / 2 : ℕ) : ZMod (r ^ 2)) *
              ((k : ZMod (r ^ 2)) * (r : ZMod (r ^ 2)))
          = (((r - 1) / 2 : ℕ) : ZMod (r ^ 2)) * (k : ZMod (r ^ 2)) *
              (r : ZMod (r ^ 2)) ^ 2 := by ring
        _ = 0 := by rw [hr2_z, mul_zero]
    rw [hzero, add_zero]
  have hsig_zero : (sigma (p ^ (r - 1)) : ZMod (r ^ 2)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hr2_dvd
  rw [hsig_zmod] at hsig_zero
  have hr2_dvd_r : r ^ 2 ∣ r := (ZMod.natCast_eq_zero_iff r (r ^ 2)).mp hsig_zero
  have hle : r ^ 2 ≤ r := Nat.le_of_dvd (by omega) hr2_dvd_r
  nlinarith

/-- Strict monotonicity of `p ↦ σ(p^(r - 1))` for primes `p₁ < p₂` and `3 ≤ r`. -/
lemma sigma_pp_strictMono {p₁ p₂ r : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hr : 3 ≤ r) (hlt : p₁ < p₂) : sigma (p₁ ^ (r - 1)) < sigma (p₂ ^ (r - 1)) := by
  rw [sigma_pp_eq_geom hp₁, sigma_pp_eq_geom hp₂, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  apply Finset.sum_lt_sum
  · intro k _
    exact Nat.pow_le_pow_left hlt.le k
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hlt⟩

/-- If every prime factor of `σ(p^e)` belongs to `D`, then
    `σ(p^e) = ∏ q ∈ D, q ^ v_q(σ(p^e))`. -/
lemma sigma_pp_eq_prod_of_smooth {p e : ℕ} {D : Finset ℕ}
    (hp : p.Prime)
    (h_smooth : ∀ q ∈ (sigma (p ^ e)).primeFactors, q ∈ D) :
    sigma (p ^ e) = ∏ q ∈ D, q ^ ((sigma (p ^ e)).factorization q) := by
  have hsig_ne0 : sigma (p ^ e) ≠ 0 := sigma_prime_pow_ne_zero hp
  have hprod : (∏ q ∈ (sigma (p ^ e)).primeFactors,
      q ^ ((sigma (p ^ e)).factorization q)) = sigma (p ^ e) :=
    Nat.prod_factorization_pow_eq_self hsig_ne0
  conv_lhs => rw [← hprod]
  apply Finset.prod_subset h_smooth
  intro q _ hq_not
  have h0 : (sigma (p ^ e)).factorization q = 0 := by
    by_contra hne
    exact hq_not (Finsupp.mem_support_iff.mpr hne)
  rw [h0, pow_zero]

/-! ### Prime-Power Congruences Modulo 8 and Modulo 3 -/

/-- Every odd natural number satisfies `p * p ≡ 1 (mod 8)`. -/
lemma odd_sq_mod_8 {p : ℕ} (hp : p % 2 = 1) : (p * p) % 8 = 1 := by
  have h : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h with h | h | h | h <;> simp [Nat.mul_mod, h]

/-- For any odd prime `p` and `k : ℕ`, `σ(p^(2k)) ≡ 1 + k * (p + 1) (mod 8)`. -/
lemma sigma_pp_even_mod_8 {p k : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) :
    sigma (p ^ (2 * k)) % 8 = (1 + k * (p + 1)) % 8 := by
  rw [sigma_pp_eq_geom hp]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
    have h_even_pow : p ^ (2 * k) % 8 = 1 := by
      rw [pow_mul]
      have hsq : p ^ 2 % 8 = 1 := by simpa [sq] using odd_sq_mod_8 hodd
      rw [Nat.pow_mod, hsq]
      simp
    have h_p2k1 : p ^ (2 * k + 1) % 8 = p % 8 := by
      rw [pow_succ, Nat.mul_mod, h_even_pow]
      simp
    have h_p2k2 : p ^ (2 * k + 2) % 8 = 1 := by
      have : 2 * k + 2 = 2 * (k + 1) := by omega
      rw [this, pow_mul, Nat.pow_mod]
      have hsq : p ^ 2 % 8 = 1 := by simpa [sq] using odd_sq_mod_8 hodd
      rw [hsq]; simp
    have h_step : (∑ x ∈ Finset.range (2 * k + 1), p ^ x + p ^ (2 * k + 1) + p ^ (2 * k + 2)) % 8 =
        ((∑ x ∈ Finset.range (2 * k + 1), p ^ x) % 8 + p ^ (2 * k + 1) % 8 +
          p ^ (2 * k + 2) % 8) % 8 := by
      omega
    rw [h_step, ih, h_p2k1, h_p2k2]
    have h_alg : 1 + (k + 1) * (p + 1) = (1 + k * (p + 1)) + p + 1 := by ring
    rw [h_alg]
    omega

/-- For any prime `p ≡ 1 (mod 3)` and `e : ℕ`, `σ(p^e) ≡ e + 1 (mod 3)`. -/
lemma sigma_pp_mod_3_of_mod_1 {p e : ℕ} (hp : p.Prime) (hmod : p % 3 = 1) :
    sigma (p ^ e) % 3 = (e + 1) % 3 := by
  rw [sigma_pp_eq_geom hp]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hpow : p ^ (e + 1) % 3 = 1 := by
      rw [Nat.pow_mod, hmod]; simp
    omega

/-! ### Rational Abundancy Identities & Bounds -/

/-- For every prime `p` and `v : ℕ`, `σ(p ^ v) / p ^ v ≤ 1 + 1 / (p - 1)`. -/
lemma sigma_pp_div_le_one_add_inv_pred {p v : ℕ} (hp : p.Prime) :
    (sigma (p ^ v) : ℚ) / (p ^ v : ℚ) ≤ 1 + 1 / ((p : ℚ) - 1) := by
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ v := by positivity
  have hgeom : (sigma (p ^ v) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (v + 1) - 1 := by
    rw [sigma_pp_eq_geom hp]
    push_cast
    exact geom_sum_mul (p : ℚ) (v + 1)
  have h1 : (sigma (p ^ v) : ℚ) * ((p : ℚ) - 1) ≤ (p : ℚ) ^ v * (p : ℚ) := by
    rw [hgeom, pow_succ]
    linarith
  have h2 : (sigma (p ^ v) : ℚ) / (p ^ v : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    rw [div_le_div_iff₀ hpow_pos hsub_pos]
    linarith
  have h3 : (p : ℚ) / ((p : ℚ) - 1) = 1 + (1 : ℚ) / ((p : ℚ) - 1) := by
    field_simp
    ring
  linarith

/-- Multiplicative prime-power decomposition of `abundancy_index N` for `N ≠ 0`. -/
lemma abundancy_index_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
    abundancy_index N =
      ∏ p ∈ N.primeFactors,
        ((sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)) := by
  unfold abundancy_index
  have hN_eq : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using
      (Nat.prod_factorization_pow_eq_self hN).symm
  have hsig_eq : sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) :=
    sigma_eq_prod_primeFactors hN
  rw [Finset.prod_div_distrib, hsig_eq]
  conv_lhs => arg 2; rw [hN_eq]
  push_cast
  rfl

end UALBF.Pure.DivisorSum
