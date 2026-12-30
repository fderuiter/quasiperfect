import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import NumberTheory.Basic
import NumberTheory.Cyclotomic
import NumberTheory.Zsigmondy
import NumberTheory.BHV.Lucas
import NumberTheory.BHV.HomogCyclotomic

/-!
# Full Two-Base Zsigmondy & Split-Real BHV Primitive Divisors

Complete, zero-axiom formalization of the two-base Zsigmondy theorem (Bang 1886,
Zsigmondy 1892) for ALL coprime integers `1 ≤ b < a` and ALL indices `n ≥ 2`:
- `zsigmondy_two_base`: for all coprime `1 ≤ b < a` and `n ≥ 3` with `(a, b, n) ≠ (2, 1, 6)`,
  `U_n(a + b, a * b)` has a primitive prime divisor `q ≡ 1 (mod n)`.
- `zsigmondy_two_base_index_two_iff`: for `n = 2`, `U_2(a + b, a * b) = a + b` has a primitive
  prime divisor iff `a + b` is not a power of `2`.
- `zsigmondy_mersenne_odd`: Mersenne-pair corollary for `a = b + 1` (including `σ(2^(2e)) = U_{2e+1}(3, 2)`).
- Preserves all existing backward-compatible `bhv_split_real_*` theorems.

ZERO `IsQuasiperfect` hypotheses.
-/

namespace NumberTheory.BHV

open NumberTheory.Cyclotomic NumberTheory.Zsigmondy
open Finset Nat Polynomial

private lemma not_dvd_b_of_dvd_homog {a b n q : ℕ}
    (hcop : Nat.Coprime a b) (hq : q.Prime) (hdvd : (q : ℤ) ∣ homogCyclotomic n a b) :
    ¬ (q ∣ b) := by
  intro hqb
  have hqbZ : (q : ℤ) ∣ (b : ℤ) := Int.ofNat_dvd.mpr hqb
  have hmonic : (cyclotomic n ℤ).coeff n.totient = 1 := by
    have h := (Polynomial.cyclotomic.monic n ℤ).leadingCoeff
    rwa [Polynomial.leadingCoeff, Polynomial.natDegree_cyclotomic] at h
  have hsum : homogCyclotomic n a b = (a : ℤ) ^ n.totient +
      ∑ i ∈ Finset.range n.totient, (cyclotomic n ℤ).coeff i * (a : ℤ) ^ i * (b : ℤ) ^ (n.totient - i) := by
    unfold homogCyclotomic; rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hmonic, one_mul, add_comm]
  have hdvd_rest : (q : ℤ) ∣
      ∑ i ∈ Finset.range n.totient, (cyclotomic n ℤ).coeff i * (a : ℤ) ^ i * (b : ℤ) ^ (n.totient - i) :=
    Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (dvd_pow hqbZ (by have := Finset.mem_range.mp hi; omega)) _
  have hqaZ : (q : ℤ) ∣ (a : ℤ) ^ n.totient := by
    rw [show (a : ℤ) ^ n.totient = homogCyclotomic n a b -
        ∑ i ∈ Finset.range n.totient, (cyclotomic n ℤ).coeff i * (a : ℤ) ^ i * (b : ℤ) ^ (n.totient - i) by linarith]
    exact dvd_sub hdvd hdvd_rest
  have hqa : q ∣ a := hq.dvd_of_dvd_pow (by exact_mod_cast hqaZ)
  exact hq.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hqa hqb)

private lemma homog_prime_val_one {q : ℕ} (hq : q.Prime) (hq_odd : q ≠ 2)
    {x y : ℤ} (hxy : (q : ℤ) ∣ x - y) (hqy : ¬ ((q : ℤ) ∣ y)) :
    ¬ ((q : ℤ) ^ 2 ∣ ∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)) := by
  obtain ⟨h, hh⟩ := hxy; have hx : x = y + (q : ℤ) * h := by linarith
  have hterm : ∀ i ∈ Finset.range q,
      (q : ℤ) ^ 2 ∣ x ^ i * y ^ (q - 1 - i) - (y ^ (q - 1) + (i : ℤ) * (q : ℤ) * h * y ^ (q - 2)) := by
    intro i hi; have hi_lt : i < q := Finset.mem_range.mp hi; have hq2 : 2 ≤ q := hq.two_le; rw [hx]
    have hbin : (q : ℤ) ^ 2 ∣ (y + (q : ℤ) * h) ^ i - (y ^ i + (i : ℤ) * (q : ℤ) * h * y ^ (i - 1)) := by
      clear hi hi_lt
      induction i with
      | zero => simp
      | succ i ih =>
        obtain ⟨c, hc⟩ := ih
        rw [pow_succ (y + (q : ℤ) * h) i,
            show (y + (q : ℤ) * h) ^ i = y ^ i + (i : ℤ) * (q : ℤ) * h * y ^ (i - 1) + (q : ℤ) ^ 2 * c by linarith]
        cases i with
        | zero => exact ⟨c * (y + (q : ℤ) * h), by simp; ring⟩
        | succ i =>
          exact ⟨(i + 1 : ℤ) * h ^ 2 * y ^ i + (y + (q : ℤ) * h) * c, by simp only [Nat.add_sub_cancel]; push_cast; ring⟩
    obtain ⟨c, hc⟩ := hbin; refine ⟨c * y ^ (q - 1 - i), ?_⟩
    rw [show (y + (q : ℤ) * h) ^ i = y ^ i + (i : ℤ) * (q : ℤ) * h * y ^ (i - 1) + (q : ℤ) ^ 2 * c by linarith]
    cases i with
    | zero => simp; ring
    | succ i =>
      have he1 : i + 1 + (q - 1 - (i + 1)) = q - 1 := by omega
      have he2 : i + (q - 1 - (i + 1)) = q - 2 := by omega
      calc (y ^ (i + 1) + ((i + 1 : ℕ) : ℤ) * (q : ℤ) * h * y ^ i + (q : ℤ) ^ 2 * c) * y ^ (q - 1 - (i + 1)) -
            (y ^ (q - 1) + ((i + 1 : ℕ) : ℤ) * (q : ℤ) * h * y ^ (q - 2))
          = (y ^ (i + 1) * y ^ (q - 1 - (i + 1)) - y ^ (q - 1)) +
            ((i + 1 : ℕ) : ℤ) * (q : ℤ) * h * (y ^ i * y ^ (q - 1 - (i + 1)) - y ^ (q - 2)) +
            (q : ℤ) ^ 2 * (c * y ^ (q - 1 - (i + 1))) := by ring
        _ = (q : ℤ) ^ 2 * (c * y ^ (q - 1 - (i + 1))) := by rw [← pow_add, he1, ← pow_add, he2]; ring
  have hsum_dvd : (q : ℤ) ^ 2 ∣ (∑ i ∈ Finset.range q, x ^ i * y ^ (q - 1 - i)) -
      (∑ i ∈ Finset.range q, (y ^ (q - 1) + (i : ℤ) * (q : ℤ) * h * y ^ (q - 2))) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.dvd_sum hterm
  have hsum_eval : ∑ i ∈ Finset.range q, (y ^ (q - 1) + (i : ℤ) * (q : ℤ) * h * y ^ (q - 2)) =
      (q : ℤ) * y ^ (q - 1) + (∑ i ∈ Finset.range q, (i : ℤ)) * (q : ℤ) * h * y ^ (q - 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  have hgauss : (q : ℤ) ∣ ∑ i ∈ Finset.range q, (i : ℤ) := by
    obtain ⟨t, ht⟩ := hq.odd_of_ne_two hq_odd
    have hnat : ∑ i ∈ Finset.range q, i = q * t := by
      rw [Finset.sum_range_id, ht, show 2 * t + 1 - 1 = 2 * t by omega,
          show (2 * t + 1) * (2 * t) = 2 * ((2 * t + 1) * t) by ring, Nat.mul_div_cancel_left _ (by decide)]
    rw [show (∑ i ∈ Finset.range q, (i : ℤ)) = ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) by push_cast; rfl, hnat]
    exact ⟨t, by push_cast; ring⟩
  intro hq2_dvd
  have h2 : (q : ℤ) ^ 2 ∣ (q : ℤ) * y ^ (q - 1) := by
    have hsub := dvd_sub hq2_dvd hsum_dvd; rw [sub_sub_cancel, hsum_eval] at hsub
    obtain ⟨g, hg⟩ := hgauss
    simpa using dvd_sub hsub (⟨g * h * y ^ (q - 2), by rw [hg]; ring⟩ :
      (q : ℤ) ^ 2 ∣ (∑ i ∈ Finset.range q, (i : ℤ)) * (q : ℤ) * h * y ^ (q - 2))
  obtain ⟨c, hc⟩ := h2
  have hqy_pow : (q : ℤ) ∣ y ^ (q - 1) :=
    ⟨c, mul_left_cancel₀ (by exact_mod_cast hq.ne_zero : (q : ℤ) ≠ 0) (by linear_combination hc)⟩
  exact hqy (Int.ofNat_dvd_left.mpr (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hqy_pow)))

/-- If `q` is prime, `q ∣ Φ_n(a, b)`, and `q ∤ n` (with `n ≥ 2`), then `q` is a primitive
    prime divisor of `U_n(a + b, a * b)` with `q % n = 1` (for `n ≥ 2`). -/
lemma isPrimitive_of_dvd_homog_not_dvd {a b n q : ℕ}
    (hb : 1 ≤ b) (_hab : b < a) (hcop : Nat.Coprime a b) (hn : 2 ≤ n)
    (hq : q.Prime) (hq_dvd_phi : (q : ℤ) ∣ homogCyclotomic n a b) (hq_ndvd_n : ¬ (q ∣ n)) :
    IsPrimitivePrimeDivisor (a + b) (a * b) n q ∧ q % n = 1 := by
  have hqb : ¬ (q ∣ b) := not_dvd_b_of_dvd_homog hcop hq hq_dvd_phi
  haveI : Fact q.Prime := ⟨hq⟩
  have hb_zmod_ne0 : (b : ZMod q) ≠ 0 := fun h0 => hqb ((ZMod.natCast_eq_zero_iff b q).mp h0)
  set r : ZMod q := (a : ZMod q) * (b : ZMod q)⁻¹
  have hr_root : eval r (cyclotomic n (ZMod q)) = 0 := by
    have h0 : ((homogCyclotomic n a b : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hq_dvd_phi
    have hcast : ((homogCyclotomic n a b : ℤ) : ZMod q) = (b : ZMod q) ^ n.totient * eval r (cyclotomic n (ZMod q)) := by
      rw [eval_eq_sum_range, natDegree_cyclotomic n (ZMod q), Finset.mul_sum]; unfold homogCyclotomic; push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi_le : i ≤ n.totient := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcoeff : (((cyclotomic n ℤ).coeff i : ℤ) : ZMod q) = (cyclotomic n (ZMod q)).coeff i := by
        rw [← Polynomial.map_cyclotomic n (Int.castRingHom (ZMod q)), Polynomial.coeff_map]; rfl
      rw [hcoeff, mul_pow, inv_pow,
          show (b : ZMod q) ^ n.totient = (b : ZMod q) ^ (n.totient - i) * (b : ZMod q) ^ i by
            rw [← pow_add, Nat.sub_add_cancel hi_le]]
      calc (((cyclotomic n (ZMod q)).coeff i) * (a : ZMod q) ^ i * (b : ZMod q) ^ (n.totient - i))
          = ((cyclotomic n (ZMod q)).coeff i) * (a : ZMod q) ^ i * (b : ZMod q) ^ (n.totient - i) *
              ((b : ZMod q) ^ i * ((b : ZMod q) ^ i)⁻¹) := by rw [mul_inv_cancel₀ (pow_ne_zero i hb_zmod_ne0), mul_one]
        _ = (b : ZMod q) ^ (n.totient - i) * (b : ZMod q) ^ i *
              ((cyclotomic n (ZMod q)).coeff i * ((a : ZMod q) ^ i * ((b : ZMod q) ^ i)⁻¹)) := by ring
    rw [hcast] at h0; exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hb_zmod_ne0)
  haveI : NeZero (n : ZMod q) := ⟨fun h0 => hq_ndvd_n ((ZMod.natCast_eq_zero_iff n q).mp h0)⟩
  have hprim : IsPrimitiveRoot r n := (Polynomial.isRoot_cyclotomic_iff).mp hr_root
  have hord : orderOf r = n := hprim.eq_orderOf.symm
  have hr_ne0 : r ≠ 0 := fun h0 => by
    have := hprim.pow_eq_one; rw [h0, zero_pow (by omega)] at this; exact zero_ne_one this
  have hq_mod : q % n = 1 := by
    obtain ⟨c, hc⟩ := (by rw [← hord]; exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hr_ne0) : n ∣ q - 1)
    have hq1 : 1 ≤ q := hq.one_lt.le
    rw [show q = n * c + 1 by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hnot_sub : ∀ k, 1 ≤ k → k < n → ¬ ((q : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k) := fun k hk1 hkn hdvd => by
    have hz : (a : ZMod q) ^ k = (b : ZMod q) ^ k := by
      have h0 : (((a : ℤ) ^ k - (b : ℤ) ^ k : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
      push_cast at h0; exact sub_eq_zero.mp h0
    have hrk : r ^ k = 1 := by dsimp only [r]; rw [mul_pow, inv_pow, hz, mul_inv_cancel₀ (pow_ne_zero k hb_zmod_ne0)]
    have hle := Nat.le_of_dvd (by omega) (by rw [← hord]; exact orderOf_dvd_of_pow_eq_one hrk : n ∣ k)
    omega
  have hq_ndvd_ab : ¬ ((q : ℤ) ∣ (a : ℤ) - (b : ℤ)) := by simpa using hnot_sub 1 (le_refl 1) (by omega)
  have hq_ndvd_disc : ¬ ((q : ℤ) ∣ lucasDisc (a + b) (a * b)) := fun hdvd => by
    rw [show lucasDisc ((a : ℤ) + (b : ℤ)) ((a : ℤ) * (b : ℤ)) = ((a : ℤ) - (b : ℤ)) ^ 2 by unfold lucasDisc; ring] at hdvd
    exact hq_ndvd_ab (Int.ofNat_dvd_left.mpr (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvd)))
  have hq_dvd_Un : (q : ℤ) ∣ lucasU (a + b) (a * b) n := by
    have hprod : (q : ℤ) ∣ ((a : ℤ) - (b : ℤ)) * lucasU (a + b) (a * b) n := by
      rw [lucasU_split_eq]; exact dvd_trans hq_dvd_phi (homogCyclotomic_dvd_sub (by omega) (by omega))
    exact ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hprod).resolve_left hq_ndvd_ab
  exact ⟨⟨hq, hq_dvd_Un, hq_ndvd_disc, fun k hk1 hkn hdvd =>
    hnot_sub k hk1 hkn (by rw [← lucasU_split_eq]; exact dvd_mul_of_dvd_right hdvd _)⟩, hq_mod⟩

/-- If `q` is prime, `q ∣ n`, and `q ∣ Φ_n(a, b)` where `n = q^e * m` (`q ∤ m`, `e ≥ 1`),
    then `m ∣ q - 1` (so `q` is strictly larger than every prime factor of `m`, hence unique)
    and `q^2 ∤ Φ_n(a, b)` whenever `n ≥ 3`. -/
private lemma homogCyclotomic_dvd_index_props {a b n q : ℕ}
    (hb : 1 ≤ b) (hab : b < a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n)
    (hq : q.Prime) (hdvd_phi : (q : ℤ) ∣ homogCyclotomic n a b) (hqn : q ∣ n) :
    (let e := n.factorization q; let m := n / q ^ e; m ∣ q - 1) ∧
    ¬ ((q : ℤ) ^ 2 ∣ homogCyclotomic n a b) := by
  set e := n.factorization q
  set m := n / q ^ e
  have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hq (by omega) hqn
  have hqe_dvd : q ^ e ∣ n := Nat.ordProj_dvd n q
  have hn_eq : n = q ^ e * m := (Nat.mul_div_cancel' hqe_dvd).symm
  have hm_pos : 0 < m := by nlinarith [Nat.pow_pos hq.pos (n := e)]
  have hq_ndvd_m : ¬ (q ∣ m) := by
    intro hqm
    have h1 : q ^ (e + 1) ∣ n := by
      obtain ⟨c, hc⟩ := hqm; exact ⟨c, by rw [hn_eq, hc, pow_succ]; ring⟩
    have h2 : e + 1 ≤ n.factorization q := (hq.pow_dvd_iff_le_factorization (by omega)).mp h1
    omega
  -- Part 1: m ∣ q - 1
  have hm_dvd : m ∣ q - 1 := by
    by_cases hm1 : m = 1
    · rw [hm1]; exact one_dvd _
    · have hqb : ¬ (q ∣ b) := not_dvd_b_of_dvd_homog hcop hq hdvd_phi
      haveI : Fact q.Prime := ⟨hq⟩
      -- Φ_{q^e * m}(a, b) = Φ_{q * m}(a^(q^(e-1)), b^(q^(e-1))) divides Φ_m(a^(q^e), b^(q^e))
      have hdiv_m : homogCyclotomic n a b ∣ homogCyclotomic m ((a : ℤ) ^ (q ^ e)) ((b : ℤ) ^ (q ^ e)) := by
        have he1 : e = (e - 1) + 1 := by omega
        rw [hn_eq, he1, homogCyclotomic_prime_pow_mul hq (e - 1) (a : ℤ) (b : ℤ) (by omega)]
        have hmul := homogCyclotomic_mul_prime_not_dvd hq hm_pos hq_ndvd_m
          ((a : ℤ) ^ (q ^ (e - 1))) ((b : ℤ) ^ (q ^ (e - 1))) (pow_ne_zero _ (by omega))
        rw [← pow_mul, ← pow_mul, show q ^ (e - 1) * q = q ^ e by rw [← pow_succ, Nat.sub_add_cancel he_pos]] at hmul
        rw [← he1]
        exact ⟨homogCyclotomic m ((a : ℤ) ^ (q ^ (e - 1))) ((b : ℤ) ^ (q ^ (e - 1))), hmul.symm⟩
      -- By Fermat's Little Theorem in ZMod q, a^(q^e) ≡ a and b^(q^e) ≡ b (mod q)
      have hq_dvd_m : (q : ℤ) ∣ homogCyclotomic m a b := by
        have h0 : ((homogCyclotomic m ((a : ℤ) ^ (q ^ e)) ((b : ℤ) ^ (q ^ e)) : ℤ) : ZMod q) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hdvd_phi hdiv_m)
        have ha_flt : ((a : ZMod q) ^ (q ^ e)) = (a : ZMod q) := by
          induction e with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_mul, ZMod.pow_card]; exact ih
        have hb_flt : ((b : ZMod q) ^ (q ^ e)) = (b : ZMod q) := by
          induction e with
          | zero => simp
          | succ k ih => rw [pow_succ, pow_mul, ZMod.pow_card]; exact ih
        have heq_zmod : ((homogCyclotomic m ((a : ℤ) ^ (q ^ e)) ((b : ℤ) ^ (q ^ e)) : ℤ) : ZMod q) =
            ((homogCyclotomic m a b : ℤ) : ZMod q) := by
          unfold homogCyclotomic; push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ha_flt, hb_flt]
        rw [heq_zmod] at h0
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have ⟨_, hmod⟩ := isPrimitive_of_dvd_homog_not_dvd hb hab hcop (by omega : 2 ≤ m) hq hq_dvd_m hq_ndvd_m
      have hdiv := Nat.div_add_mod q m
      rw [hmod] at hdiv
      have hq1 : 1 ≤ q := hq.one_lt.le
      exact ⟨q / m, by omega⟩
  -- Part 2: q^2 ∤ Φ_n(a, b)
  refine ⟨hm_dvd, ?_⟩
  by_cases hq2 : q = 2
  · subst hq2
    have hm1 : m = 1 := Nat.dvd_one.mp hm_dvd
    rw [hn_eq, hm1, mul_one]
    have he2 : 2 ≤ e := by
      by_contra hlt; have he1 : e = 1 := by omega
      rw [hn_eq, hm1, he1] at hn; norm_num at hn
    rw [homogCyclotomic_prime_pow_eq Nat.prime_two he_pos (a : ℤ) (b : ℤ) (by omega)]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_mul, mul_one,
        Nat.sub_self, pow_one, show 2 - 1 = 1 by rfl]
    intro h4_dvd
    have h2_dvd : (2 : ℤ) ∣ (b : ℤ) ^ 2 ^ (e - 1) + (a : ℤ) ^ 2 ^ (e - 1) :=
      dvd_trans (⟨2, by norm_num⟩ : (2 : ℤ) ∣ (2 : ℤ) ^ 2) h4_dvd
    have ha_odd : Odd a := by
      rcases Nat.even_or_odd a with ⟨k, hk⟩ | ho
      · exfalso
        have h2a : 2 ∣ a ^ 2 ^ (e - 1) := dvd_pow ⟨k, by omega⟩ (pow_ne_zero _ (by decide))
        have h2b_pow : 2 ∣ b ^ 2 ^ (e - 1) := by
          have h2nat : 2 ∣ b ^ 2 ^ (e - 1) + a ^ 2 ^ (e - 1) := by exact_mod_cast h2_dvd
          exact (Nat.dvd_add_left h2a).mp h2nat
        have h2b : 2 ∣ b := Nat.prime_two.dvd_of_dvd_pow h2b_pow
        exact Nat.prime_two.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd ⟨k, by omega⟩ h2b)
      · exact ho
    have hb_odd : Odd b := by
      rcases Nat.even_or_odd b with ⟨k, hk⟩ | ho
      · exfalso
        have h2b : 2 ∣ b ^ 2 ^ (e - 1) := dvd_pow ⟨k, by omega⟩ (pow_ne_zero _ (by decide))
        have h2a_pow : 2 ∣ a ^ 2 ^ (e - 1) := by
          have h2nat : 2 ∣ b ^ 2 ^ (e - 1) + a ^ 2 ^ (e - 1) := by exact_mod_cast h2_dvd
          exact (Nat.dvd_add_right h2b).mp h2nat
        have h2a : 2 ∣ a := Nat.prime_two.dvd_of_dvd_pow h2a_pow
        exact Nat.prime_two.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd h2a ⟨k, by omega⟩)
      · exact ho
    have hpow_mod4 : ∀ x : ℕ, Odd x → x ^ 2 ^ (e - 1) % 4 = 1 := fun x hx => by
      obtain ⟨t, ht⟩ := hx
      have h2e : 2 ∣ 2 ^ (e - 1) := dvd_pow_self 2 (by omega)
      obtain ⟨s, hs⟩ := h2e
      rw [hs, pow_mul]
      have hx2 : x ^ 2 % 4 = 1 := by
        rw [ht]
        have hsq : (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 := by ring
        rw [hsq]; omega
      rw [Nat.pow_mod, hx2, one_pow]; norm_num
    have h4nat : 4 ∣ b ^ 2 ^ (e - 1) + a ^ 2 ^ (e - 1) := by exact_mod_cast h4_dvd
    have h1 := hpow_mod4 a ha_odd
    have h2 := hpow_mod4 b hb_odd
    omega
  · -- Odd prime q: use homog_prime_val_one
    have hqb : ¬ (q ∣ b) := not_dvd_b_of_dvd_homog hcop hq hdvd_phi
    have hb0 : (b : ℤ) ≠ 0 := by omega
    obtain ⟨k, hk⟩ := hqn; have hk_pos : 0 < k := by nlinarith [hq.two_le]
    have hgeom_eq : ((a : ℤ) ^ k - (b : ℤ) ^ k) *
        (∑ i ∈ Finset.range q, ((a : ℤ) ^ k) ^ i * ((b : ℤ) ^ k) ^ (q - 1 - i)) = (a : ℤ) ^ n - (b : ℤ) ^ n := by
      rw [hk, mul_comm q k, pow_mul, pow_mul, mul_comm]; exact geom_sum₂_mul ((a : ℤ) ^ k) ((b : ℤ) ^ k) q
    have hdiv_sub : k.divisors ⊆ n.divisors := fun d hd => by
      rw [Nat.mem_divisors] at hd ⊢; exact ⟨dvd_trans hd.1 ⟨q, by rw [hk, mul_comm]⟩, by omega⟩
    have hprod_split : (∏ d ∈ k.divisors, homogCyclotomic d a b) *
        (∏ d ∈ n.divisors \ k.divisors, homogCyclotomic d a b) = (a : ℤ) ^ n - (b : ℤ) ^ n := by
      rw [mul_comm, Finset.prod_sdiff hdiv_sub, prod_homogCyclotomic_eq_sub (by omega) hb0]
    rw [prod_homogCyclotomic_eq_sub hk_pos hb0, ← hgeom_eq] at hprod_split
    have hq_dvd_ak_bk : (q : ℤ) ∣ (a : ℤ) ^ k - (b : ℤ) ^ k := by
      haveI : Fact q.Prime := ⟨hq⟩
      have hz : ((a : ZMod q) ^ k) ^ q = ((b : ZMod q) ^ k) ^ q := by
        rw [← pow_mul, ← pow_mul, mul_comm k q, ← hk]
        have h0 : (((a : ℤ) ^ n - (b : ℤ) ^ n : ℤ) : ZMod q) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans hdvd_phi (homogCyclotomic_dvd_sub (by omega) hb0))
        push_cast at h0; exact sub_eq_zero.mp h0
      rw [ZMod.pow_card, ZMod.pow_card] at hz
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact sub_eq_zero.mpr hz)
    have hak : (a : ℤ) ^ k - (b : ℤ) ^ k ≠ 0 := fun h0 => by
      have : a = b := Nat.pow_left_injective hk_pos.ne' (by exact_mod_cast sub_eq_zero.mp h0); omega
    have hn_mem : n ∈ n.divisors \ k.divisors := by
      rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨dvd_refl n, by omega⟩, fun ⟨hnd, _⟩ => by nlinarith [Nat.le_of_dvd hk_pos hnd, hq.two_le]⟩
    have hphi_dvd : homogCyclotomic n a b ∣
        ∑ i ∈ Finset.range q, ((a : ℤ) ^ k) ^ i * ((b : ℤ) ^ k) ^ (q - 1 - i) := by
      rw [← mul_left_cancel₀ hak hprod_split]; exact Finset.dvd_prod_of_mem _ hn_mem
    exact fun hq2_dvd => homog_prime_val_one hq hq2 hq_dvd_ak_bk
      (fun h => hqb (hq.dvd_of_dvd_pow (by exact_mod_cast h))) (dvd_trans hq2_dvd hphi_dvd)

/-- **Full Two-Base Zsigmondy Theorem (Bang 1886, Zsigmondy 1892)** for `n ≥ 3`:
    For ALL coprime `1 ≤ b < a` (including `a = b + 1` Mersenne pairs) and ALL `n ≥ 3`
    (odd or even) with `(a, b, n) ≠ (2, 1, 6)`, `U_n(a + b, a * b)` has a primitive prime
    divisor `q ≡ 1 (mod n)`. -/
@[ualbf_core_theorem]
theorem zsigmondy_two_base {a b n : ℕ}
    (hb : 1 ≤ b) (hab : b < a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n)
    (hne : ¬ (a = 2 ∧ b = 1 ∧ n = 6)) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor (a + b) (a * b) n q ∧ q % n = 1 := by
  set Φ := (homogCyclotomic n a b).natAbs
  have hΦ_gt1 : 1 < Φ := homogCyclotomic_gt_one hb hab (by omega)
  have hex_q : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ homogCyclotomic n a b ∧ ¬ (q ∣ n) := by
    by_contra h_all
    obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Φ ≠ 1)
    have hp_dvd_phi : (p : ℤ) ∣ homogCyclotomic n a b := Int.ofNat_dvd_left.mpr hp_dvd
    have hpn : p ∣ n := by by_contra hnd; exact h_all ⟨p, hp, hp_dvd_phi, hnd⟩
    have ⟨hm_dvd, hp2_ndvd⟩ := homogCyclotomic_dvd_index_props hb hab hcop hn hp hp_dvd_phi hpn
    set e := n.factorization p
    set m := n / p ^ e
    have he_pos : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp (by omega) hpn
    have hn_eq : n = p ^ e * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
    have hp_ndvd_m : ¬ (p ∣ m) := by
      intro hpm; obtain ⟨c, hc⟩ := hpm
      have h1 : p ^ (e + 1) ∣ n := ⟨c, by rw [hn_eq, hc, pow_succ]; ring⟩
      have h2 : e + 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization (by omega)).mp h1
      omega
    -- Every prime factor q of Φ equals p (since q ∣ n and m ∣ p - 1, and symmetrically m_q ∣ q - 1)
    have hall_eq_p : ∀ q : ℕ, q.Prime → q ∣ Φ → q = p := by
      intro q hq hqd
      have hqZ : (q : ℤ) ∣ homogCyclotomic n a b := Int.ofNat_dvd_left.mpr hqd
      have hqn : q ∣ n := by by_contra hnd; exact h_all ⟨q, hq, hqZ, hnd⟩
      by_contra hqp
      have hq_dvd_m : q ∣ m := by
        have hcop_q_pe : Nat.Coprime q (p ^ e) := (hq.coprime_iff_not_dvd.mpr fun h =>
          hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)).pow_right e
        exact hcop_q_pe.dvd_of_dvd_mul_left (by rwa [← hn_eq])
      have hq_lt_p : q < p := by
        have h1 : q ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) (dvd_trans hq_dvd_m hm_dvd)
        omega
      -- Symmetrically, p ∣ n / q^(v_q(n)) ∣ q - 1, so p < q, contradiction!
      have ⟨hmq_dvd, _⟩ := homogCyclotomic_dvd_index_props hb hab hcop hn hq hqZ hqn
      set eq_ := n.factorization q
      set mq := n / q ^ eq_
      have hn_eq_q : n = q ^ eq_ * mq := (Nat.mul_div_cancel' (Nat.ordProj_dvd n q)).symm
      have hp_dvd_mq : p ∣ mq := by
        have hcop_p_qe : Nat.Coprime p (q ^ eq_) := (hp.coprime_iff_not_dvd.mpr fun h =>
          hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm).pow_right eq_
        exact hcop_p_qe.dvd_of_dvd_mul_left (by rwa [← hn_eq_q])
      have hp_lt_q : p < q := by
        have h1 : p ≤ q - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) (dvd_trans hp_dvd_mq hmq_dvd)
        omega
      omega
    -- Since p is the unique prime factor of Φ and p^2 ∤ Φ, Φ ∣ p, so Φ ≤ p
    have hΦ_dvd_p : Φ ∣ p :=
      squarefree_dvd_of_prime_factors_dvd Φ p (by omega)
        (fun q hq hqd => by rw [hall_eq_p q hq hqd])
        (fun q hq hqd hq2 => by
          rw [hall_eq_p q hq hqd] at hq2
          exact hp2_ndvd (by simpa using Int.ofNat_dvd_left.mpr hq2))
    have hΦ_le_p : Φ ≤ p := Nat.le_of_dvd hp.pos hΦ_dvd_p
    -- Contradict p < Φ!
    by_cases hm1 : m = 1
    · have hΦ_gt : p < Φ := by
        have h1 := homogCyclotomic_prime_pow_gt_prime hb hab hp he_pos (by rw [hn_eq, hm1, mul_one] at hn; exact hn)
        simpa [Φ, hn_eq, hm1] using h1
      omega
    · have hp3 : 3 ≤ p := by
        by_contra hlt
        have hp2 : p = 2 := by have := hp.two_le; omega
        have hm_dvd1 : m ∣ 1 := by simpa [m, hp2] using hm_dvd
        exact hm1 (Nat.dvd_one.mp hm_dvd1)
      have hm_pos : 0 < m := by nlinarith [Nat.pow_pos hp.pos (n := e)]
      have hΦ_gt : p < Φ := by
        have h1 := homogCyclotomic_gt_prime_of_mul hb hab hp hp3 he_pos (by omega : 2 ≤ m) hp_ndvd_m hm_dvd
          (by rwa [← hn_eq])
        simpa [Φ, hn_eq] using h1
      omega
  obtain ⟨q, hq, hq_dvd_phi, hq_ndvd_n⟩ := hex_q
  exact ⟨q, isPrimitive_of_dvd_homog_not_dvd hb hab hcop (by omega) hq hq_dvd_phi hq_ndvd_n⟩

/-- Exact `n = 2` Zsigmondy characterization: for coprime `1 ≤ b < a`, `U_2(a + b, a * b) = a + b`
    has a primitive prime divisor if and only if `a + b` is NOT a power of `2`. -/
@[ualbf_core_theorem]
theorem zsigmondy_two_base_index_two_iff {a b : ℕ}
    (hb : 1 ≤ b) (_hab : b < a) (hcop : Nat.Coprime a b) :
    (∃ q : ℕ, IsPrimitivePrimeDivisor (a + b) (a * b) 2 q) ↔ ¬ (∃ k : ℕ, a + b = 2 ^ k) := by
  have hU2 : lucasU ((a : ℤ) + (b : ℤ)) ((a : ℤ) * (b : ℤ)) 2 = (a : ℤ) + (b : ℤ) := by
    simp [lucasU]
  have hD : lucasDisc ((a : ℤ) + (b : ℤ)) ((a : ℤ) * (b : ℤ)) = ((a : ℤ) - (b : ℤ)) ^ 2 := by
    unfold lucasDisc; ring
  constructor
  · rintro ⟨q, hq, hq_dvd, hq_ndvd_D, _⟩ ⟨k, hk⟩
    rw [hU2] at hq_dvd
    have hq_nat : q ∣ 2 ^ k := by rw [← hk]; exact_mod_cast hq_dvd
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq_nat)
    subst hq2
    have h2_ab : 2 ∣ a + b := by exact_mod_cast hq_dvd
    have h2_sub : (2 : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
      obtain ⟨c, hc⟩ := h2_ab
      have hcast : (a : ℤ) + (b : ℤ) = 2 * (c : ℤ) := by exact_mod_cast hc
      exact ⟨(c : ℤ) - (b : ℤ), by linarith⟩
    exact hq_ndvd_D (by rw [hD]; exact dvd_trans h2_sub (dvd_pow_self _ (by decide)))
  · intro hnot_pow2
    have hex_odd : ∃ q : ℕ, q.Prime ∧ q ∣ a + b ∧ q ≠ 2 := by
      by_contra h_all
      have hall2 : ∀ q : ℕ, q.Prime → q ∣ a + b → q = 2 := fun q hq hqd => by
        by_contra hq2; exact h_all ⟨q, hq, hqd, hq2⟩
      have hpow2 : ∀ m : ℕ, 0 < m → (∀ q : ℕ, q.Prime → q ∣ m → q = 2) → ∃ k : ℕ, m = 2 ^ k := by
        intro m; induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm hall
          by_cases hm1 : m = 1
          · exact ⟨0, by simp [hm1]⟩
          · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hm1
            rw [hall q hq hqd] at hqd
            obtain ⟨m', hm'⟩ := hqd
            obtain ⟨k, hk⟩ := ih m' (by omega) (by omega) fun r hr hrd => hall r hr (dvd_trans hrd ⟨2, by omega⟩)
            exact ⟨k + 1, by rw [hm', hk, pow_succ']⟩
      exact hnot_pow2 (hpow2 (a + b) (by omega) hall2)
    obtain ⟨q, hq, hq_dvd, hq_ne2⟩ := hex_odd
    refine ⟨q, hq, by rw [hU2]; exact_mod_cast hq_dvd, ?_, fun k hk1 hk2 => ?_⟩
    · rw [hD]
      intro hqD
      have hq_sub : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
        Int.ofNat_dvd_left.mpr (hq.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hqD))
      have hq_2a : (q : ℤ) ∣ 2 * (a : ℤ) := by
        have hsum : (q : ℤ) ∣ (a : ℤ) + (b : ℤ) := by exact_mod_cast hq_dvd
        have : 2 * (a : ℤ) = ((a : ℤ) + (b : ℤ)) + ((a : ℤ) - (b : ℤ)) := by ring
        rw [this]; exact dvd_add hsum hq_sub
      have hq_a : q ∣ a := (hq.dvd_mul.mp (by exact_mod_cast hq_2a)).resolve_left (fun h =>
        hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))
      have hq_b : q ∣ b := (Nat.dvd_add_right hq_a).mp hq_dvd
      exact hq.not_dvd_one (by rw [← hcop.gcd_eq_one]; exact Nat.dvd_gcd hq_a hq_b)
    · have hk_eq : k = 1 := by omega
      subst hk_eq; simp only [lucasU]
      intro hdvd; exact hq.not_dvd_one (Int.ofNat_dvd.mp hdvd)

/-- Mersenne-pair Zsigmondy corollary (`a = b + 1`, covering `σ(2^(2e)) = U_{2e+1}(3, 2)`). -/
@[ualbf_core_theorem]
theorem zsigmondy_mersenne_pair {b n : ℕ} (hb : 1 ≤ b) (hn : 3 ≤ n) (hne : ¬ (b = 1 ∧ n = 6)) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor ((b + 1 : ℕ) + b) ((b + 1 : ℕ) * b) n q ∧ q % n = 1 := by
  have hcop : Nat.Coprime (b + 1) b := by simp
  exact zsigmondy_two_base hb (by omega) hcop hn (fun ⟨_, hb1, hn6⟩ => hne ⟨hb1, hn6⟩)

/-! ### Backward-Compatible Split-Real BHV Theorems & Tail Bounds -/

/-- **Split-Real BHV Primitive Divisor Theorem (Generalized Two-Base Zsigmondy)**:
    Preserved with its original signature for full caller compatibility. -/
@[ualbf_core_theorem]
theorem bhv_split_real_primitive_divisor {a b n : ℕ}
    (hb : 1 ≤ b) (hab : b + 2 ≤ a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n) (hn_odd : Odd n) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor (a + b) (a * b) n q ∧ q % n = 1 :=
  zsigmondy_two_base hb (by omega) hcop hn (fun ⟨_, _, hn6⟩ => by obtain ⟨k, hk⟩ := hn_odd; omega)

private lemma lt_of_prime_mod_eq_one {q n : ℕ} (hq : q.Prime) (hmod : q % n = 1) : n < q := by
  by_contra hle
  rcases eq_or_lt_of_le (show q ≤ n by omega) with rfl | hlt
  · rw [Nat.mod_self] at hmod; omega
  · rw [Nat.mod_eq_of_lt hlt] at hmod; have := hq.two_le; omega

@[ualbf_core_theorem]
theorem bhv_split_real_fixed_support_bound {a b n : ℕ} {S : Finset ℕ}
    (hb : 1 ≤ b) (hab : b + 2 ≤ a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n) (hn_odd : Odd n)
    (hsupp : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU (a + b) (a * b) n → q ∈ S) :
    ∃ q ∈ S, IsPrimitivePrimeDivisor (a + b) (a * b) n q ∧ q % n = 1 ∧ n < q := by
  obtain ⟨q, hprim, hmod⟩ := bhv_split_real_primitive_divisor hb hab hcop hn hn_odd
  exact ⟨q, hsupp q hprim.1 hprim.2.1, hprim, hmod, lt_of_prime_mod_eq_one hprim.1 hmod⟩

@[ualbf_core_theorem]
theorem bhv_split_real_bounded_primes_tail_bound {a b n B : ℕ}
    (hb : 1 ≤ b) (hab : b + 2 ≤ a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n) (hn_odd : Odd n)
    (hbound : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU (a + b) (a * b) n → q ≤ B) :
    n < B := by
  obtain ⟨q, hprim, hmod⟩ := bhv_split_real_primitive_divisor hb hab hcop hn hn_odd
  exact lt_of_lt_of_le (lt_of_prime_mod_eq_one hprim.1 hmod) (hbound q hprim.1 hprim.2.1)

end NumberTheory.BHV
