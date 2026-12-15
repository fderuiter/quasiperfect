import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import NumberTheory.Basic
import NumberTheory.Cyclotomic
import NumberTheory.Zsigmondy

/-!
# Lucas Sequences & Split-Real Bilu–Hanrot–Voutier (BHV) Primitive Divisors

Pure, upstreamable formalization of Lucas sequences `U_n(P, Q)` / `V_n(P, Q)`, their
divisibility and strong-divisibility (GCD) lattice, and primitive prime divisors for
split-real Lucas sequences `U_n(a + b, a * b) = (a^n - b^n) / (a - b)`, with ZERO
`IsQuasiperfect` hypotheses.

Note on general BHV (2001): the complex case (`D = P^2 - 4Q < 0`, `n > 30`) relies on
Baker's linear forms in logarithms, Thue equations, and modular curves not yet in Mathlib4.
This module delivers the complete zero-axiom, pure-kernel formalization of the general Lucas
divisibility/GCD lattice, the split-real BHV primitive divisor theorem (`b + 2 ≤ a`, odd `n ≥ 3`),
and fixed-support exponent-tail bounds.
-/

namespace UALBF.Pure.BHV

open UALBF UALBF.Pure.Cyclotomic UALBF.Pure.Zsigmondy
open Finset Nat Polynomial

/-! ### Part 1: General Lucas Sequences `U_n(P, Q)` and `V_n(P, Q)` -/

/-- Lucas sequence of the first kind: `U_0 = 0`, `U_1 = 1`, `U_{n+2} = P * U_{n+1} - Q * U_n`. -/
def lucasU (P Q : ℤ) : ℕ → ℤ
  | 0 => 0 | 1 => 1 | n + 2 => P * lucasU P Q (n + 1) - Q * lucasU P Q n

/-- Lucas sequence of the second kind: `V_0 = 2`, `V_1 = P`, `V_{n+2} = P * V_{n+1} - Q * V_n`. -/
def lucasV (P Q : ℤ) : ℕ → ℤ
  | 0 => 2 | 1 => P | n + 2 => P * lucasV P Q (n + 1) - Q * lucasV P Q n

/-- Discriminant `D = P^2 - 4Q` of the Lucas pair `(P, Q)`. -/
def lucasDisc (P Q : ℤ) : ℤ := P ^ 2 - 4 * Q

/-- A prime `q` is a primitive prime divisor of `U_n(P, Q)` if `q ∣ U_n(P, Q)`, `q ∤ D`,
    and `q ∤ U_k(P, Q)` for all `1 ≤ k < n`. -/
def IsPrimitivePrimeDivisor (P Q : ℤ) (n q : ℕ) : Prop :=
  q.Prime ∧ (q : ℤ) ∣ lucasU P Q n ∧ ¬ ((q : ℤ) ∣ lucasDisc P Q) ∧
    ∀ k, 1 ≤ k → k < n → ¬ ((q : ℤ) ∣ lucasU P Q k)

private lemma lucasUV_step (P Q : ℤ) (n : ℕ) :
    2 * lucasU P Q (n + 1) = P * lucasU P Q n + lucasV P Q n ∧
    2 * lucasV P Q (n + 1) = lucasDisc P Q * lucasU P Q n + P * lucasV P Q n := by
  induction n with
  | zero => simp [lucasU, lucasV, lucasDisc]; ring
  | succ n ih =>
    change 2 * (P * lucasU P Q (n + 1) - Q * lucasU P Q n) = _ ∧
           2 * (P * lucasV P Q (n + 1) - Q * lucasV P Q n) = _
    unfold lucasDisc at *
    constructor
    · have : 2 * (2 * (P * lucasU P Q (n + 1) - Q * lucasU P Q n)) =
          2 * (P * lucasU P Q (n + 1) + lucasV P Q (n + 1)) := by linear_combination P * ih.1 - ih.2
      linarith
    · have : 2 * (2 * (P * lucasV P Q (n + 1) - Q * lucasV P Q n)) =
          2 * ((P ^ 2 - 4 * Q) * lucasU P Q (n + 1) + P * lucasV P Q (n + 1)) := by
        linear_combination P * ih.2 - (P ^ 2 - 4 * Q) * ih.1
      linarith

/-- Fundamental Pell-like identity for Lucas sequences: `V_n^2 - D * U_n^2 = 4 * Q^n`. -/
@[ualbf_core_theorem]
theorem lucas_fundamental_identity (P Q : ℤ) (n : ℕ) :
    lucasV P Q n ^ 2 - lucasDisc P Q * lucasU P Q n ^ 2 = 4 * Q ^ n := by
  induction n with
  | zero => simp [lucasU, lucasV]
  | succ n ih =>
    have ⟨hU, hV⟩ := lucasUV_step P Q n
    have h4 : 4 * (lucasV P Q (n + 1) ^ 2 - lucasDisc P Q * lucasU P Q (n + 1) ^ 2) = 4 * (4 * Q ^ (n + 1)) := by
      rw [show 4 * (lucasV P Q (n + 1) ^ 2 - lucasDisc P Q * lucasU P Q (n + 1) ^ 2) =
          (2 * lucasV P Q (n + 1)) ^ 2 - lucasDisc P Q * (2 * lucasU P Q (n + 1)) ^ 2 by ring, hU, hV]
      unfold lucasDisc at *; rw [pow_succ]; linear_combination 4 * Q * ih
    linarith

/-- Addition formula for Lucas sequences: `U_{m + n + 1} = U_{m+1} U_{n+1} - Q U_m U_n`. -/
theorem lucasU_add_succ (P Q : ℤ) (m n : ℕ) :
    lucasU P Q (m + n + 1) = lucasU P Q (m + 1) * lucasU P Q (n + 1) - Q * lucasU P Q m * lucasU P Q n := by
  induction n generalizing m with
  | zero => simp [lucasU]
  | succ n ih => rw [show m + (n + 1) + 1 = (m + 1) + n + 1 by omega, ih (m + 1), lucasU, lucasU]; ring

/-- Divisibility property of Lucas sequences: `d ∣ n → U_d(P, Q) ∣ U_n(P, Q)`. -/
@[ualbf_core_theorem]
theorem lucasU_dvd_of_dvd (P Q : ℤ) {d n : ℕ} (h : d ∣ n) : lucasU P Q d ∣ lucasU P Q n := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp [lucasU]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [lucasU]
    · have hidx : d * (k + 1) = d * k + (d - 1) + 1 := by rw [mul_add, mul_one]; omega
      rw [hidx, lucasU_add_succ, show d - 1 + 1 = d by omega]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_refl _) _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ih Q) _)

/-- If `IsCoprime P Q`, then `U_n(P, Q)` is coprime to `Q` for all `n ≥ 1`. -/
theorem lucasU_coprime_Q {P Q : ℤ} (hcop : IsCoprime P Q) : ∀ n : ℕ, 1 ≤ n → IsCoprime (lucasU P Q n) Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 1 => simpa [lucasU] using isCoprime_one_left
    | n + 2 =>
      rw [lucasU]
      obtain ⟨a, b, hab⟩ := hcop.mul_left (ih (n + 1) (by omega) (by omega))
      exact ⟨a, b + a * lucasU P Q n, by linear_combination hab⟩

/-- If `IsCoprime P Q`, then consecutive terms `U_n(P, Q)` and `U_{n+1}(P, Q)` are coprime. -/
theorem lucasU_coprime_succ {P Q : ℤ} (hcop : IsCoprime P Q) (n : ℕ) :
    IsCoprime (lucasU P Q n) (lucasU P Q (n + 1)) := by
  induction n with
  | zero => simpa [lucasU] using isCoprime_one_right
  | succ n ih =>
    rw [lucasU]
    obtain ⟨a, b, hab⟩ := (lucasU_coprime_Q hcop (n + 1) (by omega)).symm.mul_left ih
    exact ⟨b + a * P, -a, by linear_combination hab⟩

/-- Strong divisibility (GCD) theorem for Lucas sequences: if `IsCoprime P Q`, then
    `gcd(|U_m(P, Q)|, |U_n(P, Q)|) = |U_{gcd(m, n)}(P, Q)|`. -/
@[ualbf_core_theorem]
theorem lucasU_gcd {P Q : ℤ} (hcop : IsCoprime P Q) (m n : ℕ) :
    Nat.gcd (lucasU P Q m).natAbs (lucasU P Q n).natAbs =
      (lucasU P Q (Nat.gcd m n)).natAbs := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases hn0 : n = 0
    · subst hn0; simp [lucasU]
    · have hdiv : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
      rw [Nat.gcd_comm m n, Nat.gcd_rec n m, Nat.gcd_comm (m % n) n,
          ← ih (m % n) (Nat.mod_lt m (Nat.pos_of_ne_zero hn0)) n]
      rw [Nat.gcd_comm (lucasU P Q n).natAbs]
      change Int.gcd (lucasU P Q m) (lucasU P Q n) = Int.gcd (lucasU P Q (m % n)) (lucasU P Q n)
      by_cases hr0 : m % n = 0
      · rw [hr0, lucasU, Int.gcd_zero_left]
        exact Nat.gcd_eq_right (Int.natAbs_dvd_natAbs.mpr (lucasU_dvd_of_dvd P Q (Nat.dvd_of_mod_eq_zero hr0)))
      · set r := m % n; set q := m / n
        have hadd : lucasU P Q m =
            lucasU P Q (n * q + 1) * lucasU P Q r - Q * lucasU P Q (n * q) * lucasU P Q (r - 1) := by
          rw [show m = (n * q) + (r - 1) + 1 by omega, lucasU_add_succ, show r - 1 + 1 = r by omega]
        have hdvd_nq : lucasU P Q n ∣ lucasU P Q (n * q) := lucasU_dvd_of_dvd P Q (dvd_mul_right n q)
        have hcop_nq : IsCoprime (lucasU P Q (n * q + 1)) (lucasU P Q n) := by
          obtain ⟨a, b, hab⟩ := (lucasU_coprime_succ hcop (n * q)).symm; obtain ⟨c, hc⟩ := hdvd_nq
          exact ⟨a, b * c, by rw [hc] at hab; linear_combination hab⟩
        apply Nat.dvd_antisymm
        · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
          have hd1 := Int.gcd_dvd_left (lucasU P Q m) (lucasU P Q n)
          have hd2 := Int.gcd_dvd_right (lucasU P Q m) (lucasU P Q n)
          have hd_prod : ((Int.gcd (lucasU P Q m) (lucasU P Q n) : ℕ) : ℤ) ∣
              lucasU P Q (n * q + 1) * lucasU P Q r := by
            rw [show lucasU P Q (n * q + 1) * lucasU P Q r =
                lucasU P Q m + Q * lucasU P Q (n * q) * lucasU P Q (r - 1) by linarith]
            exact dvd_add hd1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hd2 hdvd_nq) Q) _)
          have hd_cop : IsCoprime ((Int.gcd (lucasU P Q m) (lucasU P Q n) : ℕ) : ℤ) (lucasU P Q (n * q + 1)) := by
            obtain ⟨a, b, hab⟩ := hcop_nq; obtain ⟨c, hc⟩ := hd2
            exact ⟨b * c, a, by rw [hc] at hab; linear_combination hab⟩
          exact Int.ofNat_dvd_left.mp (hd_cop.dvd_of_dvd_mul_left hd_prod)
        · apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
          have hd1 := Int.gcd_dvd_left (lucasU P Q r) (lucasU P Q n)
          have hd2 := Int.gcd_dvd_right (lucasU P Q r) (lucasU P Q n)
          exact Int.ofNat_dvd_left.mp (by
            rw [hadd]
            exact dvd_sub (dvd_mul_of_dvd_right hd1 _)
              (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans hd2 hdvd_nq) Q) _))

/-! ### Part 2: Split-Real Lucas Sequences & Homogenized Cyclotomic Polynomials -/

/-- For split-real parameters `P = a + b`, `Q = a * b`, `(a - b) * U_n(a + b, a * b) = a^n - b^n`. -/
theorem lucasU_split_eq (a b : ℤ) (n : ℕ) : (a - b) * lucasU (a + b) (a * b) n = a ^ n - b ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => simp [lucasU]
    | n + 2 => rw [lucasU]; linear_combination (a + b) * ih (n + 1) (by omega) - a * b * ih n (by omega)

/-- Homogenized `n`-th cyclotomic polynomial evaluated at `(a, b)`: `Φ_n(a, b)`. -/
noncomputable def homogCyclotomic (n : ℕ) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (n.totient + 1), (cyclotomic n ℤ).coeff i * a ^ i * b ^ (n.totient - i)

private lemma homogCyclotomic_cast_rat (n : ℕ) (a b : ℤ) (hb : b ≠ 0) :
    (homogCyclotomic n a b : ℚ) =
      (b : ℚ) ^ n.totient * eval ((a : ℚ) / (b : ℚ)) (cyclotomic n ℚ) := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  rw [eval_eq_sum_range, natDegree_cyclotomic n ℚ, Finset.mul_sum]
  unfold homogCyclotomic; push_cast
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ n.totient := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hcoeff : ((cyclotomic n ℤ).coeff i : ℚ) = (cyclotomic n ℚ).coeff i := by
    rw [← Polynomial.map_cyclotomic n (Int.castRingHom ℚ), Polynomial.coeff_map]; rfl
  rw [hcoeff, div_pow, show (b : ℚ) ^ n.totient = (b : ℚ) ^ (n.totient - i) * (b : ℚ) ^ i by
    rw [← pow_add, Nat.sub_add_cancel hi_le]]
  field_simp [hbQ]

/-- Product identity: `∏_{d ∣ n} Φ_d(a, b) = a^n - b^n` for `n > 0` and `b ≠ 0`. -/
theorem prod_homogCyclotomic_eq_sub {n : ℕ} (hn : 0 < n) {a b : ℤ} (hb : b ≠ 0) :
    ∏ d ∈ n.divisors, homogCyclotomic d a b = a ^ n - b ^ n := by
  have hbQ : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have hQ : ((∏ d ∈ n.divisors, homogCyclotomic d a b : ℤ) : ℚ) = ((a ^ n - b ^ n : ℤ) : ℚ) := by
    push_cast
    rw [Finset.prod_congr rfl fun d _ => homogCyclotomic_cast_rat d a b hb,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient n]
    have hprod := congr_arg (eval ((a : ℚ) / (b : ℚ))) (prod_cyclotomic_eq_X_pow_sub_one hn ℚ)
    simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one] at hprod
    rw [hprod, div_pow]; field_simp [hbQ]
  exact_mod_cast hQ

private lemma homogCyclotomic_dvd_sub {n : ℕ} (hn : 0 < n) {a b : ℤ} (hb : b ≠ 0) :
    homogCyclotomic n a b ∣ a ^ n - b ^ n := by
  rw [← prod_homogCyclotomic_eq_sub hn hb]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨dvd_refl n, hn.ne'⟩)

/-- Size lower bound: for `b ≥ 1`, `a ≥ b + 2`, and odd `n ≥ 3`, `n < |Φ_n(a, b)|`. -/
private lemma homogCyclotomic_gt_index {a b n : ℕ}
    (hb : 1 ≤ b) (hab : b + 2 ≤ a) (hn : 3 ≤ n) (hn_odd : Odd n) :
    n < (homogCyclotomic n a b).natAbs := by
  have hb0 : (b : ℤ) ≠ 0 := by omega
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have hC : ((homogCyclotomic n a b : ℤ) : ℂ) =
      (b : ℂ) ^ n.totient * eval ((a : ℂ) / (b : ℂ)) (cyclotomic n ℂ) := by
    have h1 := congr_arg (algebraMap ℚ ℂ) (homogCyclotomic_cast_rat n a b hb0)
    simp only [map_intCast, map_mul, map_pow] at h1
    rw [h1]; congr 1
    rw [← Polynomial.map_cyclotomic n (algebraMap ℚ ℂ), Polynomial.eval_map,
        Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    simp
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / n)) n :=
    Complex.isPrimitiveRoot_exp n (by omega)
  have hcyc := Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hprim
  have hcard : (primitiveRoots n ℂ).card = n.totient := hprim.card_primitiveRoots
  rw [hcyc, eval_prod] at hC
  have hprod_eq : ((homogCyclotomic n a b : ℤ) : ℂ) = ∏ ζ ∈ primitiveRoots n ℂ, ((a : ℂ) - ζ * (b : ℂ)) := by
    rw [hC, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ζ _ => ?_; simp only [eval_sub, eval_X, eval_C]; field_simp [hbC]
  have hnorm_ge : ((2 : ℝ) ^ n.totient) ≤ ‖((homogCyclotomic n a b : ℤ) : ℂ)‖ := by
    rw [hprod_eq, norm_prod, ← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun ζ hζ => ?_
    have hζ_norm : ‖ζ‖ = 1 :=
      (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega : n ≠ 0)).mp
        (by rw [← norm_pow, ((mem_primitiveRoots (by omega : 0 < n)).mp hζ).pow_eq_one, norm_one])
    have htri : (a : ℝ) - (b : ℝ) ≤ ‖(a : ℂ) - ζ * (b : ℂ)‖ := by
      calc (a : ℝ) - (b : ℝ) = ‖(a : ℂ)‖ - ‖ζ * (b : ℂ)‖ := by
            rw [norm_mul, hζ_norm, one_mul, Complex.norm_natCast, Complex.norm_natCast]
        _ ≤ ‖(a : ℂ) - ζ * (b : ℂ)‖ := norm_sub_norm_le _ _
    have h2le : (2 : ℝ) ≤ (a : ℝ) - (b : ℝ) := by
      have : (b : ℝ) + 2 ≤ (a : ℝ) := by exact_mod_cast hab
      linarith
    exact le_trans h2le htri
  have hnat_ge : 2 ^ n.totient ≤ (homogCyclotomic n a b).natAbs := by
    rw [show ‖((homogCyclotomic n a b : ℤ) : ℂ)‖ = ((homogCyclotomic n a b).natAbs : ℝ) by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp] at hnorm_ge
    exact_mod_cast hnorm_ge
  have hodd_mod : n % 2 = 1 := Nat.odd_iff.mp hn_odd
  have hn_le : n ≤ 2 ^ n.totient := two_pow_totient_ge_of_odd_all n hodd_mod
  obtain ⟨t, ht⟩ := dvd_pow_self 2 (Nat.totient_pos.mpr (by omega : 0 < n)).ne'
  omega

/-! ### Part 3: Split-Real BHV Primitive Divisor Theorem -/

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

private lemma homogCyclotomic_val_one_of_dvd_index {a b n q : ℕ}
    (hb : 1 ≤ b) (hab : b < a) (hcop : Nat.Coprime a b) (hn_odd : Odd n) (hn : 3 ≤ n)
    (hq : q.Prime) (hdvd_phi : (q : ℤ) ∣ homogCyclotomic n a b) (hqn : q ∣ n) :
    ¬ ((q : ℤ) ^ 2 ∣ homogCyclotomic n a b) := by
  have hq_odd : q ≠ 2 := by rintro rfl; obtain ⟨t, ht⟩ := hn_odd; obtain ⟨c, hc⟩ := hqn; omega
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
  exact fun hq2_dvd => homog_prime_val_one hq hq_odd hq_dvd_ak_bk
    (fun h => hqb (hq.dvd_of_dvd_pow (by exact_mod_cast h))) (dvd_trans hq2_dvd hphi_dvd)

/-- **Split-Real BHV Primitive Divisor Theorem (Generalized Two-Base Zsigmondy)**:
    For coprime integers `a, b` with `1 ≤ b`, `b + 2 ≤ a`, and odd `n ≥ 3`, the split-real
    Lucas number `U_n(a + b, a * b) = (a^n - b^n)/(a - b)` has a primitive prime divisor
    `q ≡ 1 (mod n)`. -/
@[ualbf_core_theorem]
theorem bhv_split_real_primitive_divisor {a b n : ℕ}
    (hb : 1 ≤ b) (hab : b + 2 ≤ a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n) (hn_odd : Odd n) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor (a + b) (a * b) n q ∧ q % n = 1 := by
  set Φ := (homogCyclotomic n a b).natAbs
  have hΦ_gt_n : n < Φ := homogCyclotomic_gt_index hb hab hn hn_odd
  have hex_q : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ homogCyclotomic n a b ∧ ¬ (q ∣ n) := by
    by_contra h_all
    have h_dvd_n : ∀ q : ℕ, q.Prime → q ∣ Φ → q ∣ n := fun q hq hqd => by
      by_contra hnd; exact h_all ⟨q, hq, Int.ofNat_dvd_left.mpr hqd, hnd⟩
    have h_sq : ∀ q : ℕ, q.Prime → q ∣ Φ → ¬ (q ^ 2 ∣ Φ) := fun q hq hqd hq2 => by
      have hqZ : (q : ℤ) ∣ homogCyclotomic n a b := Int.ofNat_dvd_left.mpr hqd
      have hq2Z : (q : ℤ) ^ 2 ∣ homogCyclotomic n a b := by
        simpa using Int.ofNat_dvd_left.mpr hq2
      exact homogCyclotomic_val_one_of_dvd_index hb (by omega) hcop hn_odd hn hq hqZ (h_dvd_n q hq hqd) hq2Z
    have hΦ_le_n : Φ ≤ n := Nat.le_of_dvd (by omega) (squarefree_dvd_of_prime_factors_dvd Φ n (by omega) h_dvd_n h_sq)
    omega
  obtain ⟨q, hq, hq_dvd_phi, hq_ndvd_n⟩ := hex_q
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
  exact ⟨q, ⟨hq, hq_dvd_Un, hq_ndvd_disc, fun k hk1 hkn hdvd =>
    hnot_sub k hk1 hkn (by rw [← lucasU_split_eq]; exact dvd_mul_of_dvd_right hdvd _)⟩, hq_mod⟩

/-! ### Part 4: Fixed-Support Exponent-Tail Finiteness Bounds -/

private lemma lt_of_prime_mod_eq_one {q n : ℕ} (hq : q.Prime) (hmod : q % n = 1) : n < q := by
  by_contra hle
  rcases eq_or_lt_of_le (show q ≤ n by omega) with rfl | hlt
  · rw [Nat.mod_self] at hmod; omega
  · rw [Nat.mod_eq_of_lt hlt] at hmod; have := hq.two_le; omega

/-- Fixed-support exponent-tail bound for split-real Lucas sequences:
    if every prime factor of `|U_n(a + b, a * b)|` lies in a finite set `S`, then `S` contains
    a primitive prime divisor `q ≡ 1 (mod n)` with `n < q`. -/
@[ualbf_core_theorem]
theorem bhv_split_real_fixed_support_bound {a b n : ℕ} {S : Finset ℕ}
    (hb : 1 ≤ b) (hab : b + 2 ≤ a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n) (hn_odd : Odd n)
    (hsupp : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU (a + b) (a * b) n → q ∈ S) :
    ∃ q ∈ S, IsPrimitivePrimeDivisor (a + b) (a * b) n q ∧ q % n = 1 ∧ n < q := by
  obtain ⟨q, hprim, hmod⟩ := bhv_split_real_primitive_divisor hb hab hcop hn hn_odd
  exact ⟨q, hsupp q hprim.1 hprim.2.1, hprim, hmod, lt_of_prime_mod_eq_one hprim.1 hmod⟩

/-- Bounded-prime-support tail exclusion: if every prime factor of `|U_n(a + b, a * b)|`
    is `≤ B`, then `n < B` (eliminating infinite exponent tails `n → ∞`). -/
@[ualbf_core_theorem]
theorem bhv_split_real_bounded_primes_tail_bound {a b n B : ℕ}
    (hb : 1 ≤ b) (hab : b + 2 ≤ a) (hcop : Nat.Coprime a b) (hn : 3 ≤ n) (hn_odd : Odd n)
    (hbound : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU (a + b) (a * b) n → q ≤ B) :
    n < B := by
  obtain ⟨q, hprim, hmod⟩ := bhv_split_real_primitive_divisor hb hab hcop hn hn_odd
  exact lt_of_lt_of_le (lt_of_prime_mod_eq_one hprim.1 hmod) (hbound q hprim.1 hprim.2.1)

/-- Connection between `σ(p^(2e))` and the split-real Lucas sequence `U_{2e+1}(p + 1, p)`. -/
theorem sigma_prime_pow_eq_lucasU {p e : ℕ} (hp : p.Prime) :
    (sigma (p ^ (2 * e)) : ℤ) = lucasU ((p : ℤ) + 1) (p : ℤ) (2 * e + 1) := by
  have hgeom : (p - 1) * sigma (p ^ (2 * e)) = p ^ (2 * e + 1) - 1 := by
    unfold sigma; rw [Nat.sum_divisors_prime_pow hp]
    have h1 := UALBF.Pure.Arithmetic.nat_geom_sum p (2 * e + 1) hp.one_lt.le
    have h2 : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ p hp.pos; omega
  have hsplit := lucasU_split_eq (p : ℤ) 1 (2 * e + 1); simp only [mul_one, one_pow] at hsplit
  have hgeomZ : ((p : ℤ) - 1) * (sigma (p ^ (2 * e)) : ℤ) = (p : ℤ) ^ (2 * e + 1) - 1 := by
    have hZ : ((p - 1 : ℕ) : ℤ) * (sigma (p ^ (2 * e)) : ℤ) = ((p ^ (2 * e + 1) - 1 : ℕ) : ℤ) := by exact_mod_cast hgeom
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_sub (Nat.one_le_pow _ p hp.pos)] at hZ; simpa using hZ
  exact mul_left_cancel₀ (by have := hp.two_le; omega : (p : ℤ) - 1 ≠ 0) (by linarith)

end UALBF.Pure.BHV
