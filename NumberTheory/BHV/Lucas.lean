import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import NumberTheory.Basic
import NumberTheory.Arithmetic

/-!
# General Lucas Sequences `U_n(P, Q)` and `V_n(P, Q)`

Pure, upstreamable formalization of general Lucas sequences `U_n(P, Q)` and `V_n(P, Q)`,
their fundamental Pell-like identity `V_n^2 - D * U_n^2 = 4 * Q^n`, addition formulas,
strong-divisibility (GCD) lattice, and split-real connection `(a - b) * U_n(a + b, ab) = a^n - b^n`.

ZERO `IsQuasiperfect` hypotheses.
-/

namespace NumberTheory.BHV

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

lemma lucasUV_step (P Q : ℤ) (n : ℕ) :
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

/-- Doubling formula: `U_{2n} = U_n * V_n`. -/
theorem lucasU_two_mul (P Q : ℤ) (n : ℕ) :
    lucasU P Q (2 * n) = lucasU P Q n * lucasV P Q n := by
  cases n with
  | zero => simp [lucasU, lucasV]
  | succ n =>
    have hadd := lucasU_add_succ P Q (n + 1) n
    rw [show n + 1 + n + 1 = 2 * (n + 1) by omega] at hadd
    have hU2 := (lucasUV_step P Q (n + 1)).1
    have hrec : lucasU P Q (n + 1 + 1) = P * lucasU P Q (n + 1) - Q * lucasU P Q n := rfl
    have hdiff : lucasU P Q (n + 1 + 1) = lucasV P Q (n + 1) + Q * lucasU P Q n := by linarith
    rw [hadd, hdiff]; ring

/-- Sign symmetry: `U_n(-P, Q) = (-1)^(n - 1) * U_n(P, Q)` for `n ≥ 1` (and `0` at `n = 0`). -/
theorem lucasU_neg_P (P Q : ℤ) (n : ℕ) :
    lucasU (-P) Q n = (-1 : ℤ) ^ (n + 1) * lucasU P Q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [lucasU]
    | 1 => simp [lucasU]
    | n + 2 =>
      rw [lucasU, lucasU, ih (n + 1) (by omega), ih n (by omega)]
      rw [pow_succ (-1 : ℤ) (n + 2), pow_succ (-1 : ℤ) (n + 1)]
      ring

theorem lucasDisc_neg_P (P Q : ℤ) : lucasDisc (-P) Q = lucasDisc P Q := by
  unfold lucasDisc; ring

theorem isPrimitivePrimeDivisor_neg_P {P Q : ℤ} {n q : ℕ} :
    IsPrimitivePrimeDivisor (-P) Q n q ↔ IsPrimitivePrimeDivisor P Q n q := by
  unfold IsPrimitivePrimeDivisor
  rw [lucasDisc_neg_P]
  have hdvd_iff : ∀ k : ℕ, ((q : ℤ) ∣ lucasU (-P) Q k) ↔ ((q : ℤ) ∣ lucasU P Q k) := fun k => by
    rw [lucasU_neg_P]
    constructor
    · intro h
      have hmul := dvd_mul_of_dvd_right h ((-1 : ℤ) ^ (k + 1))
      have hsq : (-1 : ℤ) ^ (k + 1) * (-1 : ℤ) ^ (k + 1) = 1 := by
        rw [← mul_pow]; norm_num
      rwa [← mul_assoc, hsq, one_mul] at hmul
    · intro h; exact dvd_mul_of_dvd_right h _
  simp [hdvd_iff]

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

/-- For split-real parameters `P = a + b`, `Q = a * b`, `(a - b) * U_n(a + b, a * b) = a^n - b^n`. -/
theorem lucasU_split_eq (a b : ℤ) (n : ℕ) : (a - b) * lucasU (a + b) (a * b) n = a ^ n - b ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => simp [lucasU]
    | n + 2 => rw [lucasU]; linear_combination (a + b) * ih (n + 1) (by omega) - a * b * ih n (by omega)

/-- Connection between `σ(p^(2e))` and the split-real Lucas sequence `U_{2e+1}(p + 1, p)`. -/
theorem sigma_prime_pow_eq_lucasU {p e : ℕ} (hp : p.Prime) :
    (sigma (p ^ (2 * e)) : ℤ) = lucasU ((p : ℤ) + 1) (p : ℤ) (2 * e + 1) := by
  have hgeom : (p - 1) * sigma (p ^ (2 * e)) = p ^ (2 * e + 1) - 1 := by
    unfold sigma; rw [Nat.sum_divisors_prime_pow hp]
    have h1 := NumberTheory.Arithmetic.nat_geom_sum p (2 * e + 1) hp.one_lt.le
    have h2 : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ p hp.pos; omega
  have hsplit := lucasU_split_eq (p : ℤ) 1 (2 * e + 1); simp only [mul_one, one_pow] at hsplit
  have hgeomZ : ((p : ℤ) - 1) * (sigma (p ^ (2 * e)) : ℤ) = (p : ℤ) ^ (2 * e + 1) - 1 := by
    have hZ : ((p - 1 : ℕ) : ℤ) * (sigma (p ^ (2 * e)) : ℤ) = ((p ^ (2 * e + 1) - 1 : ℕ) : ℤ) := by exact_mod_cast hgeom
    rw [Nat.cast_sub hp.one_lt.le, Nat.cast_sub (Nat.one_le_pow _ p hp.pos)] at hZ; simpa using hZ
  exact mul_left_cancel₀ (by have := hp.two_le; omega : (p : ℤ) - 1 ≠ 0) (by linarith)

end NumberTheory.BHV
