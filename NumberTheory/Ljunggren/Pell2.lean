import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import NumberTheory.Basic

/-!
# Pell-Lucas Sequence for `H^2 - 2 P^2 = (-1)^n`

Auxiliary Pell-Lucas sequence `(pellH, pellP)` for the negative Pell equation
`x^2 - 2 a^2 = -1`, its descent theorem, and the exact factorizations of `pellH (2m + 1) + 1`
used in the elementary proof of Ljunggren's `n = 4` theorem.
-/

namespace NumberTheory.Ljunggren

/-- Half-Pell-Lucas sequence `H_n`: `H_0 = 1, H_1 = 1, H_{n+1} = H_n + 2 P_n`. -/
def pellH : ℕ → ℕ
  | 0 => 1
  | n + 1 => pellH n + 2 * pellP n
where
  /-- Pell sequence `P_n`: `P_0 = 0, P_1 = 1, P_{n+1} = H_n + P_n`. -/
  pellP : ℕ → ℕ
    | 0 => 0
    | n + 1 => pellH n + pellP n

/-- Pell sequence `P_n`. -/
def pellP : ℕ → ℕ := pellH.pellP

lemma pellH_zero : pellH 0 = 1 := rfl
lemma pellP_zero : pellP 0 = 0 := rfl
lemma pellH_succ (n : ℕ) : pellH (n + 1) = pellH n + 2 * pellP n := rfl
lemma pellP_succ (n : ℕ) : pellP (n + 1) = pellH n + pellP n := rfl

lemma pellHP_pos (n : ℕ) : 0 < pellH n ∧ (1 ≤ n → 0 < pellP n) := by
  induction n with
  | zero => simp [pellH_zero]
  | succ n ih =>
    rw [pellH_succ, pellP_succ]
    exact ⟨by omega, fun _ => by omega⟩

lemma pellHP_eq (n : ℕ) :
    (pellH n : ℤ) ^ 2 - 2 * (pellP n : ℤ) ^ 2 = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [pellH_zero, pellP_zero]
  | succ n ih =>
    rw [pellH_succ, pellP_succ]; push_cast
    rw [pow_succ]; linear_combination -ih

lemma pellHP_add (m n : ℕ) :
    pellH (m + n) = pellH m * pellH n + 2 * pellP m * pellP n ∧
    pellP (m + n) = pellH m * pellP n + pellP m * pellH n := by
  induction n with
  | zero => simp [pellH_zero, pellP_zero]
  | succ n ih =>
    rw [← Nat.add_assoc, pellH_succ, pellP_succ, pellH_succ, pellP_succ, ih.1, ih.2]
    constructor <;> ring

lemma pellH_odd (n : ℕ) : Odd (pellH n) := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    rw [pellH_succ]; obtain ⟨k, hk⟩ := ih; exact ⟨k + pellP n, by omega⟩

lemma pellP_parity (n : ℕ) : Even (pellP n) ↔ Even n := by
  induction n with
  | zero => simp [pellP_zero]
  | succ n ih =>
    rw [pellP_succ]
    have hH := pellH_odd n
    constructor
    · intro h
      have hP_odd : ¬ Even (pellP n) := by
        intro hP; obtain ⟨a, ha⟩ := hH; obtain ⟨b, hb⟩ := hP; obtain ⟨c, hc⟩ := h; omega
      have hn_odd : ¬ Even n := fun hn => hP_odd (ih.mpr hn)
      rcases Nat.even_or_odd n with he | ⟨k, hk⟩
      · exact False.elim (hn_odd he)
      · exact ⟨k + 1, by omega⟩
    · intro h
      have hn_odd : ¬ Even n := by obtain ⟨k, hk⟩ := h; rintro ⟨j, hj⟩; omega
      have hP_odd : Odd (pellP n) := by
        rcases Nat.even_or_odd (pellP n) with he | ho
        · exact False.elim (hn_odd (ih.mp he))
        · exact ho
      obtain ⟨a, ha⟩ := hH; obtain ⟨b, hb⟩ := hP_odd
      exact ⟨a + b + 1, by omega⟩

lemma pellHP_coprime (n : ℕ) : Nat.Coprime (pellH n) (pellP n) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  have hqH : (q : ℤ) ∣ (pellH n : ℤ) := Int.ofNat_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_left _ _))
  have hqP : (q : ℤ) ∣ (pellP n : ℤ) := Int.ofNat_dvd.mpr (dvd_trans hqd (Nat.gcd_dvd_right _ _))
  have hq1 : (q : ℤ) ∣ (-1 : ℤ) ^ n := by
    rw [← pellHP_eq n]
    exact dvd_sub (dvd_pow hqH (by decide)) (dvd_mul_of_dvd_right (dvd_pow hqP (by decide)) 2)
  have hq_nat : q ∣ 1 := by
    have := Int.natAbs_dvd_natAbs.mpr hq1
    simpa [Int.natAbs_pow] using this
  exact hq.not_dvd_one hq_nat

lemma pellHP_succ_coprime (n : ℕ) :
    Nat.Coprime (pellH n) (pellH (n + 1)) ∧ Nat.Coprime (pellP n) (pellP (n + 1)) := by
  constructor
  · rw [pellH_succ, Nat.coprime_self_add_right]
    have h2 : Nat.Coprime (pellH n) 2 :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by obtain ⟨k, hk⟩ := pellH_odd n; omega)).symm
    exact h2.mul_right (pellHP_coprime n)
  · rw [pellP_succ, Nat.coprime_add_self_right]
    exact (pellHP_coprime n).symm

/-- Descent for the negative Pell equation `x^2 - 2 a^2 = -1`:
    every positive solution `(x, a)` is `(pellH (2m + 1), pellP (2m + 1))`. -/
lemma neg_pell2_descent :
    ∀ (a x : ℕ), 0 < a → 0 < x → (x : ℤ) ^ 2 - 2 * (a : ℤ) ^ 2 = -1 →
      ∃ m : ℕ, x = pellH (2 * m + 1) ∧ a = pellP (2 * m + 1) := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro x ha hx heq
    by_cases ha1 : a = 1
    · subst ha1
      have hx1 : x = 1 := by
        have h1 : (x : ℤ) ^ 2 = 1 := by norm_num at heq; linarith
        have h2 : (x : ℤ) = 1 := by nlinarith
        omega
      exact ⟨0, by simp [hx1, pellH_succ, pellH_zero, pellP_zero], by simp [pellP_succ, pellH_zero, pellP_zero]⟩
    · have ha2 : 2 ≤ a := by omega
      have hx_gt_a : a < x := by nlinarith
      have h2x_lt_3a : 2 * x < 3 * a := by nlinarith
      have h4a_lt_3x : 4 * a < 3 * x := by nlinarith
      set x' := 3 * x - 4 * a
      set a' := 3 * a - 2 * x
      have hx'_pos : 0 < x' := by omega
      have ha'_pos : 0 < a' := by omega
      have ha'_lt : a' < a := by omega
      have heq' : (x' : ℤ) ^ 2 - 2 * (a' : ℤ) ^ 2 = -1 := by
        have hx'Z : (x' : ℤ) = 3 * (x : ℤ) - 4 * (a : ℤ) := by omega
        have ha'Z : (a' : ℤ) = 3 * (a : ℤ) - 2 * (x : ℤ) := by omega
        rw [hx'Z, ha'Z]; linear_combination heq
      obtain ⟨m, hmx, hma⟩ := ih a' ha'_lt x' ha'_pos hx'_pos heq'
      refine ⟨m + 1, ?_, ?_⟩
      · have hH2 : pellH 2 = 3 := by decide
        have hP2 : pellP 2 = 2 := by decide
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, (pellHP_add (2 * m + 1) 2).1, hH2, hP2, ← hmx, ← hma]
        omega
      · have hH2 : pellH 2 = 3 := by decide
        have hP2 : pellP 2 = 2 := by decide
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, (pellHP_add (2 * m + 1) 2).2, hH2, hP2, ← hmx, ← hma]
        omega

/-- Key identity 1: `pellH (4 * k + 1) + 1 = 2 * pellH (2 * k) * pellH (2 * k + 1)`. -/
lemma pellH_four_mul_add_one_add_one (k : ℕ) :
    pellH (4 * k + 1) + 1 = 2 * pellH (2 * k) * pellH (2 * k + 1) := by
  have hadd := (pellHP_add (2 * k) (2 * k + 1)).1
  rw [show 2 * k + (2 * k + 1) = 4 * k + 1 by omega] at hadd
  have heq := pellHP_eq (2 * k)
  have heven : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [heven] at heq
  have hZ : (pellH (4 * k + 1) : ℤ) + 1 = 2 * (pellH (2 * k) : ℤ) * (pellH (2 * k + 1) : ℤ) := by
    have haddZ : (pellH (4 * k + 1) : ℤ) =
        (pellH (2 * k) : ℤ) * (pellH (2 * k + 1) : ℤ) + 2 * (pellP (2 * k) : ℤ) * (pellP (2 * k + 1) : ℤ) := by
      exact_mod_cast hadd
    have hH1 : (pellH (2 * k + 1) : ℤ) = (pellH (2 * k) : ℤ) + 2 * (pellP (2 * k) : ℤ) := by
      exact_mod_cast pellH_succ (2 * k)
    have hP1 : (pellP (2 * k + 1) : ℤ) = (pellH (2 * k) : ℤ) + (pellP (2 * k) : ℤ) := by
      exact_mod_cast pellP_succ (2 * k)
    rw [haddZ, hH1, hP1]; linear_combination -heq
  exact_mod_cast hZ

/-- Key identity 2: `pellH (4 * k + 3) + 1 = 4 * pellP (2 * k + 1) * pellP (2 * k + 2)`. -/
lemma pellH_four_mul_add_three_add_one (k : ℕ) :
    pellH (4 * k + 3) + 1 = 4 * pellP (2 * k + 1) * pellP (2 * k + 2) := by
  have hadd := (pellHP_add (2 * k + 1) (2 * k + 2)).1
  rw [show (2 * k + 1) + (2 * k + 2) = 4 * k + 3 by omega] at hadd
  have heq := pellHP_eq (2 * k + 1)
  have hodd : (-1 : ℤ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hodd] at heq
  have hZ : (pellH (4 * k + 3) : ℤ) + 1 = 4 * (pellP (2 * k + 1) : ℤ) * (pellP (2 * k + 2) : ℤ) := by
    have haddZ : (pellH (4 * k + 3) : ℤ) =
        (pellH (2 * k + 1) : ℤ) * (pellH (2 * k + 2) : ℤ) + 2 * (pellP (2 * k + 1) : ℤ) * (pellP (2 * k + 2) : ℤ) := by
      exact_mod_cast hadd
    have hH1 : (pellH (2 * k + 2) : ℤ) = (pellH (2 * k + 1) : ℤ) + 2 * (pellP (2 * k + 1) : ℤ) := by
      exact_mod_cast pellH_succ (2 * k + 1)
    have hP1 : (pellP (2 * k + 2) : ℤ) = (pellH (2 * k + 1) : ℤ) + (pellP (2 * k + 1) : ℤ) := by
      exact_mod_cast pellP_succ (2 * k + 1)
    rw [haddZ, hH1, hP1]; linear_combination heq
  exact_mod_cast hZ

/-- For `k ≥ 1`, `pellH (2 * k)` is NEVER a perfect square. -/
lemma pellH_even_not_isSquare {k : ℕ} (hk : 1 ≤ k) : ¬ IsSquare (pellH (2 * k)) := by
  intro ⟨u, hu⟩
  have hu_sq : pellH (2 * k) = u ^ 2 := by rw [hu, sq]
  have hadd := (pellHP_add k k).1
  rw [show k + k = 2 * k by omega] at hadd
  have heq := pellHP_eq k
  rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have h1 : (-1 : ℤ) ^ k = 1 := by rw [hj, show j + j = 2 * j by omega, pow_mul]; norm_num
    rw [h1] at heq
    have hH2k : pellH (2 * k) = 4 * pellP k ^ 2 + 1 := by
      have hZ : (pellH (2 * k) : ℤ) = 4 * (pellP k : ℤ) ^ 2 + 1 := by
        have haddZ : (pellH (2 * k) : ℤ) = (pellH k : ℤ) * (pellH k : ℤ) + 2 * (pellP k : ℤ) * (pellP k : ℤ) := by
          exact_mod_cast hadd
        linear_combination haddZ + heq
      exact_mod_cast hZ
    have hP_pos : 0 < pellP k := (pellHP_pos k).2 hk
    have hlo : 2 * pellP k < u := by nlinarith
    have hhi : u < 2 * pellP k + 1 := by nlinarith
    omega
  · have h1 : (-1 : ℤ) ^ k = -1 := by rw [hj, pow_succ, pow_mul]; norm_num
    rw [h1] at heq
    have hH2k : pellH (2 * k) = 2 * pellH k ^ 2 + 1 := by
      have hZ : (pellH (2 * k) : ℤ) = 2 * (pellH k : ℤ) ^ 2 + 1 := by
        have haddZ : (pellH (2 * k) : ℤ) = (pellH k : ℤ) * (pellH k : ℤ) + 2 * (pellP k : ℤ) * (pellP k : ℤ) := by
          exact_mod_cast hadd
        linear_combination haddZ - heq
      exact_mod_cast hZ
    obtain ⟨t, ht⟩ := pellH_odd k
    have hmod4 : u ^ 2 % 4 = 3 := by
      rw [← hu_sq, hH2k, ht]
      have : 2 * (2 * t + 1) ^ 2 + 1 = 4 * (2 * t ^ 2 + 2 * t) + 3 := by ring
      rw [this]; omega
    have hu_cases : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
    rcases hu_cases with h | h | h | h <;> (rw [sq, Nat.mul_mod, h] at hmod4; norm_num at hmod4)

end NumberTheory.Ljunggren
