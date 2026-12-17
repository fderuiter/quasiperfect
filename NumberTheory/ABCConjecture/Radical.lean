import NumberTheory.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radical Function & ABC Conjecture Core Bounds

Defines `radical`, the parameterized `@[conditional_hypothesis] ABCConjectureStatement`,
and conditional ABC bounds for `2m² + 1`.
-/

namespace NumberTheory.ABCConjecture

open Finset
open Nat

/-- radical of a natural number computed strictly using exact prime factorization. -/
def radical (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.primeFactors.prod id

/-- Parameterized ABC Conjecture Statement for given epsilon (ε > 0) and constant K_ε (K_ε > 0). -/
@[conditional_hypothesis]
def ABCConjectureStatement (ε : ℚ) (K : ℚ) : Prop :=
  ∀ (a b c : ℕ), a > 0 → b > 0 → Nat.Coprime a b → a + b = c →
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    (c : ℚ) ^ den ≤ K ^ den * (radical (a * b * c) : ℚ) ^ num

/-- The radical of any natural number divides the number itself. -/
lemma radical_dvd (n : ℕ) : radical n ∣ n := by
  by_cases hn : n = 0
  · subst hn
    simp [radical]
  · unfold radical
    rw [if_neg hn]
    exact Nat.prod_primeFactors_dvd n

/-- The radical of any positive natural number is positive. -/
lemma radical_pos {n : ℕ} (hn : 0 < n) : 0 < radical n :=
  Nat.pos_of_dvd_of_pos (radical_dvd n) hn

/-- The radical of any natural number is at most the number itself. -/
lemma radical_le_self (n : ℕ) : radical n ≤ n := by
  by_cases hn : n = 0
  · subst hn
    simp [radical]
  · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (radical_dvd n)

/-- Multiplicativity of `radical` on coprime natural numbers. -/
lemma radical_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    radical (a * b) = radical a * radical b := by
  by_cases ha : a = 0
  · subst ha
    simp [radical]
  · by_cases hb : b = 0
    · subst hb
      simp [radical]
    · have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      unfold radical
      rw [if_neg hab, if_neg ha, if_neg hb]
      rw [Nat.primeFactors_mul ha hb]
      exact Finset.prod_union (Nat.Coprime.disjoint_primeFactors h)

/-- Squaring does not change the radical of a natural number. -/
lemma radical_pow_two (n : ℕ) : radical (n ^ 2) = radical n := by
  by_cases hn : n = 0
  · subst hn
    simp [radical]
  · have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    unfold radical
    rw [if_neg hn2, if_neg hn]
    rw [Nat.primeFactors_pow n (by decide : 2 ≠ 0)]

/-- The radical of 2 is 2. -/
lemma radical_two : radical 2 = 2 := by
  unfold radical
  rw [if_neg (by decide : (2 : ℕ) ≠ 0)]
  rw [Nat.Prime.primeFactors Nat.prime_two]
  simp

/-- Exact radical decomposition for the ABC product `2 * m^2 * (2 * m^2 + 1)` when `m` is odd. -/
lemma radical_two_mul_sq_mul_succ {m : ℕ} (_hm : 0 < m) (h_odd : Odd m) :
    radical (2 * m ^ 2 * (2 * m ^ 2 + 1)) = 2 * radical m * radical (2 * m ^ 2 + 1) := by
  have h_cop_succ : Nat.Coprime (2 * m ^ 2) (2 * m ^ 2 + 1) := by
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have h_cop_two_m : Nat.Coprime 2 m := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    have hmod := Nat.odd_iff.mp h_odd
    omega
  have h_cop_two_m2 : Nat.Coprime 2 (m ^ 2) := Nat.Coprime.pow_right 2 h_cop_two_m
  rw [radical_mul_of_coprime h_cop_succ]
  rw [radical_mul_of_coprime h_cop_two_m2]
  rw [radical_two, radical_pow_two]

/-- For `0 < ε` and `ε < 1`, the cleared numerator of `1 + ε` satisfies `num < 2 * den`. -/
lemma one_add_eps_num_lt_two_mul_den {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 + ε).num.natAbs < 2 * (1 + ε).den := by
  have hq_pos : 0 < 1 + ε := by linarith
  have hq_lt : 1 + ε < 2 := by linarith
  have hden_pos : (0 : ℚ) < ((1 + ε).den : ℚ) := by exact_mod_cast (1 + ε).pos
  have hnum_pos : (0 : ℤ) < (1 + ε).num := Rat.num_pos.mpr hq_pos
  have h_natAbs_int : ((1 + ε).num.natAbs : ℤ) = (1 + ε).num :=
    Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have h_natAbs_eq : ((1 + ε).num.natAbs : ℚ) = ((1 + ε).num : ℚ) := by
    rw [← Int.cast_natCast, h_natAbs_int]
  have h_eq : ((1 + ε).num.natAbs : ℚ) = (1 + ε) * ((1 + ε).den : ℚ) := by
    have hne : ((1 + ε).den : ℚ) ≠ 0 := ne_of_gt hden_pos
    calc ((1 + ε).num.natAbs : ℚ)
        = ((1 + ε).num : ℚ) := h_natAbs_eq
      _ = ((1 + ε).num : ℚ) / ((1 + ε).den : ℚ) * ((1 + ε).den : ℚ) :=
          (div_mul_cancel₀ _ hne).symm
      _ = (1 + ε) * ((1 + ε).den : ℚ) := by rw [Rat.num_div_den]
  have h_lt_q : ((1 + ε).num.natAbs : ℚ) < (2 * (1 + ε).den : ℚ) := by
    rw [h_eq]
    nlinarith
  exact_mod_cast h_lt_q

/-- Pure rational ABC inequality on the coprime triple `(2 * m^2, 1, 2 * m^2 + 1)`
    for odd `m > 0`. -/
theorem abc_two_mul_sq_succ
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    {m : ℕ} (hm : 0 < m) (h_odd : Odd m) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    ((2 * m ^ 2 + 1 : ℕ) : ℚ) ^ den ≤
      K ^ den * 2 ^ num * (radical m : ℚ) ^ num * (radical (2 * m ^ 2 + 1) : ℚ) ^ num := by
  have ha : 2 * m ^ 2 > 0 := by positivity
  have hb : (1 : ℕ) > 0 := by decide
  have h_cop : Nat.Coprime (2 * m ^ 2) 1 := Nat.coprime_one_right _
  have h_sum : 2 * m ^ 2 + 1 = 2 * m ^ 2 + 1 := rfl
  have h_inst := h_abc (2 * m ^ 2) 1 (2 * m ^ 2 + 1) ha hb h_cop h_sum
  dsimp only at h_inst ⊢
  have h_rad : radical (2 * m ^ 2 * 1 * (2 * m ^ 2 + 1)) =
      2 * radical m * radical (2 * m ^ 2 + 1) := by
    rw [Nat.mul_one]
    exact radical_two_mul_sq_mul_succ hm h_odd
  rw [h_rad] at h_inst
  push_cast at h_inst ⊢
  calc ((2 : ℚ) * (m : ℚ) ^ 2 + 1) ^ (1 + ε).den
      ≤ K ^ (1 + ε).den * (2 * (radical m : ℚ) * (radical (2 * m ^ 2 + 1) : ℚ)) ^ (1 + ε).num.natAbs := h_inst
    _ = K ^ (1 + ε).den * 2 ^ (1 + ε).num.natAbs * (radical m : ℚ) ^ (1 + ε).num.natAbs *
        (radical (2 * m ^ 2 + 1) : ℚ) ^ (1 + ε).num.natAbs := by
      rw [mul_pow, mul_pow]
      ring

/-- Pure rational radical lower bound for `2 * m^2 + 1` under ABC with `0 < ε < 1`, `0 < K`,
    and odd `m > 0`, expressed with cleared integer exponents in `ℚ`. -/
theorem abc_two_mul_sq_succ_radical_lower_bound
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hK_pos : 0 < K)
    {m : ℕ} (hm : 0 < m) (h_odd : Odd m) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    2 ^ (2 * den) * ((m ^ 2 : ℕ) : ℚ) ^ (2 * den - num) ≤
      K ^ (2 * den) * 2 ^ (2 * num) * (radical (2 * m ^ 2 + 1) : ℚ) ^ (2 * num) := by
  dsimp only
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h_num_lt : num < 2 * den := one_add_eps_num_lt_two_mul_den hε_pos hε_lt
  have h_num_le : num ≤ 2 * den := le_of_lt h_num_lt
  have h_abc_m := abc_two_mul_sq_succ h_abc hm h_odd
  dsimp only at h_abc_m
  have h_lhs_le : (2 * ((m ^ 2 : ℕ) : ℚ)) ^ den ≤ ((2 * m ^ 2 + 1 : ℕ) : ℚ) ^ den := by
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
  have h_rad_m_le : (radical m : ℚ) ^ num ≤ (m : ℚ) ^ num := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast radical_le_self m
  have h_step1 :
      (2 * ((m ^ 2 : ℕ) : ℚ)) ^ den ≤
        K ^ den * 2 ^ num * (m : ℚ) ^ num * (radical (2 * m ^ 2 + 1) : ℚ) ^ num := by
    have h_rhs_le :
        K ^ den * 2 ^ num * (radical m : ℚ) ^ num * (radical (2 * m ^ 2 + 1) : ℚ) ^ num ≤
          K ^ den * 2 ^ num * (m : ℚ) ^ num * (radical (2 * m ^ 2 + 1) : ℚ) ^ num := by
      have hK_nn : 0 ≤ K ^ den := by positivity
      have h2_nn : (0 : ℚ) ≤ 2 ^ num := by positivity
      have hr_nn : (0 : ℚ) ≤ (radical (2 * m ^ 2 + 1) : ℚ) ^ num := by positivity
      have h1 : K ^ den * 2 ^ num * (radical m : ℚ) ^ num ≤ K ^ den * 2 ^ num * (m : ℚ) ^ num :=
        mul_le_mul_of_nonneg_left h_rad_m_le (mul_nonneg hK_nn h2_nn)
      exact mul_le_mul_of_nonneg_right h1 hr_nn
    exact le_trans h_lhs_le (le_trans h_abc_m h_rhs_le)
  have h_sq :
      ((2 * ((m ^ 2 : ℕ) : ℚ)) ^ den) ^ 2 ≤
        (K ^ den * 2 ^ num * (m : ℚ) ^ num * (radical (2 * m ^ 2 + 1) : ℚ) ^ num) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_step1 2
  have h_lhs_eq :
      ((2 * ((m ^ 2 : ℕ) : ℚ)) ^ den) ^ 2 =
        (2 ^ (2 * den) * ((m ^ 2 : ℕ) : ℚ) ^ (2 * den - num)) * ((m ^ 2 : ℕ) : ℚ) ^ num := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    rw [mul_comm den 2, mul_assoc]
    rw [← pow_add, Nat.sub_add_cancel h_num_le]
  have h_rhs_eq :
      (K ^ den * 2 ^ num * (m : ℚ) ^ num * (radical (2 * m ^ 2 + 1) : ℚ) ^ num) ^ 2 =
        (K ^ (2 * den) * 2 ^ (2 * num) * (radical (2 * m ^ 2 + 1) : ℚ) ^ (2 * num)) *
          ((m ^ 2 : ℕ) : ℚ) ^ num := by
    have hm_pow : ((m : ℚ) ^ num) ^ 2 = ((m ^ 2 : ℕ) : ℚ) ^ num := by
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [mul_pow, mul_pow, mul_pow, hm_pow]
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    rw [mul_comm den 2, mul_comm num 2]
    ring
  rw [h_lhs_eq, h_rhs_eq] at h_sq
  have hm_pos : (0 : ℚ) < ((m ^ 2 : ℕ) : ℚ) ^ num := by positivity
  exact le_of_mul_le_mul_right h_sq hm_pos

/-- Pure rational upper bound on `2 * m^2 + 1` under ABC when `m` and `2 * m^2 + 1`
    satisfy `(α, β)`-powerful radical bounds with `(1 + ε)(α + 2β) < 2`,
    retaining the sharp `2 ^ (num * p_a * q_b)` factor from `2 * m^2 ≤ 2 * m^2 + 1`. -/
@[ualbf_conjectural_theorem]
theorem abc_two_mul_sq_succ_powerful_bound
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (_hε_pos : 0 < ε) (hK_pos : 0 < K)
    {m p_a q_a p_b q_b : ℕ} (hm : 0 < m) (h_odd : Odd m)
    (h_rad_m : (radical m : ℚ) ^ q_a ≤ (m : ℚ) ^ p_a)
    (h_rad_c : (radical (2 * m ^ 2 + 1) : ℚ) ^ q_b ≤ ((2 * m ^ 2 + 1 : ℕ) : ℚ) ^ p_b)
    (h_exp : (1 + ε).num.natAbs * (p_a * q_b + 2 * p_b * q_a) < 2 * (1 + ε).den * q_a * q_b) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    let E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
    2 ^ (num * p_a * q_b) * ((2 * m ^ 2 + 1 : ℕ) : ℚ) ^ E_gap ≤
      (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) := by
  dsimp only
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  set C : ℕ := 2 * m ^ 2 + 1
  set E_lhs := 2 * den * q_a * q_b
  set E_rhs := num * (p_a * q_b + 2 * p_b * q_a)
  have h_abc_m := abc_two_mul_sq_succ h_abc hm h_odd
  dsimp only at h_abc_m
  have h_pow :
      ((C : ℚ) ^ den) ^ (2 * q_a * q_b) ≤
        (K ^ den * 2 ^ num * (radical m : ℚ) ^ num * (radical C : ℚ) ^ num) ^ (2 * q_a * q_b) :=
    pow_le_pow_left₀ (by positivity) h_abc_m (2 * q_a * q_b)
  have h_lhs_eq : ((C : ℚ) ^ den) ^ (2 * q_a * q_b) = (C : ℚ) ^ E_lhs := by
    rw [← pow_mul]
    congr 1
    ring
  have h_rhs_split :
      (K ^ den * 2 ^ num * (radical m : ℚ) ^ num * (radical C : ℚ) ^ num) ^ (2 * q_a * q_b) =
        (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
          ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b) *
          ((radical C : ℚ) ^ q_b) ^ (2 * num * q_a) := by
    have h1 : ((radical m : ℚ) ^ num) ^ (2 * q_a * q_b) =
        ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    have h2 : ((radical C : ℚ) ^ num) ^ (2 * q_a * q_b) =
        ((radical C : ℚ) ^ q_b) ^ (2 * num * q_a) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    rw [mul_pow, mul_pow, h1, h2]
  have h_two_m_le_C : 2 * (m : ℚ) ^ 2 ≤ (C : ℚ) := by
    have h_nat : 2 * m ^ 2 ≤ C := by omega
    exact_mod_cast h_nat
  have h_term_m :
      2 ^ (num * p_a * q_b) * ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b) ≤
        (C : ℚ) ^ (num * p_a * q_b) := by
    calc 2 ^ (num * p_a * q_b) * ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b)
        ≤ 2 ^ (num * p_a * q_b) * ((m : ℚ) ^ p_a) ^ (2 * num * q_b) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h_rad_m (2 * num * q_b)) (by positivity)
      _ = (2 * (m : ℚ) ^ 2) ^ (num * p_a * q_b) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          congr 2
          ring
      _ ≤ (C : ℚ) ^ (num * p_a * q_b) :=
          pow_le_pow_left₀ (by positivity) h_two_m_le_C (num * p_a * q_b)
  have h_term_C :
      ((radical C : ℚ) ^ q_b) ^ (2 * num * q_a) ≤ (C : ℚ) ^ (2 * num * p_b * q_a) := by
    calc ((radical C : ℚ) ^ q_b) ^ (2 * num * q_a)
        ≤ ((C : ℚ) ^ p_b) ^ (2 * num * q_a) :=
          pow_le_pow_left₀ (by positivity) h_rad_c (2 * num * q_a)
      _ = (C : ℚ) ^ (2 * num * p_b * q_a) := by
          rw [← pow_mul]
          congr 1
          ring
  have h_combined :
      2 ^ (num * p_a * q_b) * (C : ℚ) ^ E_lhs ≤
        (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) * (C : ℚ) ^ E_rhs := by
    have hK2_nn : (0 : ℚ) ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) := by positivity
    have h2_nn : (0 : ℚ) ≤ (2 : ℚ) ^ (num * p_a * q_b) := by positivity
    have h_mul0 :
        2 ^ (num * p_a * q_b) * (C : ℚ) ^ E_lhs ≤
          (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
            (2 ^ (num * p_a * q_b) * ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b)) *
            ((radical C : ℚ) ^ q_b) ^ (2 * num * q_a) := by
      rw [h_lhs_eq, h_rhs_split] at h_pow
      calc 2 ^ (num * p_a * q_b) * (C : ℚ) ^ E_lhs
          ≤ 2 ^ (num * p_a * q_b) *
              ((K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
                ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b) *
                ((radical C : ℚ) ^ q_b) ^ (2 * num * q_a)) :=
            mul_le_mul_of_nonneg_left h_pow h2_nn
        _ = (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
              (2 ^ (num * p_a * q_b) * ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b)) *
              ((radical C : ℚ) ^ q_b) ^ (2 * num * q_a) := by ring
    have h_mul1 :
        (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
            (2 ^ (num * p_a * q_b) * ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b)) ≤
          (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) * (C : ℚ) ^ (num * p_a * q_b) :=
      mul_le_mul_of_nonneg_left h_term_m hK2_nn
    have h_mul2 :
        (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
            (2 ^ (num * p_a * q_b) * ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b)) *
            ((radical C : ℚ) ^ q_b) ^ (2 * num * q_a) ≤
          (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) * (C : ℚ) ^ (num * p_a * q_b) *
            (C : ℚ) ^ (2 * num * p_b * q_a) :=
      mul_le_mul h_mul1 h_term_C (by positivity) (by positivity)
    have h_pow_sum :
        (C : ℚ) ^ (num * p_a * q_b) * (C : ℚ) ^ (2 * num * p_b * q_a) = (C : ℚ) ^ E_rhs := by
      rw [← pow_add]
      congr 1
      ring
    calc 2 ^ (num * p_a * q_b) * (C : ℚ) ^ E_lhs
        ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) * (C : ℚ) ^ (num * p_a * q_b) *
            (C : ℚ) ^ (2 * num * p_b * q_a) := le_trans h_mul0 h_mul2
      _ = (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) * (C : ℚ) ^ E_rhs := by
          rw [mul_assoc, h_pow_sum]
  have h_le : E_rhs ≤ E_lhs := le_of_lt h_exp
  have h_split_lhs : (C : ℚ) ^ E_lhs = (C : ℚ) ^ (E_lhs - E_rhs) * (C : ℚ) ^ E_rhs := by
    rw [← pow_add, Nat.sub_add_cancel h_le]
  rw [h_split_lhs, ← mul_assoc] at h_combined
  have hC_pos : (0 : ℚ) < (C : ℚ) ^ E_rhs := by
    have : (0 : ℚ) < (C : ℚ) := by positivity
    exact pow_pos this E_rhs
  exact le_of_mul_le_mul_right h_combined hC_pos


end NumberTheory.ABCConjecture
