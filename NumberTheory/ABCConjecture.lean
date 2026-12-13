import NumberTheory.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace UALBF.Pure.ABCConjecture

open Finset
open Nat
open UALBF

/-- radical of a natural number computed strictly using exact prime factorization. -/
def radical (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.primeFactors.prod id

/-- Parameterized ABC Conjecture Statement for given epsilon (ε > 0) and constant K_ε (K_ε > 0). -/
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

/-! ### Exact `e`-th Root Floor Extraction in `ℚ` -/

/-- Binary-search helper finding the largest `r ∈ [lo, hi)` with `(r : ℚ) ^ e ≤ B`. -/
def natRootFloorAux (e : ℕ) (B : ℚ) (lo hi : ℕ) : ℕ :=
  if h : lo + 1 < hi then
    let mid := (lo + hi) / 2
    if (mid : ℚ) ^ e ≤ B then
      natRootFloorAux e B mid hi
    else
      natRootFloorAux e B lo mid
  else
    lo
termination_by hi - lo
decreasing_by all_goals omega

private lemma natRootFloorAux_spec (e : ℕ) (B : ℚ) (lo hi : ℕ)
    (hlt : lo < hi) (hlo : (lo : ℚ) ^ e ≤ B) (hhi : B < (hi : ℚ) ^ e) :
    ((natRootFloorAux e B lo hi : ℕ) : ℚ) ^ e ≤ B ∧
      B < ((natRootFloorAux e B lo hi + 1 : ℕ) : ℚ) ^ e := by
  rw [natRootFloorAux]
  by_cases h1 : lo + 1 < hi
  · rw [dif_pos h1]
    by_cases h2 : (((lo + hi) / 2 : ℕ) : ℚ) ^ e ≤ B
    · rw [if_pos h2]
      have hmid_lt : (lo + hi) / 2 < hi := by omega
      exact natRootFloorAux_spec e B ((lo + hi) / 2) hi hmid_lt h2 hhi
    · rw [if_neg h2]
      have hlo_lt : lo < (lo + hi) / 2 := by omega
      exact natRootFloorAux_spec e B lo ((lo + hi) / 2) hlo_lt hlo (lt_of_not_ge h2)
  · rw [dif_neg h1]
    have hhi_eq : hi = lo + 1 := by omega
    subst hhi_eq
    exact ⟨hlo, hhi⟩
termination_by hi - lo
decreasing_by all_goals omega

/-- Exact integer `e`-th root floor `⌊B^(1/e)⌋` for `e > 0` and `B ≥ 0` in `ℚ`,
    computed via binary search on `[0, ⌊B⌋₊ + 1)` without real logarithms. -/
def natRootFloor (e : ℕ) (B : ℚ) : ℕ :=
  if 0 < e ∧ 0 ≤ B then
    natRootFloorAux e B 0 (Nat.floor B + 1)
  else
    0

/-- For `e > 0` and `B ≥ 0`, `(natRootFloor e B) ^ e ≤ B < (natRootFloor e B + 1) ^ e`. -/
@[ualbf_core_theorem]
theorem natRootFloor_spec {e : ℕ} {B : ℚ} (he : 0 < e) (hB : 0 ≤ B) :
    ((natRootFloor e B : ℕ) : ℚ) ^ e ≤ B ∧
      B < ((natRootFloor e B + 1 : ℕ) : ℚ) ^ e := by
  unfold natRootFloor
  rw [if_pos ⟨he, hB⟩]
  have hlo : ((0 : ℕ) : ℚ) ^ e ≤ B := by
    simp only [Nat.cast_zero, zero_pow (Nat.ne_of_gt he)]
    exact hB
  have hhi_base : B < ((Nat.floor B + 1 : ℕ) : ℚ) := by
    push_cast
    exact Nat.lt_floor_add_one B
  have hhi_ge_one : (1 : ℚ) ≤ ((Nat.floor B + 1 : ℕ) : ℚ) := by
    exact_mod_cast (Nat.succ_pos (Nat.floor B))
  have hhi : B < ((Nat.floor B + 1 : ℕ) : ℚ) ^ e := by
    calc B < ((Nat.floor B + 1 : ℕ) : ℚ) := hhi_base
      _ = ((Nat.floor B + 1 : ℕ) : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ ((Nat.floor B + 1 : ℕ) : ℚ) ^ e := pow_le_pow_right₀ hhi_ge_one he
  exact natRootFloorAux_spec e B 0 (Nat.floor B + 1) (Nat.succ_pos _) hlo hhi

/-- Exact `e`-th root extraction: if `0 < e` and `(C : ℚ) ^ e ≤ B`, then `C ≤ natRootFloor e B`. -/
@[ualbf_core_theorem]
theorem le_natRootFloor_of_pow_le {C e : ℕ} {B : ℚ} (he : 0 < e) (hpow : (C : ℚ) ^ e ≤ B) :
    C ≤ natRootFloor e B := by
  have hB : 0 ≤ B := le_trans (by positivity) hpow
  have hlt := (natRootFloor_spec he hB).2
  by_contra h_not
  have hge : natRootFloor e B + 1 ≤ C := by omega
  have hge_q : ((natRootFloor e B + 1 : ℕ) : ℚ) ≤ (C : ℚ) := by exact_mod_cast hge
  have hpow_ge : ((natRootFloor e B + 1 : ℕ) : ℚ) ^ e ≤ (C : ℚ) ^ e :=
    pow_le_pow_left₀ (by positivity) hge_q e
  linarith

/-- Upper bound certification for `natRootFloor`: if `0 < e`, `0 ≤ B`, and
    `B < (M + 1 : ℚ) ^ e`, then `natRootFloor e B ≤ M`. -/
@[ualbf_core_theorem]
theorem natRootFloor_le_of_lt_pow {M e : ℕ} {B : ℚ}
    (he : 0 < e) (hB : 0 ≤ B) (hlt : B < ((M + 1 : ℕ) : ℚ) ^ e) :
    natRootFloor e B ≤ M := by
  have hle := (natRootFloor_spec he hB).1
  by_contra h_not
  have hge : M + 1 ≤ natRootFloor e B := by omega
  have hge_q : ((M + 1 : ℕ) : ℚ) ≤ (natRootFloor e B : ℚ) := by exact_mod_cast hge
  have hpow_ge : ((M + 1 : ℕ) : ℚ) ^ e ≤ (natRootFloor e B : ℚ) ^ e :=
    pow_le_pow_left₀ (by positivity) hge_q e
  linarith

/-! ### General Radical Bounds and Squarefull Numbers -/

/-- Submultiplicativity of `radical`: `radical (a * b) ≤ radical a * radical b` for all `a, b`. -/
lemma radical_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b := by
  by_cases ha : a = 0
  · subst ha; simp [radical]
  · by_cases hb : b = 0
    · subst hb; simp [radical]
    · have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      unfold radical
      rw [if_neg hab, if_neg ha, if_neg hb, Nat.primeFactors_mul ha hb]
      have h_eq := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
      have h_inter_pos : 1 ≤ (a.primeFactors ∩ b.primeFactors).prod id := by
        apply Finset.one_le_prod'
        intro p hp
        exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).one_le
      calc (a.primeFactors ∪ b.primeFactors).prod id
          ≤ (a.primeFactors ∪ b.primeFactors).prod id *
              (a.primeFactors ∩ b.primeFactors).prod id :=
            Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one h_inter_pos)
        _ = a.primeFactors.prod id * b.primeFactors.prod id := h_eq

/-- For a prime `p` and positive exponent `k`, `radical (p ^ k) = p`. -/
lemma radical_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    radical (p ^ k) = p := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  unfold radical
  rw [if_neg hne, Nat.primeFactors_pow p (Nat.ne_of_gt hk), Nat.Prime.primeFactors hp]
  simp

/-- Valuation-weighted radical bound: if every prime factor of `n > 0` has valuation at least `k`,
    then `(radical n) ^ k ≤ n`. -/
@[ualbf_core_theorem]
theorem radical_pow_le_of_factorization_ge {n k : ℕ} (hn : 0 < n)
    (hval : ∀ p ∈ n.primeFactors, k ≤ n.factorization p) :
    radical n ^ k ≤ n := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  unfold radical
  rw [if_neg hne, ← Finset.prod_pow]
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hne
  conv_rhs => rw [← hprod_eq]
  apply Finset.prod_le_prod'
  intro p hp
  have hp_ge : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
  exact Nat.pow_le_pow_right hp_ge (hval p hp)

/-- A positive natural number is squarefull (2-full / powerful) if every prime divisor
    occurs with exponent at least 2. -/
def IsSquarefull (n : ℕ) : Prop :=
  0 < n ∧ ∀ q ∈ n.primeFactors, 2 ≤ n.factorization q

/-- Every squarefull number `n` satisfies `(radical n) ^ 2 ≤ n`. -/
lemma radical_sq_le_of_isSquarefull {n : ℕ} (h : IsSquarefull n) :
    radical n ^ 2 ≤ n :=
  radical_pow_le_of_factorization_ge h.1 h.2

/-! ### Local Prime-Power ABC Triples for `σ(p^(2e))` -/

/-- Pure geometric-sum identity: `(p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1)` for any prime `p`. -/
@[ualbf_core_theorem]
theorem prime_sub_one_mul_sigma_prime_pow_add_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p - 1) * sigma (p ^ k) + 1 = p ^ (k + 1) := by
  have h1 : 1 ≤ p := hp.one_le
  unfold sigma
  rw [Nat.sum_divisors_prime_pow hp]
  induction k with
  | zero =>
    simp only [Finset.sum_range_one, pow_zero, mul_one, zero_add, pow_one]
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have hstep : (p - 1) * p ^ (k + 1) + p ^ (k + 1) = p ^ (k + 1 + 1) := by
      have hmul : (p - 1 + 1) * p ^ (k + 1) = p * p ^ (k + 1) := by
        rw [Nat.sub_add_cancel h1]
      calc (p - 1) * p ^ (k + 1) + p ^ (k + 1)
          = (p - 1 + 1) * p ^ (k + 1) := by ring
        _ = p * p ^ (k + 1) := hmul
        _ = p ^ (k + 1 + 1) := (pow_succ' p (k + 1)).symm
    omega

/-- Coprimality of `(p - 1) * sigma (p ^ (2 * e))` with `p ^ (2 * e + 1)` for any prime `p`. -/
@[ualbf_core_theorem]
theorem coprime_prime_sub_one_mul_sigma_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    Nat.Coprime ((p - 1) * sigma (p ^ (2 * e))) (p ^ (2 * e + 1)) := by
  rw [← prime_sub_one_mul_sigma_prime_pow_add_one hp (2 * e)]
  rw [Nat.coprime_self_add_right]
  exact Nat.coprime_one_right _

/-- For `0 < ε < 1 / 6`, the cleared numerator and denominator of `1 + ε` satisfy
    `6 * num < 7 * den`. -/
lemma six_mul_num_lt_seven_mul_den {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 6) :
    6 * (1 + ε).num.natAbs < 7 * (1 + ε).den := by
  have hq_pos : 0 < 1 + ε := by linarith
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
  have h_lt_q : (6 * (1 + ε).num.natAbs : ℚ) < (7 * (1 + ε).den : ℚ) := by
    rw [h_eq]
    nlinarith
  exact_mod_cast h_lt_q

/-- Pure Layer 1 conditional radical lower bound for `sigma (p ^ (2 * e))` from the local
    ABC triple `((p - 1) * sigma (p ^ (2 * e)), 1, p ^ (2 * e + 1))` for any odd prime `p`
    and `e ≥ 2`, under `ABCConjectureStatement ε K` with `0 < ε < 1 / 6` and `0 < K`. -/
@[ualbf_conjectural_theorem]
theorem abc_prime_pow_sigma_radical_lower_bound
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 6) (hK_pos : 0 < K)
    {p e : ℕ} (hp : p.Prime) (_hp_odd : Odd p) (he : 2 ≤ e) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    (p : ℚ) ^ ((2 * e + 1) * den - num) ≤
      K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num := by
  dsimp only
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h67 : 6 * num < 7 * den := six_mul_num_lt_seven_mul_den hε_pos hε_lt
  have hnum_le : num ≤ (2 * e + 1) * den := by nlinarith
  have hp_ge_2 : 2 ≤ p := hp.two_le
  have hsig_pos : 0 < sigma (p ^ (2 * e)) := by
    unfold sigma
    rw [Nat.sum_divisors_prime_pow hp]
    have hmem : 0 ∈ Finset.range (2 * e + 1) := Finset.mem_range.mpr (by omega)
    have hle : p ^ 0 ≤ ∑ i ∈ Finset.range (2 * e + 1), p ^ i :=
      Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) hmem
    simp only [pow_zero] at hle
    omega
  have ha_pos : 0 < (p - 1) * sigma (p ^ (2 * e)) :=
    Nat.mul_pos (by omega) hsig_pos
  have hb_pos : 0 < (1 : ℕ) := Nat.zero_lt_one
  have h_cop : Nat.Coprime ((p - 1) * sigma (p ^ (2 * e))) 1 := Nat.coprime_one_right _
  have h_sum : (p - 1) * sigma (p ^ (2 * e)) + 1 = p ^ (2 * e + 1) :=
    prime_sub_one_mul_sigma_prime_pow_add_one hp (2 * e)
  have h_inst := h_abc ((p - 1) * sigma (p ^ (2 * e))) 1 (p ^ (2 * e + 1))
    ha_pos hb_pos h_cop h_sum
  dsimp only at h_inst
  have h_rad_le :
      radical ((p - 1) * sigma (p ^ (2 * e)) * 1 * p ^ (2 * e + 1)) ≤
        p * (p - 1) * radical (sigma (p ^ (2 * e))) := by
    rw [Nat.mul_one]
    rw [radical_mul_of_coprime (coprime_prime_sub_one_mul_sigma_prime_pow hp e)]
    rw [radical_prime_pow hp (by omega)]
    have h1 : radical ((p - 1) * sigma (p ^ (2 * e))) ≤
        radical (p - 1) * radical (sigma (p ^ (2 * e))) :=
      radical_mul_le (p - 1) (sigma (p ^ (2 * e)))
    have h2 : radical (p - 1) ≤ p - 1 := radical_le_self (p - 1)
    have h3 : radical ((p - 1) * sigma (p ^ (2 * e))) ≤
        (p - 1) * radical (sigma (p ^ (2 * e))) :=
      le_trans h1 (Nat.mul_le_mul_right _ h2)
    calc radical ((p - 1) * sigma (p ^ (2 * e))) * p
        ≤ (p - 1) * radical (sigma (p ^ (2 * e))) * p := Nat.mul_le_mul_right p h3
      _ = p * (p - 1) * radical (sigma (p ^ (2 * e))) := by ring
  have h_rad_q :
      (radical ((p - 1) * sigma (p ^ (2 * e)) * 1 * p ^ (2 * e + 1)) : ℚ) ^ num ≤
        ((p : ℚ) * ((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ)) ^ num := by
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast h_rad_le
  have h_step :
      (p : ℚ) ^ ((2 * e + 1) * den) ≤
        (K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num) *
          (p : ℚ) ^ num := by
    have h_lhs_eq : ((p ^ (2 * e + 1) : ℕ) : ℚ) ^ den = (p : ℚ) ^ ((2 * e + 1) * den) := by
      push_cast
      rw [← pow_mul]
    rw [h_lhs_eq] at h_inst
    calc (p : ℚ) ^ ((2 * e + 1) * den)
        ≤ K ^ den * (radical ((p - 1) * sigma (p ^ (2 * e)) * 1 * p ^ (2 * e + 1)) : ℚ) ^ num :=
          h_inst
      _ ≤ K ^ den * ((p : ℚ) * ((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ)) ^ num :=
          mul_le_mul_of_nonneg_left h_rad_q (by positivity)
      _ = (K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num) *
            (p : ℚ) ^ num := by
          rw [mul_pow, mul_pow]
          ring
  have h_split :
      (p : ℚ) ^ ((2 * e + 1) * den) =
        (p : ℚ) ^ ((2 * e + 1) * den - num) * (p : ℚ) ^ num := by
    rw [← pow_add, Nat.sub_add_cancel hnum_le]
  rw [h_split] at h_step
  have hp_pos : (0 : ℚ) < (p : ℚ) ^ num := by
    have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
    exact pow_pos this num
  exact le_of_mul_le_mul_right h_step hp_pos

/-- Pure Layer 1 conditional finiteness of pairs `(p, e)` with odd prime `p`, `e ≥ 2`,
    and squarefull `sigma (p ^ (2 * e))` under `ABCConjectureStatement ε K` with `0 < ε < 1 / 6`. -/
@[ualbf_conjectural_theorem]
theorem abc_prime_pow_sigma_squarefull_finiteness
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 6) (hK_pos : 0 < K) :
    Set.Finite {pe : ℕ × ℕ |
      pe.1.Prime ∧ Odd pe.1 ∧ 2 ≤ pe.2 ∧ IsSquarefull (sigma (pe.1 ^ (2 * pe.2)))} := by
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h67 : 6 * num < 7 * den := six_mul_num_lt_seven_mul_den hε_pos hε_lt
  have hden_pos : 0 < den := (1 + ε).pos
  set P_max : ℕ := Nat.ceil (K ^ (2 * den))
  set E_max : ℕ := Nat.ceil (K ^ (6 * den))
  have hfin : (Set.Iic P_max ×ˢ Set.Iic E_max).Finite :=
    (Set.finite_Iic P_max).prod (Set.finite_Iic E_max)
  apply hfin.subset
  intro ⟨p, e⟩ ⟨hp, hp_odd, he, hsqf⟩
  dsimp only at hp hp_odd he hsqf
  have h_rad := abc_prime_pow_sigma_radical_lower_bound h_abc hε_pos hε_lt hK_pos hp hp_odd he
  dsimp only at h_rad
  have h_rad_sq : (radical (sigma (p ^ (2 * e))) : ℚ) ^ 2 ≤ (sigma (p ^ (2 * e)) : ℚ) := by
    exact_mod_cast radical_sq_le_of_isSquarefull hsqf
  have h_sq :
      ((p : ℚ) ^ ((2 * e + 1) * den - num)) ^ 2 ≤
        (K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_rad 2
  have h_prod_le : ((p - 1 : ℕ) : ℚ) * (sigma (p ^ (2 * e)) : ℚ) ≤ (p : ℚ) ^ (2 * e + 1) := by
    have hnat : (p - 1) * sigma (p ^ (2 * e)) ≤ p ^ (2 * e + 1) := by
      have hid := prime_sub_one_mul_sigma_prime_pow_add_one hp (2 * e)
      omega
    exact_mod_cast hnat
  have h_sub_le : ((p - 1 : ℕ) : ℚ) ≤ (p : ℚ) := by
    exact_mod_cast Nat.sub_le p 1
  have h_rhs_le :
      (K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num) ^ 2 ≤
        K ^ (2 * den) * (p : ℚ) ^ ((2 * e + 2) * num) := by
    have h_rew :
        (K ^ den * ((p - 1 : ℕ) : ℚ) ^ num * (radical (sigma (p ^ (2 * e))) : ℚ) ^ num) ^ 2 =
          K ^ (2 * den) * ((p - 1 : ℕ) : ℚ) ^ num *
            (((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ) ^ 2) ^ num := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have h1 : num * 2 = num + num := by ring
      have h2 : den * 2 = 2 * den := by ring
      rw [h2, h1, pow_add, pow_mul]
      ring
    rw [h_rew]
    have h_inner :
        ((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ) ^ 2 ≤ (p : ℚ) ^ (2 * e + 1) :=
      le_trans (mul_le_mul_of_nonneg_left h_rad_sq (by positivity)) h_prod_le
    have h_inner_pow :
        (((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ) ^ 2) ^ num ≤
          ((p : ℚ) ^ (2 * e + 1)) ^ num :=
      pow_le_pow_left₀ (by positivity) h_inner num
    have h_sub_pow : ((p - 1 : ℕ) : ℚ) ^ num ≤ (p : ℚ) ^ num :=
      pow_le_pow_left₀ (by positivity) h_sub_le num
    calc K ^ (2 * den) * ((p - 1 : ℕ) : ℚ) ^ num *
            (((p - 1 : ℕ) : ℚ) * (radical (sigma (p ^ (2 * e))) : ℚ) ^ 2) ^ num
        ≤ K ^ (2 * den) * (p : ℚ) ^ num * ((p : ℚ) ^ (2 * e + 1)) ^ num := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left h_sub_pow (by positivity)
          · exact h_inner_pow
          · positivity
          · positivity
      _ = K ^ (2 * den) * (p : ℚ) ^ ((2 * e + 2) * num) := by
          rw [mul_assoc, ← pow_mul, ← pow_add]
          congr 2
          ring
  set E_loc := 2 * (2 * e + 1) * den - (2 * e + 4) * num
  have h_lt_exp : (2 * e + 4) * num < 2 * (2 * e + 1) * den := by nlinarith
  have hE_ge_one : 1 ≤ E_loc := Nat.sub_pos_of_lt h_lt_exp
  have hE_ge_e : e ≤ 3 * E_loc := by
    have h_lin : 2 * e * den + 6 * ((2 * e + 4) * num) ≤ 6 * (2 * (2 * e + 1) * den) := by
      nlinarith
    have h_e_le : 2 * e ≤ 2 * e * den := Nat.le_mul_of_pos_right (2 * e) hden_pos
    omega
  have h_p_pow : (p : ℚ) ^ E_loc ≤ K ^ (2 * den) := by
    have h_num_le : num ≤ (2 * e + 1) * den := by nlinarith
    have h_lhs_exp :
        ((p : ℚ) ^ ((2 * e + 1) * den - num)) ^ 2 =
          (p : ℚ) ^ E_loc * (p : ℚ) ^ ((2 * e + 2) * num) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have h1 : (2 * e + 1) * den * 2 = 2 * (2 * e + 1) * den := by ring
      have h2 : (2 * e + 4) * num = (2 * e + 2) * num + num * 2 := by ring
      rw [Nat.sub_mul, h1]
      omega
    have h_comb := le_trans h_sq h_rhs_le
    rw [h_lhs_exp] at h_comb
    have hp_pos : (0 : ℚ) < (p : ℚ) ^ ((2 * e + 2) * num) := by
      have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
      exact pow_pos this _
    exact le_of_mul_le_mul_right h_comb hp_pos
  have hp_ge_2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hp_ge_1 : (1 : ℚ) ≤ (p : ℚ) := by linarith
  constructor
  · have hp_le_K : (p : ℚ) ≤ K ^ (2 * den) := by
      calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℚ) ^ E_loc := pow_le_pow_right₀ hp_ge_1 hE_ge_one
        _ ≤ K ^ (2 * den) := h_p_pow
    exact_mod_cast le_trans hp_le_K (Nat.le_ceil (K ^ (2 * den)))
  · have he_le_pow2 : (e : ℚ) ≤ (2 : ℚ) ^ e := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := e))
    have hpow2_le : (2 : ℚ) ^ e ≤ K ^ (6 * den) := by
      calc (2 : ℚ) ^ e
          ≤ (p : ℚ) ^ e := pow_le_pow_left₀ (by positivity) hp_ge_2 e
        _ ≤ (p : ℚ) ^ (3 * E_loc) := pow_le_pow_right₀ hp_ge_1 hE_ge_e
        _ = ((p : ℚ) ^ E_loc) ^ 3 := by rw [← pow_mul, mul_comm]
        _ ≤ (K ^ (2 * den)) ^ 3 := pow_le_pow_left₀ (by positivity) h_p_pow 3
        _ = K ^ (6 * den) := by rw [← pow_mul]; congr 1; ring
    exact_mod_cast le_trans (le_trans he_le_pow2 hpow2_le) (Nat.le_ceil (K ^ (6 * den)))

/-! ### Chebyshev Primorial Upper Bound on `radical n` -/

/-- Pure Layer 1 Chebyshev primorial bound: if every prime factor of `n` is at most `B`,
    then `radical n ≤ 4 ^ B`. -/
@[ualbf_core_theorem]
theorem radical_le_four_pow_of_primeFactors_le {n B : ℕ}
    (hB : ∀ p ∈ n.primeFactors, p ≤ B) :
    radical n ≤ 4 ^ B := by
  by_cases hn : n = 0
  · subst hn
    simp [radical]
  · unfold radical
    rw [if_neg hn]
    have hsub : n.primeFactors ⊆ (Finset.range (B + 1)).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hB p hp), Nat.prime_of_mem_primeFactors hp⟩
    have hprod_le : n.primeFactors.prod id ≤ primorial B := by
      unfold primorial
      apply Finset.prod_le_prod_of_subset_of_one_le' hsub
      intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_le
    exact le_trans hprod_le (primorial_le_four_pow B)

/-- Pure Layer 1 Chebyshev primorial bound in terms of the largest prime factor
    `n.primeFactors.sup id`: `radical n ≤ 4 ^ (n.primeFactors.sup id)`. -/
@[ualbf_core_theorem]
theorem radical_le_four_pow_sup_primeFactors (n : ℕ) :
    radical n ≤ 4 ^ (n.primeFactors.sup id) :=
  radical_le_four_pow_of_primeFactors_le (fun _ hp => Finset.le_sup (f := id) hp)

end UALBF.Pure.ABCConjecture
