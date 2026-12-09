import Mathlib.Data.Nat.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace UALBF.Pure.ABCConjecture

open Finset
open Nat

/-- radical of a natural number computed strictly using exact prime factorization. -/
def radical (n : ℕ) : ℕ :=
  if n = 0 then 0 else n.primeFactors.prod id

/-- Parameterized ABC Conjecture Statement for given epsilon (ε > 0) and constant K_ε (K_ε > 0). -/
def ABCConjectureStatement (ε : ℚ) (K : ℚ) : Prop :=
  ∀ (a b c : ℕ), a > 0 → b > 0 → Nat.Coprime a b → a + b = c →
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    (c : ℚ) ^ den ≤ K ^ den * (radical (a * b * c) : ℚ) ^ num

/-- The radical of any positive natural number is strictly positive. -/
theorem radical_pos {n : ℕ} (hn : n > 0) : radical n > 0 := by
  unfold radical
  rw [if_neg hn.ne']
  have h_pos : ∀ s : Finset ℕ, (∀ p ∈ s, p > 0) → 0 < s.prod id := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | @insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      exact Nat.mul_pos (hs a (Finset.mem_insert_self a s))
        (ih fun p hp => hs p (Finset.mem_insert_of_mem hp))
  exact h_pos n.primeFactors fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- The radical of any natural number is at most the number itself. -/
theorem radical_le_self (n : ℕ) : radical n ≤ n := by
  unfold radical
  by_cases hn : n = 0
  · simp [hn]
  · rw [if_neg hn]
    have h_dvd_gen : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ n) → s.prod id ∣ n := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a s ha ih =>
        intro hs
        rw [Finset.prod_insert ha]
        have ha_spec := hs a (Finset.mem_insert_self a s)
        have hs_spec : ∀ p ∈ s, p.Prime ∧ p ∣ n := fun p hp => hs p (Finset.mem_insert_of_mem hp)
        have h_cop_gen : ∀ t : Finset ℕ, a ∉ t → (∀ p ∈ t, p.Prime) → Nat.Coprime a (t.prod id) := by
          intro t
          induction t using Finset.induction_on with
          | empty => intro _ _; simp
          | @insert b t hb iht =>
            intro ha_not ht_prime
            rw [Finset.prod_insert hb]
            have hne : a ≠ b := fun h => ha_not (h ▸ Finset.mem_insert_self b t)
            have hab : Nat.Coprime a b :=
              (Nat.coprime_primes ha_spec.1 (ht_prime b (Finset.mem_insert_self b t))).mpr hne
            have hat : Nat.Coprime a (t.prod id) :=
              iht (fun h => ha_not (Finset.mem_insert_of_mem h))
                (fun p hp => ht_prime p (Finset.mem_insert_of_mem hp))
            exact hab.mul_right hat
        have h_cop : Nat.Coprime a (s.prod id) :=
          h_cop_gen s ha fun p hp => (hs_spec p hp).1
        exact h_cop.mul_dvd_of_dvd_of_dvd ha_spec.2 (ih hs_spec)
    have h_dvd : n.primeFactors.prod id ∣ n :=
      h_dvd_gen n.primeFactors fun p hp =>
        ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h_dvd

/-- The radical is multiplicative on coprime positive natural numbers. -/
theorem radical_mul_of_coprime {a b : ℕ} (ha : a > 0) (hb : b > 0) (h : Nat.Coprime a b) :
    radical (a * b) = radical a * radical b := by
  unfold radical
  have hab : a * b ≠ 0 := Nat.mul_ne_zero ha.ne' hb.ne'
  rw [if_neg hab, if_neg ha.ne', if_neg hb.ne']
  rw [Nat.primeFactors_mul ha.ne' hb.ne']
  exact Finset.prod_union h.disjoint_primeFactors

/-- Squaring does not change the radical of a natural number. -/
theorem radical_pow_two (m : ℕ) : radical (m ^ 2) = radical m := by
  unfold radical
  by_cases hm : m = 0
  · simp [hm]
  · have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    rw [if_neg hm2, if_neg hm, Nat.primeFactors_pow m (by norm_num : 2 ≠ 0)]

/-- The radical of 2 is 2. -/
theorem radical_two : radical 2 = 2 := by
  unfold radical
  rw [if_neg (by norm_num : (2 : ℕ) ≠ 0), Nat.Prime.primeFactors Nat.prime_two]
  simp

/-- Radical decomposition for the coprime product `2 * m^2 * (2 * m^2 + 1)` with odd `m > 0`. -/
theorem radical_two_mul_sq_mul_succ {m : ℕ} (hm_pos : m > 0) (hm_odd : Odd m) :
    radical (2 * m ^ 2 * (2 * m ^ 2 + 1)) = 2 * radical m * radical (2 * m ^ 2 + 1) := by
  have hm2_pos : m ^ 2 > 0 := pow_pos hm_pos 2
  have h2m2_pos : 2 * m ^ 2 > 0 := Nat.mul_pos (by norm_num) hm2_pos
  have hsucc_pos : 2 * m ^ 2 + 1 > 0 := Nat.succ_pos _
  have h_cop_succ : Nat.Coprime (2 * m ^ 2) (2 * m ^ 2 + 1) := by
    rw [Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have h_cop_2_m : Nat.Coprime 2 m := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h_dvd
    obtain ⟨k, hk⟩ := hm_odd
    obtain ⟨j, hj⟩ := h_dvd
    omega
  have h_cop_2_m2 : Nat.Coprime 2 (m ^ 2) := h_cop_2_m.pow_right 2
  rw [radical_mul_of_coprime h2m2_pos hsucc_pos h_cop_succ]
  rw [radical_mul_of_coprime (by norm_num) hm2_pos h_cop_2_m2]
  rw [radical_two, radical_pow_two]

/-- For `0 < ε < 1`, the cleared-denominator numerator of `1 + ε` satisfies `num < 2 * den`. -/
theorem one_add_eps_num_lt_two_den {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 + ε).num.natAbs < 2 * (1 + ε).den := by
  set r : ℚ := 1 + ε
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 2 := by linarith
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.pos
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have h_eq : (r.num : ℚ) = r * (r.den : ℚ) := by
    calc (r.num : ℚ)
        = (r.num : ℚ) / (r.den : ℚ) * (r.den : ℚ) := (div_mul_cancel₀ _ hden_pos.ne').symm
      _ = r * (r.den : ℚ) := by rw [Rat.num_div_den]
  have h_natAbs_eq : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_pos.le]
  have h_lt_q : (r.num.natAbs : ℚ) < (2 * r.den : ℕ) := by
    rw [h_natAbs_eq, h_eq]
    push_cast
    nlinarith
  exact_mod_cast h_lt_q

/-- Pure rational ABC inequality instantiated on the coprime triple `(2 * m^2, 1, 2 * m^2 + 1)`. -/
theorem abc_triple_two_sq_succ {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    {m : ℕ} (hm_pos : m > 0) (hm_odd : Odd m) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    ((2 * m ^ 2 + 1 : ℕ) : ℚ) ^ den ≤
      K ^ den * (2 * (radical m : ℚ) * (radical (2 * m ^ 2 + 1) : ℚ)) ^ num := by
  dsimp only
  have h2m2_pos : 2 * m ^ 2 > 0 := Nat.mul_pos (by norm_num) (pow_pos hm_pos 2)
  have h_inst := h_abc (2 * m ^ 2) 1 (2 * m ^ 2 + 1) h2m2_pos (by norm_num)
    (Nat.coprime_one_right _) rfl
  simp only [mul_one] at h_inst
  rw [radical_two_mul_sq_mul_succ hm_pos hm_odd] at h_inst
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h_inst

/-- Pure rational radical lower bound for `2 * m^2 + 1` deduced from ABC on `(2 * m^2, 1, 2 * m^2 + 1)`. -/
theorem abc_two_sq_succ_radical_lower_bound {ε K : ℚ}
    (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hK : 0 < K)
    {m : ℕ} (hm_pos : m > 0) (hm_odd : Odd m) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    2 ^ (2 * den) * ((m ^ 2 : ℕ) : ℚ) ^ (2 * den - num) ≤
      K ^ (2 * den) * 2 ^ (2 * num) * (radical (2 * m ^ 2 + 1) : ℚ) ^ (2 * num) := by
  dsimp only
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h_abc_m := abc_triple_two_sq_succ h_abc hm_pos hm_odd
  have h_rad_le : (radical m : ℚ) ≤ (m : ℚ) := by
    exact_mod_cast radical_le_self m
  have h_rad_succ_nonneg : (0 : ℚ) ≤ (radical (2 * m ^ 2 + 1) : ℚ) := by positivity
  have h_rad_m_nonneg : (0 : ℚ) ≤ (radical m : ℚ) := by positivity
  have h_m_pos_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  have h_lhs_le : ((2 * m ^ 2 : ℕ) : ℚ) ^ den ≤ ((2 * m ^ 2 + 1 : ℕ) : ℚ) ^ den := by
    gcongr
    exact_mod_cast Nat.le_succ (2 * m ^ 2)
  have h_rhs_le :
      K ^ den * (2 * (radical m : ℚ) * (radical (2 * m ^ 2 + 1) : ℚ)) ^ num ≤
      K ^ den * (2 * (m : ℚ) * (radical (2 * m ^ 2 + 1) : ℚ)) ^ num := by
    gcongr
  have h_step : ((2 * m ^ 2 : ℕ) : ℚ) ^ den ≤
      K ^ den * (2 * (m : ℚ) * (radical (2 * m ^ 2 + 1) : ℚ)) ^ num :=
    le_trans h_lhs_le (le_trans h_abc_m h_rhs_le)
  have h_sq : (((2 * m ^ 2 : ℕ) : ℚ) ^ den) ^ 2 ≤
      (K ^ den * (2 * (m : ℚ) * (radical (2 * m ^ 2 + 1) : ℚ)) ^ num) ^ 2 := by
    have h_lhs_nonneg : (0 : ℚ) ≤ ((2 * m ^ 2 : ℕ) : ℚ) ^ den := by positivity
    nlinarith
  have h_lhs_simp : (((2 * m ^ 2 : ℕ) : ℚ) ^ den) ^ 2 =
      2 ^ (2 * den) * ((m ^ 2 : ℕ) : ℚ) ^ (2 * den) := by
    push_cast
    rw [mul_pow, ← pow_mul, mul_pow, ← pow_mul, ← pow_mul]
    rw [mul_comm den 2, show 2 * den * 2 = 2 * (2 * den) by ring, ← pow_mul]
  have h_rhs_simp :
      (K ^ den * (2 * (m : ℚ) * (radical (2 * m ^ 2 + 1) : ℚ)) ^ num) ^ 2 =
      K ^ (2 * den) * 2 ^ (2 * num) * (radical (2 * m ^ 2 + 1) : ℚ) ^ (2 * num) *
        ((m ^ 2 : ℕ) : ℚ) ^ num := by
    push_cast
    rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [mul_pow, mul_pow]
    rw [← pow_mul, mul_comm den 2, mul_comm num 2]
    ring
  rw [h_lhs_simp, h_rhs_simp] at h_sq
  have h_num_lt : num < 2 * den := one_add_eps_num_lt_two_den hε_pos hε_lt
  have h_split : ((m ^ 2 : ℕ) : ℚ) ^ (2 * den) =
      ((m ^ 2 : ℕ) : ℚ) ^ (2 * den - num) * ((m ^ 2 : ℕ) : ℚ) ^ num := by
    rw [← pow_add, Nat.sub_add_cancel h_num_lt.le]
  rw [h_split, ← mul_assoc] at h_sq
  have h_cancel_pos : (0 : ℚ) < ((m ^ 2 : ℕ) : ℚ) ^ num := by positivity
  exact le_of_mul_le_mul_right h_sq h_cancel_pos

/-- Pure rational upper bound on `2 * m^2 + 1` under ABC and `(p_a / q_a, p_b / q_b)`-powerfulness. -/
theorem abc_two_sq_succ_powerful_bound {ε K : ℚ}
    (h_abc : ABCConjectureStatement ε K)
    (hK : 0 < K)
    {m p_a q_a p_b q_b : ℕ} (hm_pos : m > 0) (hm_odd : Odd m)
    (h_rad_m : (radical m : ℚ) ^ q_a ≤ (m : ℚ) ^ p_a)
    (h_rad_c : (radical (2 * m ^ 2 + 1) : ℚ) ^ q_b ≤ ((2 * m ^ 2 + 1 : ℕ) : ℚ) ^ p_b)
    (h_gap : (1 + ε).num.natAbs * (p_a * q_b + 2 * p_b * q_a) <
      2 * (1 + ε).den * q_a * q_b) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    let E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
    ((2 * m ^ 2 + 1 : ℕ) : ℚ) ^ E_gap ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) := by
  dsimp only
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  set c : ℕ := 2 * m ^ 2 + 1
  set E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
  have hc_pos : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have h_abc_m := abc_triple_two_sq_succ h_abc hm_pos hm_odd
  have h_pow : ((c : ℚ) ^ den) ^ (2 * q_a * q_b) ≤
      (K ^ den * (2 * (radical m : ℚ) * (radical c : ℚ)) ^ num) ^ (2 * q_a * q_b) := by
    exact pow_le_pow_left₀ (by positivity) h_abc_m (2 * q_a * q_b)
  have h_lhs_eq : ((c : ℚ) ^ den) ^ (2 * q_a * q_b) = (c : ℚ) ^ (2 * den * q_a * q_b) := by
    rw [← pow_mul]
    congr 1
    ring
  have h_rhs_eq :
      (K ^ den * (2 * (radical m : ℚ) * (radical c : ℚ)) ^ num) ^ (2 * q_a * q_b) =
      (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
        ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b) *
        ((radical c : ℚ) ^ q_b) ^ (2 * num * q_a) := by
    rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    repeat rw [← pow_mul]
    have h1 : num * (2 * q_a * q_b) = q_a * (2 * num * q_b) := by ring
    have h2 : num * (2 * q_a * q_b) = q_b * (2 * num * q_a) := by ring
    rw [h1]
    have h3 : (radical c : ℚ) ^ (q_a * (2 * num * q_b)) =
        (radical c : ℚ) ^ (q_b * (2 * num * q_a)) := by
      congr 1
      ring
    rw [h3]
    ring
  rw [h_lhs_eq, h_rhs_eq] at h_pow
  have h_m_bound : ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b) ≤ (c : ℚ) ^ (num * p_a * q_b) := by
    have h1 : ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b) ≤
        ((m : ℚ) ^ p_a) ^ (2 * num * q_b) :=
      pow_le_pow_left₀ (by positivity) h_rad_m (2 * num * q_b)
    have h2 : ((m : ℚ) ^ p_a) ^ (2 * num * q_b) = ((m ^ 2 : ℕ) : ℚ) ^ (num * p_a * q_b) := by
      push_cast
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring
    have h3 : ((m ^ 2 : ℕ) : ℚ) ^ (num * p_a * q_b) ≤ (c : ℚ) ^ (num * p_a * q_b) := by
      apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (by omega : m ^ 2 ≤ 2 * m ^ 2 + 1)
    exact le_trans h1 (by rw [h2]; exact h3)
  have h_c_bound : ((radical c : ℚ) ^ q_b) ^ (2 * num * q_a) ≤
      (c : ℚ) ^ (2 * num * p_b * q_a) := by
    have h1 : ((radical c : ℚ) ^ q_b) ^ (2 * num * q_a) ≤
        ((c : ℚ) ^ p_b) ^ (2 * num * q_a) :=
      pow_le_pow_left₀ (by positivity) h_rad_c (2 * num * q_a)
    have h2 : ((c : ℚ) ^ p_b) ^ (2 * num * q_a) = (c : ℚ) ^ (2 * num * p_b * q_a) := by
      rw [← pow_mul]
      congr 1
      ring
    exact h2 ▸ h1
  have h_comb : (c : ℚ) ^ (2 * den * q_a * q_b) ≤
      (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
        (c : ℚ) ^ (num * (p_a * q_b + 2 * p_b * q_a)) := by
    have h_const_nonneg : (0 : ℚ) ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) := by positivity
    have h_mul_le :
        ((radical m : ℚ) ^ q_a) ^ (2 * num * q_b) *
          ((radical c : ℚ) ^ q_b) ^ (2 * num * q_a) ≤
        (c : ℚ) ^ (num * p_a * q_b) * (c : ℚ) ^ (2 * num * p_b * q_a) :=
      mul_le_mul h_m_bound h_c_bound (by positivity) (by positivity)
    have h_step2 := mul_le_mul_of_nonneg_left h_mul_le h_const_nonneg
    rw [← mul_assoc] at h_step2
    have h_merge : (c : ℚ) ^ (num * p_a * q_b) * (c : ℚ) ^ (2 * num * p_b * q_a) =
        (c : ℚ) ^ (num * (p_a * q_b + 2 * p_b * q_a)) := by
      rw [← pow_add]
      congr 1
      ring
    rw [h_merge] at h_step2
    exact le_trans h_pow h_step2
  have h_split : (c : ℚ) ^ (2 * den * q_a * q_b) =
      (c : ℚ) ^ E_gap * (c : ℚ) ^ (num * (p_a * q_b + 2 * p_b * q_a)) := by
    rw [← pow_add, Nat.sub_add_cancel h_gap.le]
  rw [h_split] at h_comb
  have h_cancel_pos : (0 : ℚ) < (c : ℚ) ^ (num * (p_a * q_b + 2 * p_b * q_a)) := by positivity
  exact le_of_mul_le_mul_right h_comb h_cancel_pos

end UALBF.Pure.ABCConjecture
