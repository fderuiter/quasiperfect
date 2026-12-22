import NumberTheory.EulerProduct.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Mod-6 Cubed Telescoping Euler Product Bounds

Pure Layer 1 number-theoretic upper bounds on `(∏ p ∈ S, p / (p - 1)) ^ 3` for any
nonempty finite set `S` of integers coprime to 6 (`p % 6 = 1 ∨ p % 6 = 5`), with
zero `IsQuasiperfect` hypotheses.
-/

namespace NumberTheory.EulerProduct

open Nat
open Finset

/-- Shifted positive pair polynomial identity: for `k = m + 1`,
    `(6k + 1) * ((6k - 2)^3 * (6k)^3 - (6k - 1)^3 * (6k + 1)^2 * (6k - 5))
     = 69984*m^5 + 335664*m^4 + 640440*m^3 + 607716*m^2 + 286854*m + 53893 > 0`. -/
lemma mod6_pair_poly_pos (m : ℕ) :
    let k : ℚ := (m : ℚ) + 1
    0 < (6 * k + 1) * ((6 * k - 2) ^ 3 * (6 * k) ^ 3 -
      (6 * k - 1) ^ 3 * (6 * k + 1) ^ 2 * (6 * k - 5)) := by
  dsimp only
  have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have h_id :
      (6 * ((m : ℚ) + 1) + 1) * ((6 * ((m : ℚ) + 1) - 2) ^ 3 * (6 * ((m : ℚ) + 1)) ^ 3 -
        (6 * ((m : ℚ) + 1) - 1) ^ 3 * (6 * ((m : ℚ) + 1) + 1) ^ 2 * (6 * ((m : ℚ) + 1) - 5)) =
      69984 * (m : ℚ) ^ 5 + 335664 * (m : ℚ) ^ 4 + 640440 * (m : ℚ) ^ 3 +
      607716 * (m : ℚ) ^ 2 + 286854 * (m : ℚ) + 53893 := by
    ring
  rw [h_id]
  positivity

/-- Head endpoint polynomial identity: `(6a)^3 - (6a - 2)(6a + 1)^2 = 18*a + 2 > 0`. -/
lemma mod6_head_endpoint_pos (a : ℕ) :
    0 < (6 * (a : ℚ)) ^ 3 - (6 * (a : ℚ) - 2) * (6 * (a : ℚ) + 1) ^ 2 := by
  have ha : (0 : ℚ) ≤ (a : ℚ) := Nat.cast_nonneg a
  have h_id :
      (6 * (a : ℚ)) ^ 3 - (6 * (a : ℚ) - 2) * (6 * (a : ℚ) + 1) ^ 2 =
      18 * (a : ℚ) + 2 := by
    ring
  rw [h_id]
  linarith

/-- Tail endpoint polynomial identity at `b = m + 1`:
    `(6b - 2)^4 - (6b - 5)(6b - 1)^3 = 216*m^2 + 336*m + 131 > 0`. -/
lemma mod6_tail_endpoint_pos (m : ℕ) :
    let b : ℚ := (m : ℚ) + 1
    0 < (6 * b - 2) ^ 4 - (6 * b - 5) * (6 * b - 1) ^ 3 := by
  dsimp only
  have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have h_id :
      (6 * ((m : ℚ) + 1) - 2) ^ 4 - (6 * ((m : ℚ) + 1) - 5) * (6 * ((m : ℚ) + 1) - 1) ^ 3 =
      216 * (m : ℚ) ^ 2 + 336 * (m : ℚ) + 131 := by
    ring
  rw [h_id]
  positivity

/-- Pair step bound for integers `6k - 1` and `6k + 1` (`k ≥ 1`):
    `((6k - 1)/(6k - 2) * (6k + 1)/(6k))^3 < (6k + 1)/(6k - 5)`. -/
lemma mod6_pair_cube_lt {k : ℕ} (hk : 1 ≤ k) :
    (((6 * k - 1 : ℕ) : ℚ) / (((6 * k - 1 : ℕ) : ℚ) - 1) *
      (((6 * k + 1 : ℕ) : ℚ) / (((6 * k + 1 : ℕ) : ℚ) - 1))) ^ 3 <
      (6 * (k : ℚ) + 1) / (6 * (k : ℚ) - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hpoly := mod6_pair_poly_pos m
  dsimp only at hpoly
  have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have h6m4 : (0 : ℚ) < 6 * ((m : ℚ) + 1) - 2 := by linarith
  have h6m6 : (0 : ℚ) < 6 * ((m : ℚ) + 1) := by linarith
  have h6m1 : (0 : ℚ) < 6 * ((m : ℚ) + 1) - 5 := by linarith
  have h_lhs :
      (((6 * (m + 1) - 1 : ℕ) : ℚ) / (((6 * (m + 1) - 1 : ℕ) : ℚ) - 1) *
        (((6 * (m + 1) + 1 : ℕ) : ℚ) / (((6 * (m + 1) + 1 : ℕ) : ℚ) - 1))) ^ 3 =
      ((6 * ((m : ℚ) + 1) - 1) ^ 3 * (6 * ((m : ℚ) + 1) + 1) ^ 3) /
        ((6 * ((m : ℚ) + 1) - 2) ^ 3 * (6 * ((m : ℚ) + 1)) ^ 3) := by
    have hsub1 : ((6 * (m + 1) - 1 : ℕ) : ℚ) = 6 * ((m : ℚ) + 1) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 6 * (m + 1))]
      push_cast
      ring
    have hadd1 : ((6 * (m + 1) + 1 : ℕ) : ℚ) = 6 * ((m : ℚ) + 1) + 1 := by
      push_cast; ring
    rw [hsub1, hadd1]
    have h1 : (6 * ((m : ℚ) + 1) - 1) - 1 = 6 * ((m : ℚ) + 1) - 2 := by ring
    have h2 : (6 * ((m : ℚ) + 1) + 1) - 1 = 6 * ((m : ℚ) + 1) := by ring
    rw [h1, h2, mul_pow, div_pow, div_pow, mul_div_mul_comm]
  rw [h_lhs, Nat.cast_add, Nat.cast_one,
      div_lt_div_iff₀ (mul_pos (pow_pos h6m4 3) (pow_pos h6m6 3)) h6m1]
  nlinarith

/-- Head endpoint cube bound for `6a + 1` (`a ≥ 1`):
    `((6a + 1)/(6a))^3 < (6a + 1)/(6a - 2)`. -/
lemma mod6_head_cube_lt {a : ℕ} (ha : 1 ≤ a) :
    (((6 * a + 1 : ℕ) : ℚ) / (((6 * a + 1 : ℕ) : ℚ) - 1)) ^ 3 <
      (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 2) := by
  have ha_q : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
  have hhead := mod6_head_endpoint_pos a
  have h6a : (0 : ℚ) < 6 * (a : ℚ) := by linarith
  have h6a2 : (0 : ℚ) < 6 * (a : ℚ) - 2 := by linarith
  have h6a1 : (0 : ℚ) < 6 * (a : ℚ) + 1 := by linarith
  have h_lhs :
      (((6 * a + 1 : ℕ) : ℚ) / (((6 * a + 1 : ℕ) : ℚ) - 1)) ^ 3 =
      (6 * (a : ℚ) + 1) ^ 3 / (6 * (a : ℚ)) ^ 3 := by
    have hadd1 : ((6 * a + 1 : ℕ) : ℚ) = 6 * (a : ℚ) + 1 := by push_cast; ring
    rw [hadd1]
    have h1 : (6 * (a : ℚ) + 1) - 1 = 6 * (a : ℚ) := by ring
    rw [h1, div_pow]
  rw [h_lhs, div_lt_div_iff₀ (pow_pos h6a 3) h6a2]
  nlinarith

/-- Tail endpoint cube bound for `6b - 1` (`b ≥ 1`):
    `((6b - 1)/(6b - 2))^3 < (6b - 2)/(6b - 5)`. -/
lemma mod6_tail_cube_lt {b : ℕ} (hb : 1 ≤ b) :
    (((6 * b - 1 : ℕ) : ℚ) / (((6 * b - 1 : ℕ) : ℚ) - 1)) ^ 3 <
      (6 * (b : ℚ) - 2) / (6 * (b : ℚ) - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, b = m + 1 := ⟨b - 1, by omega⟩
  have htail := mod6_tail_endpoint_pos m
  dsimp only at htail
  have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  have h6m4 : (0 : ℚ) < 6 * ((m : ℚ) + 1) - 2 := by linarith
  have h6m1 : (0 : ℚ) < 6 * ((m : ℚ) + 1) - 5 := by linarith
  have h_lhs :
      (((6 * (m + 1) - 1 : ℕ) : ℚ) / (((6 * (m + 1) - 1 : ℕ) : ℚ) - 1)) ^ 3 =
      (6 * ((m : ℚ) + 1) - 1) ^ 3 / (6 * ((m : ℚ) + 1) - 2) ^ 3 := by
    have hsub1 : ((6 * (m + 1) - 1 : ℕ) : ℚ) = 6 * ((m : ℚ) + 1) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 6 * (m + 1))]
      push_cast
      ring
    rw [hsub1]
    have h1 : (6 * ((m : ℚ) + 1) - 1) - 1 = 6 * ((m : ℚ) + 1) - 2 := by ring
    rw [h1, div_pow]
  rw [h_lhs, Nat.cast_add, Nat.cast_one, div_lt_div_iff₀ (pow_pos h6m4 3) h6m1]
  nlinarith

/-- Auxiliary strong induction on cardinality for `mod6_euler_prod_cube_lt_mod5`. -/
private lemma mod6_euler_prod_cube_lt_mod5_aux :
    ∀ k : ℕ, 1 ≤ k → ∀ (S : Finset ℕ) (m : ℕ), 5 ≤ m → m % 6 = 5 → S.card = k →
      (∀ p ∈ S, p % 6 = 1 ∨ p % 6 = 5) → (∀ p ∈ S, m ≤ p) →
      (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3 <
        ((m : ℚ) + 3 * (k : ℚ) - 4) / ((m : ℚ) - 4) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk1 S m hm hm5 hcard h_cop h_ge
    obtain ⟨a, ha1, hm_eq⟩ : ∃ a, 1 ≤ a ∧ m = 6 * a - 1 :=
      ⟨(m + 1) / 6, by omega, by omega⟩
    have hm_q : (m : ℚ) = 6 * (a : ℚ) - 1 := by
      rw [hm_eq, Nat.cast_sub (by omega : 1 ≤ 6 * a)]
      push_cast; ring
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set p0 := S.min' hne
    have hp0_mem : p0 ∈ S := Finset.min'_mem S hne
    have hp0_ge : m ≤ p0 := h_ge p0 hp0_mem
    have hp0_pos : (0 : ℚ) < (p0 : ℚ) / ((p0 : ℚ) - 1) := by
      have : (5 : ℚ) ≤ (p0 : ℚ) := by exact_mod_cast (show 5 ≤ p0 by omega)
      exact div_pos (by linarith) (by linarith)
    set S1 := S.erase p0
    have hS1_card : S1.card = k - 1 := by
      rw [Finset.card_erase_of_mem hp0_mem, hcard]
    have h_split1 : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((p0 : ℚ) / ((p0 : ℚ) - 1)) * ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) :=
      (Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) hp0_mem).symm
    by_cases hk_eq1 : k = 1
    · subst hk_eq1
      have hS1_empty : S1 = ∅ := Finset.card_eq_zero.mp hS1_card
      rw [h_split1, hS1_empty, Finset.prod_empty, mul_one]
      have h_le : (p0 : ℚ) / ((p0 : ℚ) - 1) ≤ ((6 * a - 1 : ℕ) : ℚ) / (((6 * a - 1 : ℕ) : ℚ) - 1) :=
        euler_factor_le_of_le (by omega) (by omega)
      have h_tail := mod6_tail_cube_lt ha1
      have h_rhs : ((m : ℚ) + 3 * ((1 : ℕ) : ℚ) - 4) / ((m : ℚ) - 4) =
          (6 * (a : ℚ) - 2) / (6 * (a : ℚ) - 5) := by
        rw [hm_q]; push_cast; ring
      rw [h_rhs]
      exact lt_of_le_of_lt (pow_le_pow_left₀ (le_of_lt hp0_pos) h_le 3) h_tail
    · have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
      set p1 := S1.min' hS1_ne
      have hp1_mem1 : p1 ∈ S1 := Finset.min'_mem S1 hS1_ne
      have hp1_ne : p1 ≠ p0 := (Finset.mem_erase.mp hp1_mem1).1
      have hp1_mem : p1 ∈ S := (Finset.mem_erase.mp hp1_mem1).2
      have hp1_gt : p0 < p1 := lt_of_le_of_ne (Finset.min'_le S p1 hp1_mem) hp1_ne.symm
      have hp1_ge : 6 * a + 1 ≤ p1 := by
        have hcop0 := h_cop p0 hp0_mem
        have hcop1 := h_cop p1 hp1_mem
        omega
      have hp1_pos : (0 : ℚ) < (p1 : ℚ) / ((p1 : ℚ) - 1) := by
        have : (5 : ℚ) ≤ (p1 : ℚ) := by exact_mod_cast (show 5 ≤ p1 by omega)
        exact div_pos (by linarith) (by linarith)
      have h_pair_le :
          ((p0 : ℚ) / ((p0 : ℚ) - 1) * ((p1 : ℚ) / ((p1 : ℚ) - 1))) ^ 3 ≤
          (((6 * a - 1 : ℕ) : ℚ) / (((6 * a - 1 : ℕ) : ℚ) - 1) *
            (((6 * a + 1 : ℕ) : ℚ) / (((6 * a + 1 : ℕ) : ℚ) - 1))) ^ 3 := by
        apply pow_le_pow_left₀ (mul_nonneg (le_of_lt hp0_pos) (le_of_lt hp1_pos))
        exact mul_le_mul (euler_factor_le_of_le (by omega) (by omega))
          (euler_factor_le_of_le (by omega) hp1_ge) (le_of_lt hp1_pos)
          (div_nonneg (by positivity) (by
            have : (2 : ℚ) ≤ ((6 * a - 1 : ℕ) : ℚ) := by exact_mod_cast (show 2 ≤ 6 * a - 1 by omega)
            linarith))
      have h_pair_lt :
          ((p0 : ℚ) / ((p0 : ℚ) - 1) * ((p1 : ℚ) / ((p1 : ℚ) - 1))) ^ 3 <
          (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 5) :=
        lt_of_le_of_lt h_pair_le (mod6_pair_cube_lt ha1)
      set S2 := S1.erase p1
      have hS2_card : S2.card = k - 2 := by
        rw [Finset.card_erase_of_mem hp1_mem1, hS1_card]; omega
      have h_split2 : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
          ((p0 : ℚ) / ((p0 : ℚ) - 1) * ((p1 : ℚ) / ((p1 : ℚ) - 1))) *
            ∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1)) := by
        rw [h_split1, ← Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) hp1_mem1,
            mul_assoc]
      by_cases hk_eq2 : k = 2
      · subst hk_eq2
        have hS2_empty : S2 = ∅ := Finset.card_eq_zero.mp hS2_card
        rw [h_split2, hS2_empty, Finset.prod_empty, mul_one]
        have h_rhs : ((m : ℚ) + 3 * ((2 : ℕ) : ℚ) - 4) / ((m : ℚ) - 4) =
            (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 5) := by
          rw [hm_q]; push_cast; ring
        rw [h_rhs]
        exact h_pair_lt
      · have hS2_cop : ∀ p ∈ S2, p % 6 = 1 ∨ p % 6 = 5 :=
          fun p hp => h_cop p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
        have hS2_ge : ∀ p ∈ S2, m + 6 ≤ p := by
          intro p hp
          have hp_ne1 : p ≠ p1 := (Finset.mem_erase.mp hp).1
          have hp_mem1 : p ∈ S1 := (Finset.mem_erase.mp hp).2
          have hp_gt1 : p1 < p := lt_of_le_of_ne (Finset.min'_le S1 p hp_mem1) hp_ne1.symm
          have hp_cop := hS2_cop p hp
          omega
        have h_ih := ih (k - 2) (by omega) (by omega) S2 (m + 6) (by omega) (by omega)
          hS2_card hS2_cop hS2_ge
        have h_S2_nonneg : (0 : ℚ) ≤ (∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3 := by
          apply pow_nonneg
          apply Finset.prod_nonneg
          intro p hp
          have : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 5 ≤ p by have := hS2_ge p hp; omega)
          exact div_nonneg (by linarith) (by linarith)
        have ha_q : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
        have h_frac_pos : (0 : ℚ) < (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 5) :=
          div_pos (by linarith) (by linarith)
        have h_tel :
            (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 5) *
              ((((m + 6 : ℕ) : ℚ) + 3 * ((k - 2 : ℕ) : ℚ) - 4) /
                (((m + 6 : ℕ) : ℚ) - 4)) =
            ((m : ℚ) + 3 * (k : ℚ) - 4) / ((m : ℚ) - 4) := by
          have hk2_cast : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
            rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; rfl
          rw [hk2_cast, Nat.cast_add, hm_q]
          have hne1 : 6 * (a : ℚ) + 1 ≠ 0 := by linarith
          have hne2 : 6 * (a : ℚ) - 5 ≠ 0 := by linarith
          have h_den : 6 * (a : ℚ) - 1 + (6 : ℕ) - 4 = 6 * (a : ℚ) + 1 := by push_cast; ring
          have h_den2 : 6 * (a : ℚ) - 1 - 4 = 6 * (a : ℚ) - 5 := by ring
          rw [h_den, h_den2]
          field_simp [hne1, hne2]
          push_cast; ring
        rw [h_split2, mul_pow]
        calc ((p0 : ℚ) / ((p0 : ℚ) - 1) * ((p1 : ℚ) / ((p1 : ℚ) - 1))) ^ 3 *
              (∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3
            ≤ (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 5) *
                (∏ p ∈ S2, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3 :=
              mul_le_mul_of_nonneg_right (le_of_lt h_pair_lt) h_S2_nonneg
          _ < (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 5) *
                ((((m + 6 : ℕ) : ℚ) + 3 * ((k - 2 : ℕ) : ℚ) - 4) /
                  (((m + 6 : ℕ) : ℚ) - 4)) :=
              mul_lt_mul_of_pos_left h_ih h_frac_pos
          _ = ((m : ℚ) + 3 * (k : ℚ) - 4) / ((m : ℚ) - 4) := h_tel

/-- Mod-6 cubed telescoping Euler product bound for `m ≡ 5 (mod 6)`. -/
@[ualbf_core_theorem]
theorem mod6_euler_prod_cube_lt_mod5 (S : Finset ℕ) (m : ℕ) (hm : 5 ≤ m) (hm5 : m % 6 = 5)
    (h_ne : S.Nonempty) (h_cop : ∀ p ∈ S, p % 6 = 1 ∨ p % 6 = 5) (h_ge : ∀ p ∈ S, m ≤ p) :
    (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3 <
      ((m : ℚ) + 3 * (S.card : ℚ) - 4) / ((m : ℚ) - 4) :=
  mod6_euler_prod_cube_lt_mod5_aux S.card (Finset.card_pos.mpr h_ne) S m hm hm5 rfl h_cop h_ge

/-- Mod-6 cubed telescoping Euler product bound for `m ≡ 1 (mod 6)` (`m ≥ 7`). -/
@[ualbf_core_theorem]
theorem mod6_euler_prod_cube_lt_mod1 (S : Finset ℕ) (m : ℕ) (hm : 7 ≤ m) (hm1 : m % 6 = 1)
    (h_ne : S.Nonempty) (h_cop : ∀ p ∈ S, p % 6 = 1 ∨ p % 6 = 5) (h_ge : ∀ p ∈ S, m ≤ p) :
    (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3 <
      ((m : ℚ) + 3 * (S.card : ℚ) - 3) / ((m : ℚ) - 3) := by
  obtain ⟨a, ha1, hm_eq⟩ : ∃ a, 1 ≤ a ∧ m = 6 * a + 1 := ⟨m / 6, by omega, by omega⟩
  have hm_q : (m : ℚ) = 6 * (a : ℚ) + 1 := by rw [hm_eq]; push_cast; ring
  set p0 := S.min' h_ne
  have hp0_mem : p0 ∈ S := Finset.min'_mem S h_ne
  have hp0_ge : 6 * a + 1 ≤ p0 := by have := h_ge p0 hp0_mem; omega
  have hp0_pos : (0 : ℚ) < (p0 : ℚ) / ((p0 : ℚ) - 1) := by
    have : (7 : ℚ) ≤ (p0 : ℚ) := by exact_mod_cast (show 7 ≤ p0 by omega)
    exact div_pos (by linarith) (by linarith)
  have h_p0_lt : ((p0 : ℚ) / ((p0 : ℚ) - 1)) ^ 3 < (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 2) :=
    lt_of_le_of_lt
      (pow_le_pow_left₀ (le_of_lt hp0_pos) (euler_factor_le_of_le (by omega) hp0_ge) 3)
      (mod6_head_cube_lt ha1)
  set S1 := S.erase p0
  have h_split : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
      ((p0 : ℚ) / ((p0 : ℚ) - 1)) * ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) :=
    (Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) hp0_mem).symm
  by_cases hS1_empty : S1 = ∅
  · have hcard1 : S.card = 1 := by
      have hS1_card : S1.card = S.card - 1 := Finset.card_erase_of_mem hp0_mem
      have h0 : S1.card = 0 := Finset.card_eq_zero.mpr hS1_empty
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr h_ne
      omega
    rw [h_split, hS1_empty, Finset.prod_empty, mul_one, hcard1, hm_q]
    have h_rhs : (6 * (a : ℚ) + 1 + 3 * ((1 : ℕ) : ℚ) - 3) / (6 * (a : ℚ) + 1 - 3) =
        (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 2) := by push_cast; ring
    rw [h_rhs]
    exact h_p0_lt
  · have hS1_ne : S1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS1_empty
    have hS1_cop : ∀ p ∈ S1, p % 6 = 1 ∨ p % 6 = 5 :=
      fun p hp => h_cop p (Finset.mem_of_mem_erase hp)
    have hS1_ge : ∀ p ∈ S1, m + 4 ≤ p := by
      intro p hp
      have hp_ne : p ≠ p0 := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ S := (Finset.mem_erase.mp hp).2
      have hp_gt : p0 < p := lt_of_le_of_ne (Finset.min'_le S p hp_mem) hp_ne.symm
      have hp_cop := h_cop p hp_mem
      omega
    have h_tail := mod6_euler_prod_cube_lt_mod5 S1 (m + 4) (by omega) (by omega)
      hS1_ne hS1_cop hS1_ge
    have h_S1_nonneg : (0 : ℚ) ≤ (∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3 := by
      apply pow_nonneg
      apply Finset.prod_nonneg
      intro p hp
      have : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (show 5 ≤ p by have := hS1_ge p hp; omega)
      exact div_nonneg (by linarith) (by linarith)
    have ha_q : (1 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha1
    have h_head_pos : (0 : ℚ) < (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 2) :=
      div_pos (by linarith) (by linarith)
    have hS1_card_q : (S1.card : ℚ) = (S.card : ℚ) - 1 := by
      rw [Finset.card_erase_of_mem hp0_mem, Nat.cast_sub (Finset.card_pos.mpr h_ne), Nat.cast_one]
    have h_tel :
        (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 2) *
          ((((m + 4 : ℕ) : ℚ) + 3 * (S1.card : ℚ) - 4) / (((m + 4 : ℕ) : ℚ) - 4)) =
        ((m : ℚ) + 3 * (S.card : ℚ) - 3) / ((m : ℚ) - 3) := by
      rw [hS1_card_q, Nat.cast_add, hm_q]
      have hne1 : 6 * (a : ℚ) + 1 ≠ 0 := by linarith
      have hne2 : 6 * (a : ℚ) - 2 ≠ 0 := by linarith
      have h_d1 : 6 * (a : ℚ) + 1 + (4 : ℕ) - 4 = 6 * (a : ℚ) + 1 := by push_cast; ring
      have h_d2 : 6 * (a : ℚ) + 1 - 3 = 6 * (a : ℚ) - 2 := by ring
      rw [h_d1, h_d2]
      field_simp [hne1, hne2]
      push_cast; ring
    rw [h_split, mul_pow]
    calc ((p0 : ℚ) / ((p0 : ℚ) - 1)) ^ 3 * (∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3
        ≤ (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 2) *
            (∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3 :=
          mul_le_mul_of_nonneg_right (le_of_lt h_p0_lt) h_S1_nonneg
      _ < (6 * (a : ℚ) + 1) / (6 * (a : ℚ) - 2) *
            ((((m + 4 : ℕ) : ℚ) + 3 * (S1.card : ℚ) - 4) / (((m + 4 : ℕ) : ℚ) - 4)) :=
          mul_lt_mul_of_pos_left h_tail h_head_pos
      _ = ((m : ℚ) + 3 * (S.card : ℚ) - 3) / ((m : ℚ) - 3) := h_tel

/-- Pure mod-6 cubed telescoping Euler product bound: for any nonempty finite set `S`
    of integers coprime to 6 (`p % 6 = 1 ∨ p % 6 = 5`) with all elements `≥ m ≥ 5`
    and `m` coprime to 6,
    `(∏ p ∈ S, p / (p - 1)) ^ 3 < (m + 3 * S.card - 4) / (m - 4)` for `m ≡ 5 (mod 6)` and
    `(m + 3 * S.card - 3) / (m - 3)` for `m ≡ 1 (mod 6)`. -/
@[ualbf_core_theorem]
theorem mod6_euler_prod_cube_lt (S : Finset ℕ) (m : ℕ) (hm : 5 ≤ m)
    (hm_cop : m % 6 = 1 ∨ m % 6 = 5) (h_ne : S.Nonempty)
    (h_cop : ∀ p ∈ S, p % 6 = 1 ∨ p % 6 = 5) (h_ge : ∀ p ∈ S, m ≤ p) :
    (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ 3 <
      if m % 6 = 5 then ((m : ℚ) + 3 * (S.card : ℚ) - 4) / ((m : ℚ) - 4)
      else ((m : ℚ) + 3 * (S.card : ℚ) - 3) / ((m : ℚ) - 3) := by
  rcases hm_cop with hm1 | hm5
  · have hne5 : m % 6 ≠ 5 := by omega
    rw [if_neg hne5]
    exact mod6_euler_prod_cube_lt_mod1 S m (by omega) hm1 h_ne h_cop h_ge
  · rw [if_pos hm5]
    exact mod6_euler_prod_cube_lt_mod5 S m hm hm5 h_ne h_cop h_ge

end NumberTheory.EulerProduct
