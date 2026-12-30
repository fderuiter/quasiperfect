import Mathlib.Tactic.Push
import Quasiperfect.Kernel.Div15ConfigFVerifier.Tails
/-!
# Soundness of `O0..O5` Subcase Checkers (`17 ∣ N`) for Config F (`(4, 6, 4, 4, 2^3)`)

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigF

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15ConfigC
open UALBF.QPN.Div15Mixed
open UALBF.QPN.Div15ConfigDE

lemma checkO0One_sound {q1 hi_b q2 p2 p3 : ℕ}
    (hq1_ge : 18 ≤ q1) (hq1_4 : q1 % 4 = 3)
    (h12 : q1 < q2) (h2p2 : q2 < p2) (hp23 : p2 < p3)
    (hq2_4 : q2 % 4 = 3) (hmod3 : q2 % 3 = q1 % 3) (hadm_q2 : isAdmissibleV4 q2 = true)
    (hm2 : p2 % 24 = 17 ∨ p2 % 24 = 23) (hp2_p : p2.Prime) (hcat2 : isCattaneoBadV2 p2 = false)
    (hm3 : p3 % 24 = 17 ∨ p3 % 24 = 23)
    (h16 : (S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1)) % 16 = 3)
    (heq : S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) =
      2 * (N3 * q1 ^ 4 * q2 ^ 4 * (p2 * p2) * (p3 * p3)) + 1)
    (hchk : checkO0One q1 hi_b = true) : False := by
  have hS4_ge : 2 ≤ S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) :=
    le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
  have hS4_lt : S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) < 2 * (N3 * q1 ^ 4) :=
    overflow_3_mixed hS4_ge (by omega) (by omega) (by omega) (Nat.pow_pos (by omega)) heq
  unfold checkO0One at hchk
  rw [pow4_eq, sigma4_eq] at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq, nat_mod_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot4 : ¬ (2 * (N3 * q1 ^ 4) ≤ S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1)) := hS4_lt.not_ge
  simp only [hnot4, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hub3, htree⟩ := hchk
  unfold checkUB3 at hub3
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
  have hq2_le : q2 ≤ hi_b := by
    clear htree
    by_contra hgt; push Not at hgt
    exact ub3_mixed (by omega) hub3
      (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega))
      (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
      (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega)) heq
  have hq2_ok := checkRangeTree_sound _ hi_b (Nat.log2 (hi_b - (q1 + 1) + 1) + 1) (q1 + 1) htree
    q2 (by omega) (by have := lt_two_pow_log2_succ (hi_b - (q1 + 1) + 1); omega) hq2_le
  simp only [Nat.beq_eq, hmod3, hadm_q2, and_self, ↓reduceIte,
    pow4_eq, sigma4_eq] at hq2_ok
  have hS3_16 : S3 % 16 = 1 ∨ S3 % 16 = 3 ∨ S3 % 16 = 9 ∨ S3 % 16 = 11 := by decide
  have hS4_16 := mul_mod16_valid hS3_16 (by
    rcases sigma4_mod16_of_mod4 hq1_4 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h)))
  have hS5_16 := mul_mod16_valid hS4_16 (by
    rcases sigma4_mod16_of_mod4 hq2_4 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h)))
  exact checkTailV2V2_sound (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
      (Nat.pow_pos (by omega)))
    (le_trans hS4_ge (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    hS5_16 h2p2 hp23 hm2 hp2_p hcat2 hm3 h16 heq hq2_ok

lemma checkO1Range_sound {q1 lo hi p2 q2 p3 : ℕ}
    (hq1_ge : 18 ≤ q1) (hq1_4 : q1 % 4 = 3) (hp2_ge : 18 ≤ p2)
    (hlo : lo ≤ p2) (hhi : p2 ≤ hi) (hp2_q2 : p2 < q2) (hq2_p3 : q2 < p3)
    (hadm_p2 : isAdmissibleV2 p2 = true) (hq2_4 : q2 % 4 = 3) (hmod3 : q2 % 3 = q1 % 3)
    (hq2_5 : q2 % 5 ≠ 1)
    (heq : S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (p2 * p2 + p2 + 1) *
      (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (p3 * p3 + p3 + 1) =
      2 * (N3 * q1 ^ 4 * (p2 * p2) * q2 ^ 4 * (p3 * p3)) + 1)
    (hchk : checkO1Range q1 lo hi = true) : False := by
  unfold checkO1Range at hchk
  rw [pow4_eq, sigma4_eq] at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq, nat_mod_eq] at hchk
  have hp2_ok := checkRangeTree_sound _ hi (Nat.log2 (hi - lo + 1) + 1) lo hchk p2
    hlo (by have := lt_two_pow_log2_succ (hi - lo + 1); omega) hhi
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, hadm_p2, ↓reduceIte] at hp2_ok
  have hN5 : 1 ≤ N3 * q1 ^ 4 * (p2 * p2) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
      (Nat.mul_pos (by omega) (by omega))
  have hS5 : 2 ≤ S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (p2 * p2 + p2 + 1) :=
    le_trans (by decide : 2 ≤ S3)
      (le_trans (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  exact checkTailV4V2_sound hN5 hS5 hp2_q2 hq2_p3 (by omega) (by omega) hq2_5 heq hp2_ok

lemma checkO2Range_sound {q1 lo hi p2 p3 q2 : ℕ}
    (hq1_ge : 18 ≤ q1) (hp2_ge : 18 ≤ p2)
    (hlo : lo ≤ p2) (hhi : p2 ≤ hi) (hp23 : p2 < p3) (hp3_q2 : p3 < q2)
    (hadm_p2 : isAdmissibleV2 p2 = true) (hm3 : p3 % 24 = 17 ∨ p3 % 24 = 23)
    (heq : S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (p2 * p2 + p2 + 1) *
      (p3 * p3 + p3 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) =
      2 * (N3 * q1 ^ 4 * (p2 * p2) * (p3 * p3) * q2 ^ 4) + 1)
    (hchk : checkO2Range q1 lo hi = true) : False := by
  unfold checkO2Range at hchk
  rw [pow4_eq, sigma4_eq] at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq] at hchk
  have hp2_ok := checkRangeTree_sound _ hi (Nat.log2 (hi - lo + 1) + 1) lo hchk p2
    hlo (by have := lt_two_pow_log2_succ (hi - lo + 1); omega) hhi
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, hadm_p2, ↓reduceIte] at hp2_ok
  have hN5 : 1 ≤ N3 * q1 ^ 4 * (p2 * p2) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
      (Nat.mul_pos (by omega) (by omega))
  have hS5 : 2 ≤ S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (p2 * p2 + p2 + 1) :=
    le_trans (by decide : 2 ≤ S3)
      (le_trans (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  exact checkTailV2V4_sound hN5 hS5 hp23 hp3_q2 (by omega) hm3 heq hp2_ok

lemma checkO3One_sound {p2 hi_b q1 q2 p3 : ℕ}
    (hp2_ge : 18 ≤ p2) (hp2_q1 : p2 < q1) (h12 : q1 < q2) (hq2_p3 : q2 < p3)
    (hq1_4 : q1 % 4 = 3) (hadm_q1 : isAdmissibleV4 q1 = true)
    (hq2_4 : q2 % 4 = 3) (hmod3 : q2 % 3 = q1 % 3) (hq2_5 : q2 % 5 ≠ 1)
    (heq : S3 * (p2 * p2 + p2 + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
      (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (p3 * p3 + p3 + 1) =
      2 * (N3 * (p2 * p2) * q1 ^ 4 * q2 ^ 4 * (p3 * p3)) + 1)
    (hchk : checkO3One p2 hi_b = true) : False := by
  have hS4_ge : 2 ≤ S3 * (p2 * p2 + p2 + 1) :=
    le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
  have hS4_lt : S3 * (p2 * p2 + p2 + 1) < 2 * (N3 * (p2 * p2)) :=
    overflow_3_mixed hS4_ge (by omega) (by omega) (by omega) (Nat.pow_pos (by omega)) heq
  unfold checkO3One at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot4 : ¬ (2 * (N3 * (p2 * p2)) ≤ S3 * (p2 * p2 + p2 + 1)) := hS4_lt.not_ge
  simp only [hnot4, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hub3, htree⟩ := hchk
  unfold checkUB3 at hub3
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
  have hq1_le : q1 ≤ hi_b := by
    clear htree
    by_contra hgt; push Not at hgt
    exact ub3_mixed (by omega) hub3
      (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega))
      (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega))
      (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega)) heq
  have hq1_ok := checkRangeTree_sound _ hi_b (Nat.log2 (hi_b - (p2 + 1) + 1) + 1) (p2 + 1) htree
    q1 (by omega) (by have := lt_two_pow_log2_succ (hi_b - (p2 + 1) + 1); omega) hq1_le
  simp only [hadm_q1, ↓reduceIte, nat_mod_eq, pow4_eq, sigma4_eq] at hq1_ok
  exact checkTailV4V2_sound (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
      (Nat.pow_pos (by omega)))
    (le_trans hS4_ge (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    h12 hq2_p3 (by omega) (by omega) hq2_5 heq hq1_ok

lemma checkO4One_sound {p2 hi_b q1 p3 q2 : ℕ}
    (hp2_ge : 18 ≤ p2) (hp2_q1 : p2 < q1) (hq1_p3 : q1 < p3) (hp3_q2 : p3 < q2)
    (hadm_q1 : isAdmissibleV4 q1 = true) (hm3 : p3 % 24 = 17 ∨ p3 % 24 = 23)
    (heq : S3 * (p2 * p2 + p2 + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
      (p3 * p3 + p3 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) =
      2 * (N3 * (p2 * p2) * q1 ^ 4 * (p3 * p3) * q2 ^ 4) + 1)
    (hchk : checkO4One p2 hi_b = true) : False := by
  have hS4_ge : 2 ≤ S3 * (p2 * p2 + p2 + 1) :=
    le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
  have hS4_lt : S3 * (p2 * p2 + p2 + 1) < 2 * (N3 * (p2 * p2)) :=
    overflow_3_mixed hS4_ge (by omega) (by omega) (by omega) (Nat.pow_pos (by omega)) heq
  unfold checkO4One at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot4 : ¬ (2 * (N3 * (p2 * p2)) ≤ S3 * (p2 * p2 + p2 + 1)) := hS4_lt.not_ge
  simp only [hnot4, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hub3, htree⟩ := hchk
  unfold checkUB3 at hub3
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
  have hq1_le : q1 ≤ hi_b := by
    clear htree
    by_contra hgt; push Not at hgt
    exact ub3_mixed (by omega) hub3
      (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega))
      (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
      (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega)) heq
  have hq1_ok := checkRangeTree_sound _ hi_b (Nat.log2 (hi_b - (p2 + 1) + 1) + 1) (p2 + 1) htree
    q1 (by omega) (by have := lt_two_pow_log2_succ (hi_b - (p2 + 1) + 1); omega) hq1_le
  simp only [hadm_q1, ↓reduceIte, pow4_eq, sigma4_eq] at hq1_ok
  exact checkTailV2V4_sound (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
      (Nat.pow_pos (by omega)))
    (le_trans hS4_ge (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    hq1_p3 hp3_q2 (by omega) hm3 heq hq1_ok

lemma checkO5One_sound {p2 hi_b p3 q1 q2 : ℕ}
    (hp2_ge : 18 ≤ p2) (hp23 : p2 < p3) (hp3_q1 : p3 < q1) (h12 : q1 < q2)
    (hadm_p3 : isAdmissibleV2 p3 = true)
    (hq1_4 : q1 % 4 = 3) (hq1_3 : q1 % 3 ≠ 0) (hq1_5 : q1 % 5 ≠ 1)
    (heq : S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
      (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) =
      2 * (N3 * (p2 * p2) * (p3 * p3) * q1 ^ 4 * q2 ^ 4) + 1)
    (hchk : checkO5One p2 hi_b = true) : False := by
  have hS4_ge : 2 ≤ S3 * (p2 * p2 + p2 + 1) :=
    le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
  have hS4_lt : S3 * (p2 * p2 + p2 + 1) < 2 * (N3 * (p2 * p2)) :=
    overflow_3_mixed hS4_ge (by omega) (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq
  unfold checkO5One at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot4 : ¬ (2 * (N3 * (p2 * p2)) ≤ S3 * (p2 * p2 + p2 + 1)) := hS4_lt.not_ge
  simp only [hnot4, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hub3, htree⟩ := hchk
  unfold checkUB3 at hub3
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
  have hp3_le : p3 ≤ hi_b := by
    clear htree
    by_contra hgt; push Not at hgt
    exact ub3_mixed (by omega) hub3
      (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
      (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega))
      (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega)) heq
  have hp3_ok := checkRangeTree_sound _ hi_b (Nat.log2 (hi_b - (p2 + 1) + 1) + 1) (p2 + 1) htree
    p3 (by omega) (by have := lt_two_pow_log2_succ (hi_b - (p2 + 1) + 1); omega) hp3_le
  simp only [hadm_p3, ↓reduceIte] at hp3_ok
  exact checkTailV4V4_sound
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
      (Nat.mul_pos (by omega) (by omega)))
    (le_trans hS4_ge (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    hp3_q1 h12 (by omega) hq1_4 hq1_3 hq1_5 heq hp3_ok

end UALBF.QPN.Div15ConfigF
