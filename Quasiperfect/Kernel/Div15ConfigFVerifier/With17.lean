import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Quasiperfect.Kernel.Div15ConfigFVerifier.Subcases
/-!
# Soundness Verifier for `15 ∣ N` Config F (`17 ∣ N` Branch)

Proves `refute_configF_with17`: refutes the `17 ∣ N` branch of Config F `(4, 6, 4, 4, 2^3)`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigF

open Nat
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15ConfigC
open UALBF.QPN.Div15Mixed
open UALBF.QPN.Div15ConfigDE

private lemma small_q_overflow_v4_N3 {q : ℕ} (hq_gt5 : 5 < q) (hq_lt18 : q < 18) (hq4 : q % 4 = 3) :
    2 * (N3 * q ^ 4) ≤ S3 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
  have : q = 7 ∨ q = 11 ∨ q = 15 := by omega
  rcases this with rfl | rfl | rfl <;> decide

lemma checkO0List_append :
    ∀ (l1 l2 : List (ℕ × ℕ)),
      checkO0List l1 = true → checkO0List l2 = true → checkO0List (l1 ++ l2) = true
  | [], _, _, h2 => h2
  | (_, _) :: tl, l2, h1, h2 => by
    unfold checkO0List at h1 ⊢
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h1 ⊢
    split at h1
    · rename_i hhd; simp [hhd, checkO0List_append tl l2 h1 h2]
    · simp at h1

lemma refute_configF_with17 {q1 q2 a2 a3 : ℕ}
    (hq1_gt5 : 5 < q1) (hq1_4 : q1 % 4 = 3) (hq1_3 : q1 % 3 ≠ 0) (hq1_5 : q1 % 5 ≠ 1)
    (hadm_q1 : isAdmissibleV4 q1 = true)
    (h12 : q1 < q2) (hq2_4 : q2 % 4 = 3) (hmod3 : q2 % 3 = q1 % 3) (hq2_5 : q2 % 5 ≠ 1)
    (hadm_q2 : isAdmissibleV4 q2 = true)
    (hq1_ne2 : q1 ≠ a2) (hq1_ne3 : q1 ≠ a3) (hq2_ne2 : q2 ≠ a2) (hq2_ne3 : q2 ≠ a3)
    (ha2_gt17 : 17 < a2) (h23 : a2 < a3)
    (hm2 : a2 % 24 = 17 ∨ a2 % 24 = 23) (ha2_p : a2.Prime) (hcat2 : isCattaneoBadV2 a2 = false)
    (hadm2 : isAdmissibleV2 a2 = true)
    (hm3 : a3 % 24 = 17 ∨ a3 % 24 = 23) (hadm3 : isAdmissibleV2 a3 = true)
    (h16_3 : (S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) % 16 = 3)
    (heq3 : S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) =
      2 * (N3 * q1 ^ 4 * q2 ^ 4 * (a2 * a2) * (a3 * a3)) + 1)
    (hq1_cov : checkQ1Cover q1SpecsF = true)
    (hp2_cov : checkP2Cover N3 S3 485 p2SpecsF = true)
    (ho0_all : checkO0List q1SpecsF = true)
    (h127_ub3 : checkUB3 (Nat.mul N3 (pow4 127)) (Nat.mul S3 (sigma4 127)) 8601 = true)
    (ho1_127_0 : checkO1Range 127 128 2900 = true)
    (ho1_127_1 : checkO1Range 127 2901 2920 = true)
    (ho1_127_2 : checkO1Range 127 2921 3000 = true)
    (ho1_127_3 : checkO1Range 127 3001 8601 = true)
    (ho1_rest : checkO1List q1SpecsF_rest = true)
    (ho2_127_0 : checkO2Range 127 128 2900 = true)
    (ho2_127_1 : checkO2Range 127 2901 2920 = true)
    (ho2_127_2 : checkO2Range 127 2921 3000 = true)
    (ho2_127_3 : checkO2Range 127 3001 8601 = true)
    (ho2_rest : checkO2List q1SpecsF_rest = true)
    (ho3 : checkO3List p2SpecsF = true)
    (ho4 : checkO4List p2SpecsF = true)
    (ho5 : checkO5List p2SpecsF = true) : False := by
  have ha2_ge18 : 18 ≤ a2 := by omega
  by_cases hq1_lt2 : q1 < a2
  · clear hp2_cov ho3 ho4 ho5
    have hS4_lt : S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) < 2 * (N3 * q1 ^ 4) :=
      overflow_3_mixed (le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _)))
        (by omega) (by omega) (by omega) (Nat.pow_pos (by omega)) heq3
    have hq1_ge18 : 18 ≤ q1 := by
      by_contra hlt; push Not at hlt
      have := small_q_overflow_v4_N3 hq1_gt5 hlt hq1_4; omega
    unfold checkQ1Cover at hq1_cov
    simp only [Bool.and_eq_true] at hq1_cov
    obtain ⟨hub4, hcov1⟩ := hq1_cov
    unfold checkUB4 at hub4
    simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub4
    have hq1_le : q1 ≤ 485 := by
      clear hcov1 ho0_all h127_ub3 ho1_127_0 ho1_127_1 ho1_127_2 ho1_127_3 ho1_rest
        ho2_127_0 ho2_127_1 ho2_127_2 ho2_127_3 ho2_rest
      by_contra hgt; push Not at hgt
      exact ub4_mixed (by decide) hub4
        (sigma4_mul_lt_succ_mul_pow4 (by clear hub4; omega))
        (sigma4_mul_lt_succ_mul_pow4 (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega)) heq3
    have hcov_q := checkRangeTree_sound _ 485 9 18 hcov1 q1 hq1_ge18 (by omega) hq1_le
    rw [pow4_eq, sigma4_eq] at hcov_q
    simp only [hadm_q1, nat_mul_eq, NumberTheory.ReflectivePrimitives.cond_eq_ite,
      Nat.ble_eq, ↓reduceIte] at hcov_q
    have hnot4 : ¬ (2 * (N3 * q1 ^ 4) ≤ S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1)) := hS4_lt.not_ge
    simp only [hnot4, ↓reduceIte, List.any_eq_true, nat_beq_eq_beq, beq_iff_eq] at hcov_q
    obtain ⟨⟨q1', hi_b⟩, hmem1, hq1'_eq⟩ := hcov_q
    subst hq1'_eq
    by_cases hq2_lt2 : q2 < a2
    · have hchk0 := list_extract (fun e => checkO0One e.1 e.2) checkO0List
        (fun ⟨a, b⟩ l h => by
          unfold checkO0List at h; simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
          split at h
          · rename_i hhd; exact ⟨hhd, h⟩
          · simp at h) q1SpecsF (q1', hi_b) ho0_all hmem1
      exact checkO0One_sound hq1_ge18 hq1_4 h12 hq2_lt2 h23 hq2_4 hmod3 hadm_q2
        hm2 ha2_p hcat2 hm3 h16_3 heq3 hchk0
    · have ha2_lt_q2 : a2 < q2 := by omega
      have hmem_split : (q1' = 127 ∧ hi_b = 8601) ∨ (q1', hi_b) ∈ q1SpecsF_rest := by
        simpa [q1SpecsF, q1SpecsF_127] using hmem1
      have heq_o1 : S3 * (q1' ^ 4 + q1' ^ 3 + q1' ^ 2 + q1' + 1) * (a2 * a2 + a2 + 1) *
          (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (a3 * a3 + a3 + 1) =
          2 * (N3 * q1' ^ 4 * (a2 * a2) * q2 ^ 4 * (a3 * a3)) + 1 := by
        rw [show S3 * (q1' ^ 4 + q1' ^ 3 + q1' ^ 2 + q1' + 1) * (a2 * a2 + a2 + 1) *
            (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (a3 * a3 + a3 + 1) =
            S3 * (q1' ^ 4 + q1' ^ 3 + q1' ^ 2 + q1' + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
            (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) by ring, heq3]; ring
      have heq_o2 : S3 * (q1' ^ 4 + q1' ^ 3 + q1' ^ 2 + q1' + 1) * (a2 * a2 + a2 + 1) *
          (a3 * a3 + a3 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) =
          2 * (N3 * q1' ^ 4 * (a2 * a2) * (a3 * a3) * q2 ^ 4) + 1 := by
        rw [show S3 * (q1' ^ 4 + q1' ^ 3 + q1' ^ 2 + q1' + 1) * (a2 * a2 + a2 + 1) *
            (a3 * a3 + a3 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) =
            S3 * (q1' ^ 4 + q1' ^ 3 + q1' ^ 2 + q1' + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
            (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) by ring, heq3]; ring
      rcases hmem_split with ⟨rfl, rfl⟩ | hmem_rest
      · unfold checkUB3 at h127_ub3
        rw [pow4_eq, sigma4_eq] at h127_ub3
        simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at h127_ub3
        have ha2_le : a2 ≤ 8601 := by
          clear hcov1 ho0_all ho1_127_0 ho1_127_1 ho1_127_2 ho1_127_3 ho1_rest
            ho2_127_0 ho2_127_1 ho2_127_2 ho2_127_3 ho2_rest hub4
          by_contra hgt; push Not at hgt
          exact ub3_mixed (by decide) h127_ub3
            (sigma2_mul_lt_succ_mul_sq (by clear h127_ub3; omega))
            (sigma4_mul_lt_succ_mul_pow4 (by clear h127_ub3; omega))
            (sigma2_mul_lt_succ_mul_sq (by clear h127_ub3; omega)) heq_o1
        by_cases hq2_lt3 : q2 < a3
        · by_cases h1 : a2 ≤ 2900
          · exact checkO1Range_sound hq1_ge18 hq1_4 ha2_ge18 (by clear h127_ub3 hub4; omega) h1
              ha2_lt_q2 hq2_lt3 hadm2 hq2_4 hmod3 hq2_5 heq_o1 ho1_127_0
          · by_cases h2 : a2 ≤ 2920
            · exact checkO1Range_sound hq1_ge18 hq1_4 ha2_ge18 (by clear h127_ub3 hub4; omega) h2
                ha2_lt_q2 hq2_lt3 hadm2 hq2_4 hmod3 hq2_5 heq_o1 ho1_127_1
            · by_cases h3 : a2 ≤ 3000
              · exact checkO1Range_sound hq1_ge18 hq1_4 ha2_ge18 (by clear h127_ub3 hub4; omega) h3
                  ha2_lt_q2 hq2_lt3 hadm2 hq2_4 hmod3 hq2_5 heq_o1 ho1_127_2
              · exact checkO1Range_sound hq1_ge18 hq1_4 ha2_ge18 (by clear h127_ub3 hub4; omega) ha2_le
                  ha2_lt_q2 hq2_lt3 hadm2 hq2_4 hmod3 hq2_5 heq_o1 ho1_127_3
        · have ha3_lt_q2 : a3 < q2 := by clear h127_ub3 hub4; omega
          by_cases h1 : a2 ≤ 2900
          · exact checkO2Range_sound hq1_ge18 ha2_ge18 (by clear h127_ub3 hub4; omega) h1
              h23 ha3_lt_q2 hadm2 hm3 heq_o2 ho2_127_0
          · by_cases h2 : a2 ≤ 2920
            · exact checkO2Range_sound hq1_ge18 ha2_ge18 (by clear h127_ub3 hub4; omega) h2
                h23 ha3_lt_q2 hadm2 hm3 heq_o2 ho2_127_1
            · by_cases h3 : a2 ≤ 3000
              · exact checkO2Range_sound hq1_ge18 ha2_ge18 (by clear h127_ub3 hub4; omega) h3
                  h23 ha3_lt_q2 hadm2 hm3 heq_o2 ho2_127_2
              · exact checkO2Range_sound hq1_ge18 ha2_ge18 (by clear h127_ub3 hub4; omega) ha2_le
                  h23 ha3_lt_q2 hadm2 hm3 heq_o2 ho2_127_3
      · by_cases hq2_lt3 : q2 < a3
        · have hchk1 := list_extract (fun e => checkO1One e.1 e.2) checkO1List
            (fun ⟨a, b⟩ l h => by
              unfold checkO1List at h; simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
              split at h
              · rename_i hhd; exact ⟨hhd, h⟩
              · simp at h) q1SpecsF_rest (q1', hi_b) ho1_rest hmem_rest
          dsimp only at hchk1
          unfold checkO1One at hchk1
          rw [pow4_eq, sigma4_eq] at hchk1
          simp only [nat_mul_eq, nat_add_eq, NumberTheory.ReflectivePrimitives.cond_eq_ite,
            Nat.ble_eq, hnot4, ↓reduceIte, Bool.and_eq_true] at hchk1
          obtain ⟨hub3, hrng⟩ := hchk1
          unfold checkUB3 at hub3; simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
          have ha2_le : a2 ≤ hi_b := by
            clear hcov1 ho0_all ho1_rest ho2_rest hub4 hrng
            by_contra hgt; push Not at hgt
            exact ub3_mixed (Nat.mul_pos (by decide) (Nat.succ_pos _)) hub3
              (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
              (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega))
              (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega)) heq_o1
          exact checkO1Range_sound hq1_ge18 hq1_4 ha2_ge18 (by clear hub3 hub4; omega) ha2_le
            ha2_lt_q2 hq2_lt3 hadm2 hq2_4 hmod3 hq2_5 heq_o1 hrng
        · have ha3_lt_q2 : a3 < q2 := by clear hub4; omega
          have hchk2 := list_extract (fun e => checkO2One e.1 e.2) checkO2List
            (fun ⟨a, b⟩ l h => by
              unfold checkO2List at h; simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
              split at h
              · rename_i hhd; exact ⟨hhd, h⟩
              · simp at h) q1SpecsF_rest (q1', hi_b) ho2_rest hmem_rest
          dsimp only at hchk2
          unfold checkO2One at hchk2
          rw [pow4_eq, sigma4_eq] at hchk2
          simp only [nat_mul_eq, nat_add_eq, NumberTheory.ReflectivePrimitives.cond_eq_ite,
            Nat.ble_eq, hnot4, ↓reduceIte, Bool.and_eq_true] at hchk2
          obtain ⟨hub3, hrng⟩ := hchk2
          unfold checkUB3 at hub3; simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
          have ha2_le : a2 ≤ hi_b := by
            clear hcov1 ho0_all ho1_rest ho2_rest hub4 hrng
            by_contra hgt; push Not at hgt
            exact ub3_mixed (Nat.mul_pos (by decide) (Nat.succ_pos _)) hub3
              (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
              (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
              (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega)) heq_o2
          exact checkO2Range_sound hq1_ge18 ha2_ge18 (by clear hub3 hub4; omega) ha2_le
            h23 ha3_lt_q2 hadm2 hm3 heq_o2 hrng
  · clear hq1_cov ho0_all h127_ub3 ho1_127_0 ho1_127_1 ho1_127_2 ho1_127_3 ho1_rest
      ho2_127_0 ho2_127_1 ho2_127_2 ho2_127_3 ho2_rest
    have ha2_lt_q1 : a2 < q1 := by omega
    unfold checkP2Cover at hp2_cov
    simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hp2_cov
    obtain ⟨hub4, hcov2⟩ := hp2_cov
    unfold checkUB4 at hub4
    simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub4
    have ha2_le : a2 ≤ 485 := by
      clear hcov2 ho3 ho4 ho5
      by_contra hgt; push Not at hgt
      exact ub4_mixed (by decide) hub4
        (sigma4_mul_lt_succ_mul_pow4 (by clear hub4; omega))
        (sigma4_mul_lt_succ_mul_pow4 (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega)) heq3
    have ha2_lt_tree : a2 < 18 + 2 ^ (Nat.log2 (485 - 18 + 1) + 1) :=
      Nat.lt_of_le_of_lt ha2_le (by decide)
    have hcov_a2 := checkRangeTree_sound _ 485 (Nat.log2 (485 - 18 + 1) + 1) 18 hcov2 a2
      ha2_ge18 ha2_lt_tree ha2_le
    simp only [hadm2, nat_mul_eq, NumberTheory.ReflectivePrimitives.cond_eq_ite,
      Nat.ble_eq] at hcov_a2
    have heq_p2 : S3 * (a2 * a2 + a2 + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
        (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (a3 * a3 + a3 + 1) =
        2 * (N3 * (a2 * a2) * q1 ^ 4 * q2 ^ 4 * (a3 * a3)) + 1 := by
      rw [show S3 * (a2 * a2 + a2 + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
          (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (a3 * a3 + a3 + 1) =
          S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
          (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) by ring, heq3]; ring
    have hS4_lt : S3 * (a2 * a2 + a2 + 1) < 2 * (N3 * (a2 * a2)) :=
      overflow_3_mixed (le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _)))
        (show q1 ^ 4 + 1 ≤ q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1 by omega)
        (show q2 ^ 4 + 1 ≤ q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1 by omega)
        (show a3 * a3 + 1 ≤ a3 * a3 + a3 + 1 by omega)
        (Nat.pow_pos (show 0 < q1 by omega)) heq_p2
    have hnot4 : ¬ (2 * (N3 * (a2 * a2)) ≤ S3 * (a2 * a2 + a2 + 1)) := hS4_lt.not_ge
    simp only [hnot4, ↓reduceIte, List.any_eq_true, nat_beq_eq_beq, beq_iff_eq] at hcov_a2
    obtain ⟨⟨p2', hi_b⟩, hmem2, hp2'_eq⟩ := hcov_a2
    subst hp2'_eq
    by_cases hq1_lt3 : q1 < a3
    · by_cases hq2_lt3 : q2 < a3
      · have hchk3 := list_extract (fun e => checkO3One e.1 e.2) checkO3List
          (fun ⟨a, b⟩ l h => by
            unfold checkO3List at h; simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
            split at h
            · rename_i hhd; exact ⟨hhd, h⟩
            · simp at h) p2SpecsF (p2', hi_b) ho3 hmem2
        exact checkO3One_sound ha2_ge18 ha2_lt_q1 h12 hq2_lt3 hq1_4 hadm_q1 hq2_4 hmod3 hq2_5
          (by rw [show S3 * (p2' * p2' + p2' + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
              (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (a3 * a3 + a3 + 1) =
              S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
              (p2' * p2' + p2' + 1) * (a3 * a3 + a3 + 1) by ring, heq3]; ring) hchk3
      · have hchk4 := list_extract (fun e => checkO4One e.1 e.2) checkO4List
          (fun ⟨a, b⟩ l h => by
            unfold checkO4List at h; simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
            split at h
            · rename_i hhd; exact ⟨hhd, h⟩
            · simp at h) p2SpecsF (p2', hi_b) ho4 hmem2
        exact checkO4One_sound ha2_ge18 ha2_lt_q1 hq1_lt3 (show a3 < q2 by omega)
          hadm_q1 hm3
          (by rw [show S3 * (p2' * p2' + p2' + 1) * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
              (a3 * a3 + a3 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) =
              S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
              (p2' * p2' + p2' + 1) * (a3 * a3 + a3 + 1) by ring, heq3]; ring) hchk4
    · have hchk5 := list_extract (fun e => checkO5One e.1 e.2) checkO5List
        (fun ⟨a, b⟩ l h => by
          unfold checkO5List at h; simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
          split at h
          · rename_i hhd; exact ⟨hhd, h⟩
          · simp at h) p2SpecsF (p2', hi_b) ho5 hmem2
      exact checkO5One_sound ha2_ge18 h23 (show a3 < q1 by omega) h12 hadm3
        hq1_4 hq1_3 hq1_5
        (by rw [show S3 * (p2' * p2' + p2' + 1) * (a3 * a3 + a3 + 1) *
            (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) =
            S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
            (p2' * p2' + p2' + 1) * (a3 * a3 + a3 + 1) by ring, heq3]; ring) hchk5

end UALBF.QPN.Div15ConfigF
