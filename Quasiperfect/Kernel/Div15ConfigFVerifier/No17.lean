import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Quasiperfect.Kernel.Div15ConfigFVerifier.Subcases
/-!
# Soundness of `17 ∤ N` Subcase Checkers for Config F (`(4, 6, 4, 4, 2^3)`)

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

lemma overflow_4_mixed {N1 S1 a sa b sb c sc d sd : ℕ} (hS1 : 2 ≤ S1)
    (ha : a + 1 ≤ sa) (hb : b + 1 ≤ sb) (hc : c + 1 ≤ sc) (hd : d + 1 ≤ sd)
    (ha_pos : 1 ≤ a) (hb_pos : 1 ≤ b) (hc_pos : 1 ≤ c) (hd_pos : 1 ≤ d)
    (heq : S1 * sa * sb * sc * sd = 2 * (N1 * a * b * c * d) + 1) : S1 < 2 * N1 := by
  by_contra hge; push Not at hge
  have h1 : (a + 1) * (b + 1) * (c + 1) * (d + 1) ≤ sa * sb * sc * sd :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc) hd
  have h2 : (a + 1) * (b + 1) * (c + 1) * (d + 1) =
      a * b * c * d + a * b * c + a * b * d + a * c * d + b * c * d +
      a * b + a * c + a * d + b * c + b * d + c * d + a + b + c + d + 1 := by ring
  have h3 : a * b * c * d + 2 ≤ sa * sb * sc * sd := by omega
  have h4 : 2 * N1 * (a * b * c * d) ≤ S1 * (a * b * c * d) := Nat.mul_le_mul_right _ hge
  have h5 : S1 * (a * b * c * d) + S1 * 2 ≤ S1 * (sa * sb * sc * sd) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S1 h3
  have hre : S1 * (sa * sb * sc * sd) = 2 * N1 * (a * b * c * d) + 1 := by
    calc S1 * (sa * sb * sc * sd) = S1 * sa * sb * sc * sd := by ring
      _ = 2 * (N1 * a * b * c * d) + 1 := heq
      _ = 2 * N1 * (a * b * c * d) + 1 := by ring
  omega

lemma checkNo17Ge67Pair_sound {N1 S1 q2 hi_p1 a1 a2 a3 : ℕ}
    (hN1 : 1 ≤ N1) (hS1 : 2 ≤ S1)
    (hS1_16 : S1 % 16 = 1 ∨ S1 % 16 = 3 ∨ S1 % 16 = 9 ∨ S1 % 16 = 11)
    (hq2_ge : 7 ≤ q2) (hq2_4 : q2 % 4 = 3)
    (ha1_ge : 41 ≤ a1) (h12 : a1 < a2) (h23 : a2 < a3)
    (hadm1 : isAdmissibleV2 a1 = true) (hm1 : a1 % 24 = 17 ∨ a1 % 24 = 23)
    (hm2 : a2 % 24 = 17 ∨ a2 % 24 = 23) (ha2_p : a2.Prime) (hcat2 : isCattaneoBadV2 a2 = false)
    (hm3 : a3 % 24 = 17 ∨ a3 % 24 = 23)
    (h16 : (S1 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) % 16 = 3)
    (heq : S1 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) =
      2 * (N1 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) + 1)
    (hchk : checkNo17Ge67Pair N1 S1 q2 hi_p1 = true) : False := by
  set N2 := N1 * q2 ^ 4
  set S2 := S1 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1)
  have hN2 : 1 ≤ N2 := Nat.mul_pos hN1 (Nat.pow_pos (by omega))
  have hS2 : 2 ≤ S2 := le_trans hS1 (Nat.le_mul_of_pos_right S1 (Nat.succ_pos _))
  have hS2_lt : S2 < 2 * N2 :=
    overflow_3_mixed hS2 (by omega) (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq
  unfold checkNo17Ge67Pair at hchk
  rw [pow4_eq, sigma4_eq] at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot2 : ¬ (2 * (N1 * q2 ^ 4) ≤ S1 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1)) := hS2_lt.not_ge
  simp only [hnot2, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hub3, htree⟩ := hchk
  unfold checkUB3 at hub3
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
  have ha1_le : a1 ≤ hi_p1 := by
    clear htree
    by_contra hgt; push Not at hgt
    exact ub3_mixed (by omega) hub3
      (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
      (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
      (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega)) heq
  have ha1_ok := checkRangeTree_sound _ hi_p1 (Nat.log2 (hi_p1 - 41 + 1) + 1) 41 htree a1
    ha1_ge (by have := lt_two_pow_log2_succ (hi_p1 - 41 + 1); omega) ha1_le
  simp only [hadm1, ↓reduceIte] at ha1_ok
  have hS2_16 := mul_mod16_valid hS1_16 (by
    rcases sigma4_mod16_of_mod4 hq2_4 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h)))
  exact checkP3Pair_sound hN2 hS2 hS2_16 hm1 h12 h23 hm2 ha2_p hcat2 hm3 h16 heq ha1_ok

lemma checkNo17Ge67One_sound {q1 hi_q2 q2 a1 a2 a3 : ℕ} {q2s : List (ℕ × ℕ)}
    (hq1_ge : 7 ≤ q1) (hq1_4 : q1 % 4 = 3)
    (h12 : q1 < q2) (hq2_4 : q2 % 4 = 3) (hmod3 : q2 % 3 = q1 % 3)
    (hadm_q2 : isAdmissibleV4 q2 = true)
    (ha1_ge : 41 ≤ a1) (ha2_ge : 71 ≤ a2) (ha3_ge : 89 ≤ a3)
    (hp12 : a1 < a2) (hp23 : a2 < a3)
    (hadm1 : isAdmissibleV2 a1 = true) (hm1 : a1 % 24 = 17 ∨ a1 % 24 = 23)
    (hm2 : a2 % 24 = 17 ∨ a2 % 24 = 23) (ha2_p : a2.Prime) (hcat2 : isCattaneoBadV2 a2 = false)
    (hm3 : a3 % 24 = 17 ∨ a3 % 24 = 23)
    (h16 : (S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) % 16 = 3)
    (heq : S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) =
      2 * (N0_C * q1 ^ 4 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) + 1)
    (hchk : checkNo17Ge67One q1 hi_q2 q2s = true) : False := by
  set N1 := N0_C * q1 ^ 4
  set S1 := S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1)
  have hN1 : 1 ≤ N1 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hS1 : 2 ≤ S1 := le_trans (by decide : 2 ≤ S0_C) (Nat.le_mul_of_pos_right S0_C (Nat.succ_pos _))
  unfold checkNo17Ge67One at hchk
  rw [pow4_eq, sigma4_eq] at hchk
  simp only [Bool.and_eq_true, nat_mul_eq, nat_add_eq, nat_sub_eq, nat_mod_eq,
    Nat.ble_eq, List.all_eq_true] at hchk
  obtain ⟨⟨hub_q2, hcov_q2⟩, hall_q2⟩ := hchk
  have hq2_le : q2 ≤ hi_q2 := by
    clear hcov_q2 hall_q2
    by_contra hgt; push Not at hgt
    have hq2' := sigma4_mul_lt_succ_mul_pow4 (show hi_q2 + 1 ≤ q2 by omega)
    have h1 := sigma2_mul_lt_succ_mul_sq (show 40 + 1 ≤ a1 by omega)
    have h2 := sigma2_mul_lt_succ_mul_sq (show 70 + 1 ≤ a2 by omega)
    have h3 := sigma2_mul_lt_succ_mul_sq (show 88 + 1 ≤ a3 by omega)
    have hmall := Nat.mul_lt_mul'' hq2' (Nat.mul_lt_mul'' h1 (Nat.mul_lt_mul'' h2 h3))
    have hconst : 41 * 71 * 89 = 259079 ∧ 40 * 70 * 88 = 246400 := by decide
    have hlhs : S1 * (((q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * hi_q2) *
        (((a1 * a1 + a1 + 1) * 40) * (((a2 * a2 + a2 + 1) * 70) * ((a3 * a3 + a3 + 1) * 88)))) <
        S1 * (((hi_q2 + 1) * q2 ^ 4) * ((41 * (a1 * a1)) * ((71 * (a2 * a2)) * (89 * (a3 * a3))))) :=
      Nat.mul_lt_mul_of_pos_left hmall (by omega)
    have hrhs : S1 * (((hi_q2 + 1) * q2 ^ 4) * ((41 * (a1 * a1)) * ((71 * (a2 * a2)) * (89 * (a3 * a3))))) ≤
        2 * N1 * (hi_q2 * 40 * 70 * 88) * (q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) := by
      have hmul := Nat.mul_le_mul_right (q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) hub_q2
      calc S1 * (((hi_q2 + 1) * q2 ^ 4) * ((41 * (a1 * a1)) * ((71 * (a2 * a2)) * (89 * (a3 * a3)))))
          = (S1 * 259079 * (hi_q2 + 1)) * (q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) := by
              rw [← hconst.1]; ring
        _ ≤ (2 * N1 * 246400 * hi_q2) * (q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) := hmul
        _ = 2 * N1 * (hi_q2 * 40 * 70 * 88) * (q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) := by
              rw [← hconst.2]; ring
    have hre : S1 * (((q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * hi_q2) *
        (((a1 * a1 + a1 + 1) * 40) * (((a2 * a2 + a2 + 1) * 70) * ((a3 * a3 + a3 + 1) * 88)))) =
        2 * N1 * (hi_q2 * 40 * 70 * 88) * (q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) +
        hi_q2 * 40 * 70 * 88 := by
      have : S1 * (((q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * hi_q2) *
          (((a1 * a1 + a1 + 1) * 40) * (((a2 * a2 + a2 + 1) * 70) * ((a3 * a3 + a3 + 1) * 88)))) =
          (S1 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
          (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) * (hi_q2 * 40 * 70 * 88) := by
        ring
      rw [this, heq]; ring
    omega
  have hcov_ok := checkRangeTree_sound _ hi_q2 (Nat.log2 (hi_q2 - (q1 + 1) + 1) + 1) (q1 + 1)
    hcov_q2 q2 (by omega) (by have := lt_two_pow_log2_succ (hi_q2 - (q1 + 1) + 1); omega) hq2_le
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Bool.and_eq_true,
    hmod3, hadm_q2, and_self, ↓reduceIte,
    List.any_eq_true, nat_beq_eq_beq, beq_iff_eq] at hcov_ok
  obtain ⟨⟨q2', hi_p1⟩, hmem, hq2'_eq⟩ := hcov_ok
  subst hq2'_eq
  have hpair := hall_q2 (q2', hi_p1) hmem
  have hS0_16 : S0_C % 16 = 1 ∨ S0_C % 16 = 3 ∨ S0_C % 16 = 9 ∨ S0_C % 16 = 11 := by decide
  have hS1_16 := mul_mod16_valid hS0_16 (by
    rcases sigma4_mod16_of_mod4 hq1_4 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h)))
  exact checkNo17Ge67Pair_sound hN1 hS1 hS1_16 (by omega) hq2_4 ha1_ge hp12 hp23
    hadm1 hm1 hm2 ha2_p hcat2 hm3 h16 heq hpair

lemma checkNo17SmallQ1_sound {q1 hi_b q2 a1 a2 a3 : ℕ}
    (hq1_ge : 7 ≤ q1) (hq1_4 : q1 % 4 = 3)
    (h12 : q1 < q2) (hq2_4 : q2 % 4 = 3) (hmod3 : q2 % 3 = q1 % 3) (hq2_5 : q2 % 5 ≠ 1)
    (hadm_q2 : isAdmissibleV4 q2 = true)
    (ha1_ge : 41 ≤ a1) (hp12 : a1 < a2) (hp23 : a2 < a3)
    (hq2_ne1 : q2 ≠ a1) (hq2_ne2 : q2 ≠ a2) (hq2_ne3 : q2 ≠ a3)
    (hadm1 : isAdmissibleV2 a1 = true) (hm1 : a1 % 24 = 17 ∨ a1 % 24 = 23)
    (hadm2 : isAdmissibleV2 a2 = true) (hm2 : a2 % 24 = 17 ∨ a2 % 24 = 23)
    (ha2_p : a2.Prime) (hcat2 : isCattaneoBadV2 a2 = false)
    (hm3 : a3 % 24 = 17 ∨ a3 % 24 = 23)
    (h16 : (S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) % 16 = 3)
    (heq : S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) =
      2 * (N0_C * q1 ^ 4 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) + 1)
    (hchk : checkNo17SmallQ1 q1 hi_b = true) : False := by
  set N1 := N0_C * q1 ^ 4
  set S1 := S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1)
  have hN1 : 1 ≤ N1 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hS1 : 2 ≤ S1 := le_trans (by decide : 2 ≤ S0_C) (Nat.le_mul_of_pos_right S0_C (Nat.succ_pos _))
  have hS0_16 : S0_C % 16 = 1 ∨ S0_C % 16 = 3 ∨ S0_C % 16 = 9 ∨ S0_C % 16 = 11 := by decide
  have hS1_16 := mul_mod16_valid hS0_16 (by
    rcases sigma4_mod16_of_mod4 hq1_4 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h)))
  unfold checkNo17SmallQ1 at hchk
  rw [pow4_eq, sigma4_eq] at hchk
  simp only [Bool.and_eq_true, nat_mul_eq, nat_add_eq, nat_sub_eq, nat_mod_eq] at hchk
  obtain ⟨⟨hub4, htree_q2⟩, htree_p1⟩ := hchk
  unfold checkUB4 at hub4
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub4
  by_cases hq2_lt1 : q2 < a1
  · clear htree_p1
    have hq2_le : q2 ≤ hi_b := by
      clear htree_q2
      by_contra hgt; push Not at hgt
      exact ub4_mixed (by omega) hub4
        (sigma4_mul_lt_succ_mul_pow4 (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega)) heq
    have hq2_ok := checkRangeTree_sound _ hi_b (Nat.log2 (hi_b - (q1 + 1) + 1) + 1) (q1 + 1)
      htree_q2 q2 (by omega) (by have := lt_two_pow_log2_succ (hi_b - (q1 + 1) + 1); omega) hq2_le
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Bool.and_eq_true,
      Nat.beq_eq, hmod3, hadm_q2, and_self, ↓reduceIte,
      pow4_eq, sigma4_eq, Nat.ble_eq] at hq2_ok
    set N2 := N1 * q2 ^ 4
    set S2 := S1 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1)
    have hS2_lt : S2 < 2 * N2 :=
      overflow_3_mixed (le_trans hS1 (Nat.le_mul_of_pos_right S1 (Nat.succ_pos _)))
        (by omega) (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq
    have hnot2 : ¬ (2 * N2 ≤ S2) := hS2_lt.not_ge
    simp only [hnot2, ↓reduceIte, Bool.and_eq_true] at hq2_ok
    obtain ⟨hub3, htree1⟩ := hq2_ok
    unfold checkUB3 at hub3
    simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
    have ha1_le : a1 ≤ 250 := by
      clear htree1 htree_q2 hub4
      by_contra hgt; push Not at hgt
      exact ub3_mixed (Nat.mul_pos (by omega) (Nat.succ_pos _)) hub3
        (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega)) heq
    have ha1_ok := checkRangeTree_sound _ 250 8 41 htree1 a1 ha1_ge (by omega) ha1_le
    simp only [hadm1, ↓reduceIte] at ha1_ok
    have hS2_16 := mul_mod16_valid hS1_16 (by
      rcases sigma4_mod16_of_mod4 hq2_4 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h)))
    exact checkP3Pair_sound (Nat.mul_pos hN1 (Nat.pow_pos (by omega)))
      (le_trans hS1 (Nat.le_mul_of_pos_right S1 (Nat.succ_pos _))) hS2_16 hm1 hp12 hp23
      hm2 ha2_p hcat2 hm3 h16 heq ha1_ok
  · clear htree_q2
    have ha1_lt_q2 : a1 < q2 := by omega
    have ha1_le : a1 ≤ hi_b := by
      clear htree_p1
      by_contra hgt; push Not at hgt
      exact ub4_mixed (by omega) hub4
        (sigma4_mul_lt_succ_mul_pow4 (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega)) heq
    have ha1_ok := checkRangeTree_sound _ hi_b (Nat.log2 (hi_b - 41 + 1) + 1) 41 htree_p1 a1
      ha1_ge (by have := lt_two_pow_log2_succ (hi_b - 41 + 1); omega) ha1_le
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, hadm1, ↓reduceIte,
      Nat.ble_eq] at ha1_ok
    set N2 := N1 * (a1 * a1)
    set S2 := S1 * (a1 * a1 + a1 + 1)
    have hN2 : 1 ≤ N2 := Nat.mul_pos hN1 (Nat.mul_pos (by omega) (by omega))
    have hS2 : 2 ≤ S2 := le_trans hS1 (Nat.le_mul_of_pos_right S1 (Nat.succ_pos _))
    have heq_p1 : S2 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (a2 * a2 + a2 + 1) *
        (a3 * a3 + a3 + 1) = 2 * (N2 * q2 ^ 4 * (a2 * a2) * (a3 * a3)) + 1 := by
      dsimp only [N2, S2]; linarith
    have hS2_lt : S2 < 2 * N2 :=
      overflow_3_mixed hS2 (by omega) (by omega) (by omega) (Nat.pow_pos (by omega)) heq_p1
    have hnot2 : ¬ (2 * N2 ≤ S2) := hS2_lt.not_ge
    simp only [hnot2, ↓reduceIte, Bool.and_eq_true] at ha1_ok
    obtain ⟨⟨hub3, htree_q2'⟩, htree_p2'⟩ := ha1_ok
    unfold checkUB3 at hub3
    simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
    by_cases hq2_lt2 : q2 < a2
    · clear htree_p2'
      have hq2_le : q2 ≤ 300 := by
        clear htree_q2' htree_p1 hub4
        by_contra hgt; push Not at hgt
        exact ub3_mixed (by omega) hub3
          (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega))
          (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
          (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega)) heq_p1
      have hq2_ok := checkRangeTree_sound _ 300 (Nat.log2 (300 - (a1 + 1) + 1) + 1) (a1 + 1)
        htree_q2' q2 (by omega) (by have := lt_two_pow_log2_succ (300 - (a1 + 1) + 1); omega) hq2_le
      simp only [Nat.beq_eq, hmod3, hadm_q2, and_self, ↓reduceIte,
        pow4_eq, sigma4_eq] at hq2_ok
      have hS2_16 : S2 % 16 = 1 ∨ S2 % 16 = 3 ∨ S2 % 16 = 9 ∨ S2 % 16 = 11 := by
        rcases odd_sq_mod16_of_mod24 hm1 with h | h | h | h
        · exact mul_mod16_valid hS1_16 (Or.inr (Or.inl h))
        · exact mul_mod16_valid hS1_16 (Or.inr (Or.inr (Or.inr h)))
        · exact mul_mod16_valid hS1_16 (Or.inl h)
        · exact mul_mod16_valid hS1_16 (Or.inr (Or.inr (Or.inl h)))
      have hS3_16 := mul_mod16_valid hS2_16 (by
        rcases sigma4_mod16_of_mod4 hq2_4 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h)))
      exact checkTailV2V2_sound (Nat.mul_pos hN2 (Nat.pow_pos (by omega)))
        (le_trans hS2 (Nat.le_mul_of_pos_right S2 (Nat.succ_pos _)))
        hS3_16 hq2_lt2 hp23 hm2 ha2_p hcat2 hm3
        (by rw [show S2 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (a2 * a2 + a2 + 1) *
            (a3 * a3 + a3 + 1) = S1 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
            (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) by dsimp only [S2]; ring]
            exact h16)
        heq_p1 hq2_ok
    · clear htree_q2'
      have ha2_lt_q2 : a2 < q2 := by omega
      have ha2_le : a2 ≤ 300 := by
        clear htree_p2' htree_p1 hub4
        by_contra hgt; push Not at hgt
        exact ub3_mixed (by omega) hub3
          (sigma4_mul_lt_succ_mul_pow4 (by clear hub3; omega))
          (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega))
          (sigma2_mul_lt_succ_mul_sq (by clear hub3; omega)) heq_p1
      have ha2_ok := checkRangeTree_sound _ 300 (Nat.log2 (300 - (a1 + 1) + 1) + 1) (a1 + 1)
        htree_p2' a2 (by omega) (by have := lt_two_pow_log2_succ (300 - (a1 + 1) + 1); omega) ha2_le
      simp only [hadm2, ↓reduceIte, Bool.and_eq_true] at ha2_ok
      obtain ⟨h_v4v2, h_v2v4⟩ := ha2_ok
      have hN3' : 1 ≤ N2 * (a2 * a2) := Nat.mul_pos hN2 (Nat.mul_pos (by omega) (by omega))
      have hS3' : 2 ≤ S2 * (a2 * a2 + a2 + 1) :=
        le_trans hS2 (Nat.le_mul_of_pos_right S2 (Nat.succ_pos _))
      by_cases hq2_lt3 : q2 < a3
      · exact checkTailV4V2_sound hN3' hS3' ha2_lt_q2 hq2_lt3 (by omega)
          (by omega) hq2_5
          (by rw [show S2 * (a2 * a2 + a2 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
              (a3 * a3 + a3 + 1) = S2 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
              (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) by ring, heq_p1]; ring) h_v4v2
      · exact checkTailV2V4_sound hN3' hS3' hp23 (show a3 < q2 by omega) (by omega) hm3
          (by rw [show S2 * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) *
              (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) = S2 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
              (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) by ring, heq_p1]; ring) h_v2v4

lemma refute_configF_no17 {q1 q2 a1 a2 a3 : ℕ}
    (hq1_gt5 : 5 < q1) (hq1_4 : q1 % 4 = 3) (hadm_q1 : isAdmissibleV4 q1 = true)
    (h12 : q1 < q2) (hq2_4 : q2 % 4 = 3) (hmod3 : q2 % 3 = q1 % 3) (hq2_5 : q2 % 5 ≠ 1)
    (hadm_q2 : isAdmissibleV4 q2 = true)
    (ha1_17 : a1 ≠ 17) (hp12 : a1 < a2) (hp23 : a2 < a3)
    (hq2_ne1 : q2 ≠ a1) (hq2_ne2 : q2 ≠ a2) (hq2_ne3 : q2 ≠ a3)
    (ha1_p : a1.Prime) (hm1 : a1 % 24 = 17 ∨ a1 % 24 = 23) (ht1 : isTableExcluded a1 = false)
    (hadm1 : isAdmissibleV2 a1 = true)
    (ha2_p : a2.Prime) (hm2 : a2 % 24 = 17 ∨ a2 % 24 = 23) (ht2 : isTableExcluded a2 = false)
    (hadm2 : isAdmissibleV2 a2 = true) (hcat2 : isCattaneoBadV2 a2 = false)
    (ha3_p : a3.Prime) (hm3 : a3 % 24 = 17 ∨ a3 % 24 = 23) (ht3 : isTableExcluded a3 = false)
    (h16 : (S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) % 16 = 3)
    (heq : S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) =
      2 * (N0_C * q1 ^ 4 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) + 1)
    (hcov : checkNo17Q1Cover = true)
    (hq23 : checkNo17SmallQ1 23 165 = true)
    (hq43 : checkNo17SmallQ1 43 89 = true)
    (hge67 : no17Ge67SpecsF.all (fun e => checkNo17Ge67One e.1 e.2.1 e.2.2) = true) : False := by
  have ha1_ge : 41 ≤ a1 := by
    by_contra h; push Not at h
    have := small_admissible_no17 (by omega) ha1_17 hm1 ht1 ha1_p; omega
  have ha2_ge : 71 ≤ a2 := by
    by_contra h; push Not at h
    have := small_admissible_no17 (by omega) (by omega) hm2 ht2 ha2_p; omega
  have ha3_ge : 89 ≤ a3 := by
    by_contra h; push Not at h
    have := small_admissible_no17 (by omega) (by omega) hm3 ht3 ha3_p; omega
  have hq1_le : q1 ≤ 108 := by
    clear hcov hq23 hq43 hge67
    by_contra hgt; push Not at hgt
    have hq1' := sigma4_mul_lt_succ_mul_pow4 (show 108 + 1 ≤ q1 by omega)
    have hq2' := sigma4_mul_lt_succ_mul_pow4 (show 108 + 1 ≤ q2 by omega)
    have h1 := sigma2_mul_lt_succ_mul_sq (show 40 + 1 ≤ a1 by omega)
    have h2 := sigma2_mul_lt_succ_mul_sq (show 70 + 1 ≤ a2 by omega)
    have h3 := sigma2_mul_lt_succ_mul_sq (show 88 + 1 ≤ a3 by omega)
    have hmall := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hq1' hq2')
      (Nat.mul_lt_mul'' h1 (Nat.mul_lt_mul'' h2 h3))
    have hnum : S0_C * (109 * 109 * 41 * 71 * 89) ≤ 2 * N0_C * (108 * 108 * 40 * 70 * 88) := by
      decide
    have hlhs : S0_C * (((q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * 108) *
        ((q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * 108) *
        (((a1 * a1 + a1 + 1) * 40) * (((a2 * a2 + a2 + 1) * 70) * ((a3 * a3 + a3 + 1) * 88)))) <
        S0_C * (((109 * q1 ^ 4) * (109 * q2 ^ 4)) *
        ((41 * (a1 * a1)) * ((71 * (a2 * a2)) * (89 * (a3 * a3))))) :=
      Nat.mul_lt_mul_of_pos_left hmall (by decide)
    have hrhs : S0_C * (((109 * q1 ^ 4) * (109 * q2 ^ 4)) *
        ((41 * (a1 * a1)) * ((71 * (a2 * a2)) * (89 * (a3 * a3))))) ≤
        2 * N0_C * (108 * 108 * 40 * 70 * 88) *
        (q1 ^ 4 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) := by
      have := Nat.mul_le_mul_right (q1 ^ 4 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) hnum
      linarith
    have hre : S0_C * (((q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * 108) *
        ((q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * 108) *
        (((a1 * a1 + a1 + 1) * 40) * (((a2 * a2 + a2 + 1) * 70) * ((a3 * a3 + a3 + 1) * 88)))) =
        2 * N0_C * (108 * 108 * 40 * 70 * 88) *
        (q1 ^ 4 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) +
        108 * 108 * 40 * 70 * 88 := by
      have : S0_C * (((q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * 108) *
          ((q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * 108) *
          (((a1 * a1 + a1 + 1) * 40) * (((a2 * a2 + a2 + 1) * 70) * ((a3 * a3 + a3 + 1) * 88)))) =
          (S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
          (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) *
          (108 * 108 * 40 * 70 * 88) := by ring
      rw [this, heq]; ring
    omega
  unfold checkNo17Q1Cover at hcov
  have hcov_q1 := checkRangeTree_sound _ 108 7 7 hcov q1 (by omega) (by omega) hq1_le
  rw [pow4_eq, sigma4_eq] at hcov_q1
  simp only [hadm_q1, nat_mul_eq, NumberTheory.ReflectivePrimitives.cond_eq_ite,
    Nat.ble_eq, ↓reduceIte] at hcov_q1
  have hS1_lt : S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) < 2 * (N0_C * q1 ^ 4) :=
    overflow_4_mixed (le_trans (by decide : 2 ≤ S0_C)
      (Nat.le_mul_of_pos_right S0_C (Nat.succ_pos _)))
      (by omega) (by omega) (by omega) (by omega)
      (Nat.pow_pos (by omega)) (Nat.mul_pos (by omega) (by omega))
      (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)) heq
  have hnot1 : ¬ (2 * (N0_C * q1 ^ 4) ≤ S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1)) :=
    hS1_lt.not_ge
  simp only [hnot1, ↓reduceIte, Bool.or_eq_true, Nat.beq_eq] at hcov_q1
  simp only [no17Ge67SpecsF, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at hge67
  obtain ⟨h67, h79, h83, h103, h107⟩ := hge67
  rcases hcov_q1 with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · exact checkNo17SmallQ1_sound (by omega) hq1_4 h12 hq2_4 hmod3 hq2_5 hadm_q2
      ha1_ge hp12 hp23 hq2_ne1 hq2_ne2 hq2_ne3 hadm1 hm1 hadm2 hm2 ha2_p hcat2 hm3 h16 heq hq23
  · exact checkNo17SmallQ1_sound (by omega) hq1_4 h12 hq2_4 hmod3 hq2_5 hadm_q2
      ha1_ge hp12 hp23 hq2_ne1 hq2_ne2 hq2_ne3 hadm1 hm1 hadm2 hm2 ha2_p hcat2 hm3 h16 heq hq43
  · exact checkNo17Ge67One_sound (by omega) hq1_4 h12 hq2_4 hmod3 hadm_q2
      ha1_ge ha2_ge ha3_ge hp12 hp23 hadm1 hm1 hm2 ha2_p hcat2 hm3 h16 heq h67
  · exact checkNo17Ge67One_sound (by omega) hq1_4 h12 hq2_4 hmod3 hadm_q2
      ha1_ge ha2_ge ha3_ge hp12 hp23 hadm1 hm1 hm2 ha2_p hcat2 hm3 h16 heq h79
  · exact checkNo17Ge67One_sound (by omega) hq1_4 h12 hq2_4 hmod3 hadm_q2
      ha1_ge ha2_ge ha3_ge hp12 hp23 hadm1 hm1 hm2 ha2_p hcat2 hm3 h16 heq h83
  · exact checkNo17Ge67One_sound (by omega) hq1_4 h12 hq2_4 hmod3 hadm_q2
      ha1_ge ha2_ge ha3_ge hp12 hp23 hadm1 hm1 hm2 ha2_p hcat2 hm3 h16 heq h103
  · exact checkNo17Ge67One_sound (by omega) hq1_4 h12 hq2_4 hmod3 hadm_q2
      ha1_ge ha2_ge ha3_ge hp12 hp23 hadm1 hm1 hm2 ha2_p hcat2 hm3 h16 heq h107

end UALBF.QPN.Div15ConfigF
