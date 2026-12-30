import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Quasiperfect.Kernel.Div15ConfigCVerifier.Subcases
/-!
# `17 ∤ N` Subcase & Shared List/Bound Helpers for `15 ∣ N` Config C

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigC

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15Mixed
open UALBF.QPN.Div15ConfigDE

lemma list_extract {α : Type} (f : α → Bool) (chk : List α → Bool)
    (hstep : ∀ a l, chk (a :: l) = true → f a = true ∧ chk l = true) :
    ∀ l a, chk l = true → a ∈ l → f a = true
  | [], _, _, hmem => by simp at hmem
  | hd :: tl, a, hchk, hmem => by
    obtain ⟨hhd, htl⟩ := hstep hd tl hchk
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact hhd
    · exact list_extract f chk hstep tl a htl hmem'

lemma ub4_mixed {N3 S3 hi a sa b sb c sc d sd : ℕ}
    (hS3 : 0 < S3)
    (hub : S3 * ((hi + 1) * (hi + 1) * ((hi + 1) * (hi + 1))) ≤
      2 * N3 * (hi * hi * (hi * hi)))
    (ha : sa * hi < (hi + 1) * a) (hb : sb * hi < (hi + 1) * b)
    (hc : sc * hi < (hi + 1) * c) (hd : sd * hi < (hi + 1) * d)
    (heq : S3 * sa * sb * sc * sd = 2 * (N3 * a * b * c * d) + 1) : False := by
  have hmall := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' ha hb) (Nat.mul_lt_mul'' hc hd)
  have h1 : S3 * (((sa * hi) * (sb * hi)) * ((sc * hi) * (sd * hi))) <
      S3 * ((((hi + 1) * a) * ((hi + 1) * b)) * (((hi + 1) * c) * ((hi + 1) * d))) :=
    Nat.mul_lt_mul_of_pos_left hmall hS3
  have h2 : S3 * ((((hi + 1) * a) * ((hi + 1) * b)) * (((hi + 1) * c) * ((hi + 1) * d))) ≤
      2 * N3 * (hi * hi * (hi * hi)) * (a * b * c * d) := by
    have := Nat.mul_le_mul_right (a * b * c * d) hub; linarith
  have h3 : S3 * (((sa * hi) * (sb * hi)) * ((sc * hi) * (sd * hi))) =
      2 * N3 * (hi * hi * (hi * hi)) * (a * b * c * d) + hi * hi * (hi * hi) := by
    have : S3 * (((sa * hi) * (sb * hi)) * ((sc * hi) * (sd * hi))) =
        (S3 * sa * sb * sc * sd) * (hi * hi * (hi * hi)) := by ring
    rw [this, heq]; ring
  omega

lemma overflow_4_sq {Nq Sq a b c d : ℕ} (hSq : 2 ≤ Sq) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) (hd : 1 ≤ d)
    (heq : Sq * (a * a + a + 1) * (b * b + b + 1) * (c * c + c + 1) * (d * d + d + 1) =
      2 * (Nq * (a * a) * (b * b) * (c * c) * (d * d)) + 1) : Sq < 2 * Nq := by
  by_contra hge; push Not at hge
  have h1 : (a * a + 1) * (b * b + 1) * (c * c + 1) * (d * d + 1) ≤
      (a * a + a + 1) * (b * b + b + 1) * (c * c + c + 1) * (d * d + d + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  have h2 : (a * a + 1) * (b * b + 1) * (c * c + 1) * (d * d + 1) =
      (a * a) * (b * b) * (c * c) * (d * d) +
      (a * a) * (b * b) * (c * c) + (a * a) * (b * b) * (d * d) +
      (a * a) * (c * c) * (d * d) + (b * b) * (c * c) * (d * d) +
      (a * a) * (b * b) + (a * a) * (c * c) + (a * a) * (d * d) +
      (b * b) * (c * c) + (b * b) * (d * d) + (c * c) * (d * d) +
      a * a + b * b + c * c + d * d + 1 := by ring
  have hpos : 1 ≤ a * a := Nat.mul_pos ha ha
  have hdiff : (a * a) * (b * b) * (c * c) * (d * d) + 2 ≤
      (a * a + a + 1) * (b * b + b + 1) * (c * c + c + 1) * (d * d + d + 1) := by omega
  have ha' : 2 * Nq * ((a * a) * (b * b) * (c * c) * (d * d)) ≤
      Sq * ((a * a) * (b * b) * (c * c) * (d * d)) := Nat.mul_le_mul_right _ hge
  have hb' : Sq * ((a * a) * (b * b) * (c * c) * (d * d)) + Sq * 2 ≤
      Sq * ((a * a + a + 1) * (b * b + b + 1) * (c * c + c + 1) * (d * d + d + 1)) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left Sq hdiff
  have hre : Sq * ((a * a + a + 1) * (b * b + b + 1) * (c * c + c + 1) * (d * d + d + 1)) =
      2 * Nq * ((a * a) * (b * b) * (c * c) * (d * d)) + 1 := by
    calc Sq * ((a * a + a + 1) * (b * b + b + 1) * (c * c + c + 1) * (d * d + d + 1))
        = Sq * (a * a + a + 1) * (b * b + b + 1) * (c * c + c + 1) * (d * d + d + 1) := by ring
      _ = 2 * (Nq * (a * a) * (b * b) * (c * c) * (d * d)) + 1 := heq
      _ = 2 * Nq * ((a * a) * (b * b) * (c * c) * (d * d)) + 1 := by ring
  omega

lemma checkNo17Q_sound {q hi1 a1 a2 a3 a4 : ℕ} {p1s : List (ℕ × ℕ)}
    (hq8 : q % 8 = 5 ∨ q % 8 = 7) (hq_ge : 7 ≤ q)
    (ha1_ge : 41 ≤ a1) (ha1_neq : a1 ≠ q)
    (h12 : a1 < a2) (h23 : a2 < a3) (h34 : a3 < a4)
    (hadm1 : isAdmissibleV2 a1 = true) (hm1 : a1 % 24 = 17 ∨ a1 % 24 = 23)
    (hadm2 : isAdmissibleV2 a2 = true) (hm2 : a2 % 24 = 17 ∨ a2 % 24 = 23)
    (hm3 : a3 % 24 = 17 ∨ a3 % 24 = 23) (ha3_p : a3.Prime) (hcat3 : isCattaneoBadV2 a3 = false)
    (hm4 : a4 % 24 = 17 ∨ a4 % 24 = 23)
    (h16 : (S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1)) % 16 = 3)
    (heq : S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) =
      2 * (N0_C * q ^ 6 * (a1 * a1) * (a2 * a2) * (a3 * a3) * (a4 * a4)) + 1)
    (hchk : checkNo17Q q hi1 p1s = true) : False := by
  set Nq := N0_C * q ^ 6
  set Sq := S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)
  have hNq_pos : 1 ≤ Nq := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hSq_ge : 2 ≤ Sq := le_trans (by decide : 2 ≤ S0_C) (Nat.le_mul_of_pos_right S0_C (Nat.succ_pos _))
  have hSq_lt : Sq < 2 * Nq :=
    overflow_4_sq hSq_ge (by omega) (by omega) (by omega) (by omega) heq
  unfold checkNo17Q at hchk
  rw [pow6_eq, sigma6_eq] at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnotq : ¬ (2 * (N0_C * q ^ 6) ≤ S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) :=
    hSq_lt.not_ge
  simp only [hnotq, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨⟨hub4, hcov1⟩, hlist1⟩ := hchk
  unfold checkUB4 at hub4
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub4
  have ha1_le : a1 ≤ hi1 := by
    by_contra hgt; push Not at hgt
    exact ub4_mixed (by omega) hub4
      (sigma2_mul_lt_succ_mul_sq (show hi1 + 1 ≤ a1 by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi1 + 1 ≤ a2 by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi1 + 1 ≤ a3 by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi1 + 1 ≤ a4 by omega)) heq
  have hcov_a1 := checkRangeTree_sound _ hi1 (Nat.log2 (hi1 - 41 + 1) + 1) 41 hcov1 a1
    ha1_ge (by have := lt_two_pow_log2_succ (hi1 - 41 + 1); omega) ha1_le
  set N4 := Nq * (a1 * a1)
  set S4 := Sq * (a1 * a1 + a1 + 1)
  have hN4_pos : 1 ≤ N4 := Nat.mul_pos hNq_pos (Nat.mul_pos (by omega) (by omega))
  have hS4_ge : 2 ≤ S4 := le_trans hSq_ge (Nat.le_mul_of_pos_right Sq (Nat.succ_pos _))
  have hS4_lt : S4 < 2 * N4 :=
    overflow_3_mixed hS4_ge
      (show a2 * a2 + 1 ≤ a2 * a2 + a2 + 1 by omega)
      (show a3 * a3 + 1 ≤ a3 * a3 + a3 + 1 by omega)
      (show a4 * a4 + 1 ≤ a4 * a4 + a4 + 1 by omega)
      (Nat.mul_pos (by omega) (by omega)) heq
  have hnot4 : ¬ (2 * N4 ≤ S4) := hS4_lt.not_ge
  have hneq_b : (a1 == q) = false := beq_eq_false_iff_ne.mpr ha1_neq
  simp only [hadm1, nat_beq_eq_beq, hneq_b, Bool.not_false, and_self,
    ↓reduceIte, hnot4, List.any_eq_true, beq_iff_eq] at hcov_a1
  obtain ⟨⟨r1, hi2⟩, hmem1, hr1_eq⟩ := hcov_a1
  subst hr1_eq
  have hchk_one : checkP2One Nq Sq r1 hi2 = true :=
    list_extract (fun e => checkP2One Nq Sq e.1 e.2) (checkP2List Nq Sq)
      (fun ⟨a, b⟩ l h => by
        unfold checkP2List at h
        simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
        split at h
        · rename_i hhd; exact ⟨hhd, h⟩
        · simp at h)
      p1s (r1, hi2) hlist1 hmem1
  unfold checkP2One at hchk_one
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk_one
  have hnot4' : ¬ (2 * (Nq * (r1 * r1)) ≤ Sq * (r1 * r1 + r1 + 1)) := hS4_lt.not_ge
  simp only [hnot4', ↓reduceIte, Bool.and_eq_true] at hchk_one
  obtain ⟨hub3, htree2⟩ := hchk_one
  unfold checkUB3 at hub3
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
  have ha2_le : a2 ≤ hi2 := by
    by_contra hgt; push Not at hgt
    exact ub3_mixed (by omega) (by dsimp only [N4, S4] at *; exact hub3)
      (sigma2_mul_lt_succ_mul_sq (show hi2 + 1 ≤ a2 by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi2 + 1 ≤ a3 by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi2 + 1 ≤ a4 by omega)) heq
  have hchk_a2 := checkRangeTree_sound _ hi2 (Nat.log2 (hi2 - (r1 + 1) + 1) + 1) (r1 + 1) htree2 a2
    (by omega) (by have := lt_two_pow_log2_succ (hi2 - (r1 + 1) + 1); omega) ha2_le
  simp only [hadm2] at hchk_a2
  have hSq_16 : Sq % 16 = 1 ∨ Sq % 16 = 3 ∨ Sq % 16 = 9 ∨ Sq % 16 = 11 :=
    mul_mod16_valid (Or.inr (Or.inl (by decide))) (sigma6_mod16_of_mod8 hq8)
  have hS4_16 : S4 % 16 = 1 ∨ S4 % 16 = 3 ∨ S4 % 16 = 9 ∨ S4 % 16 = 11 := by
    rcases odd_sq_mod16_of_mod24 hm1 with h | h | h | h
    · exact mul_mod16_valid hSq_16 (Or.inr (Or.inl h))
    · exact mul_mod16_valid hSq_16 (Or.inr (Or.inr (Or.inr h)))
    · exact mul_mod16_valid hSq_16 (Or.inl h)
    · exact mul_mod16_valid hSq_16 (Or.inr (Or.inr (Or.inl h)))
  exact checkP3Pair_sound hN4_pos hS4_ge hS4_16 hm2 h23 h34 hm3 ha3_p hcat3 hm4 h16 heq hchk_a2

lemma refute_configC_no17 {q a1 a2 a3 a4 : ℕ}
    (hq8 : q % 8 = 5 ∨ q % 8 = 7) (hq_gt5 : 5 < q) (hadm_q : isAdmissibleV6 q = true)
    (hq_ne1 : q ≠ a1) (ha1_17 : a1 ≠ 17)
    (h12 : a1 < a2) (h23 : a2 < a3) (h34 : a3 < a4)
    (ha1_p : a1.Prime) (hm1 : a1 % 24 = 17 ∨ a1 % 24 = 23) (ht1 : isTableExcluded a1 = false)
    (hadm1 : isAdmissibleV2 a1 = true)
    (ha2_p : a2.Prime) (hm2 : a2 % 24 = 17 ∨ a2 % 24 = 23) (ht2 : isTableExcluded a2 = false)
    (hadm2 : isAdmissibleV2 a2 = true)
    (ha3_p : a3.Prime) (hm3 : a3 % 24 = 17 ∨ a3 % 24 = 23) (ht3 : isTableExcluded a3 = false)
    (hcat3 : isCattaneoBadV2 a3 = false)
    (ha4_p : a4.Prime) (hm4 : a4 % 24 = 17 ∨ a4 % 24 = 23) (ht4 : isTableExcluded a4 = false)
    (h16 : (S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1)) % 16 = 3)
    (heq : S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) =
      2 * (N0_C * q ^ 6 * (a1 * a1) * (a2 * a2) * (a3 * a3) * (a4 * a4)) + 1)
    (hcov : checkNo17Cover no17SpecsC = true) (hlist : checkNo17List no17SpecsC = true) : False := by
  have ha1_ge : 41 ≤ a1 := by
    by_contra h; push Not at h
    have := small_admissible_no17 (by omega) ha1_17 hm1 ht1 ha1_p; omega
  have ha2_ge : 71 ≤ a2 := by
    by_contra h; push Not at h
    have := small_admissible_no17 (by omega) (by omega) hm2 ht2 ha2_p; omega
  have ha3_ge : 89 ≤ a3 := by
    by_contra h; push Not at h
    have := small_admissible_no17 (by omega) (by omega) hm3 ht3 ha3_p; omega
  have ha4_ge : 167 ≤ a4 := by
    by_contra h; push Not at h
    have := small_admissible_no17 (by omega) (by omega) hm4 ht4 ha4_p; omega
  have hq_le80 : q ≤ 80 := by
    clear hcov hlist
    by_contra hgt; push Not at hgt
    have hq' := sigma6_mul_lt_succ_mul_pow6 (show 80 + 1 ≤ q by omega)
    have h1 := sigma2_mul_lt_succ_mul_sq (show 40 + 1 ≤ a1 by omega)
    have h2 := sigma2_mul_lt_succ_mul_sq (show 70 + 1 ≤ a2 by omega)
    have h3' := sigma2_mul_lt_succ_mul_sq (show 88 + 1 ≤ a3 by omega)
    have h4 := sigma2_mul_lt_succ_mul_sq (show 166 + 1 ≤ a4 by omega)
    have hmall := Nat.mul_lt_mul'' hq' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2)
      (Nat.mul_lt_mul'' h3' h4))
    have hnum : S0_C * (81 * 41 * 71 * 89 * 167) ≤ 2 * N0_C * (80 * 40 * 70 * 88 * 166) := by
      decide
    have hlhs : S0_C * (((q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * 80) *
        ((((a1 * a1 + a1 + 1) * 40) * ((a2 * a2 + a2 + 1) * 70)) *
         (((a3 * a3 + a3 + 1) * 88) * ((a4 * a4 + a4 + 1) * 166)))) <
        S0_C * ((81 * q ^ 6) * (((41 * (a1 * a1)) * (71 * (a2 * a2))) *
         ((89 * (a3 * a3)) * (167 * (a4 * a4))))) :=
      Nat.mul_lt_mul_of_pos_left hmall (by decide)
    have hrhs : S0_C * ((81 * q ^ 6) * (((41 * (a1 * a1)) * (71 * (a2 * a2))) *
        ((89 * (a3 * a3)) * (167 * (a4 * a4))))) ≤
        2 * N0_C * (80 * 40 * 70 * 88 * 166) *
        (q ^ 6 * (a1 * a1) * (a2 * a2) * (a3 * a3) * (a4 * a4)) := by
      have := Nat.mul_le_mul_right
        (q ^ 6 * (a1 * a1) * (a2 * a2) * (a3 * a3) * (a4 * a4)) hnum
      linarith
    have hre : S0_C * (((q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * 80) *
        ((((a1 * a1 + a1 + 1) * 40) * ((a2 * a2 + a2 + 1) * 70)) *
         (((a3 * a3 + a3 + 1) * 88) * ((a4 * a4 + a4 + 1) * 166)))) =
        2 * N0_C * (80 * 40 * 70 * 88 * 166) *
        (q ^ 6 * (a1 * a1) * (a2 * a2) * (a3 * a3) * (a4 * a4)) +
        80 * 40 * 70 * 88 * 166 := by
      have : S0_C * (((q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * 80) *
          ((((a1 * a1 + a1 + 1) * 40) * ((a2 * a2 + a2 + 1) * 70)) *
           (((a3 * a3 + a3 + 1) * 88) * ((a4 * a4 + a4 + 1) * 166)))) =
          (S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
          (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) *
          (a4 * a4 + a4 + 1)) * (80 * 40 * 70 * 88 * 166) := by ring
      rw [this, heq]; ring
    omega
  have hcov_q := checkRangeTree_sound _ 80 7 7 hcov q (by omega) (by omega) hq_le80
  rw [pow6_eq, sigma6_eq] at hcov_q
  simp only [hadm_q, nat_mul_eq, NumberTheory.ReflectivePrimitives.cond_eq_ite,
    Nat.ble_eq] at hcov_q
  have hSq_lt : S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) < 2 * (N0_C * q ^ 6) :=
    overflow_4_sq (le_trans (by decide : 2 ≤ S0_C)
      (Nat.le_mul_of_pos_right S0_C (Nat.succ_pos _)))
      (by omega) (by omega) (by omega) (by omega) heq
  have hnotq : ¬ (2 * (N0_C * q ^ 6) ≤
      S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) := hSq_lt.not_ge
  simp only [hnotq, ↓reduceIte, List.any_eq_true, nat_beq_eq_beq, beq_iff_eq] at hcov_q
  obtain ⟨⟨q', hi1, p1s⟩, hmem_q, hq'_eq⟩ := hcov_q
  subst hq'_eq
  have hchk_q := list_extract (fun e => checkNo17Q e.1 e.2.1 e.2.2) checkNo17List
    (fun ⟨a, b, c⟩ l h => by
      unfold checkNo17List at h
      simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
      split at h
      · rename_i hhd; exact ⟨hhd, h⟩
      · simp at h)
    no17SpecsC (q', hi1, p1s) hlist hmem_q
  exact checkNo17Q_sound hq8 (by omega) ha1_ge hq_ne1.symm h12 h23 h34
    hadm1 hm1 hadm2 hm2 hm3 ha3_p hcat3 hm4 h16 heq hchk_q

end UALBF.QPN.Div15ConfigC
