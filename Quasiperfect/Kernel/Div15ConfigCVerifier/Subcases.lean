import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Quasiperfect.Kernel.Div15ConfigCCore
import Quasiperfect.Kernel.Div15ConfigDEVerifier.Helpers
/-!
# Soundness Subcases for `15 ∣ N` Config C (`(4, 6, 6, 2^4)`)

Proves mod-8 forced congruence `q % 8 ∈ {5, 7}` and soundness of the five pure-Init
checkers (`checkNo17Q`, `checkPos0One`, `checkPos1One`, `checkPos2One`, `checkPos3One`).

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

lemma sigma6_mul_lt_succ_mul_pow6 {q hi : ℕ} (hq : hi + 1 ≤ q) :
    (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * hi < (hi + 1) * q ^ 6 := by
  by_cases hhi0 : hi = 0
  · subst hhi0; simp; exact Nat.pow_pos (by omega)
  have hq1 : 1 ≤ q := by omega
  have hq7 : 1 ≤ q ^ 7 := Nat.one_le_pow 7 q (by omega)
  have h1 : (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) = q ^ 7 - 1 := by
    zify [hq1, hq7]; ring
  have h3 : (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) < q * q ^ 6 := by
    rw [h1]; have : q ^ 7 = q * q ^ 6 := by ring
    omega
  have h4 : hi * q ≤ (hi + 1) * (q - 1) := by
    zify [hq1]; nlinarith
  have h5 : (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (hi * (q - 1)) <
      ((hi + 1) * q ^ 6) * (q - 1) := by
    have ha : (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) * hi <
        (q * q ^ 6) * hi := Nat.mul_lt_mul_of_pos_right h3 (by omega)
    have hb : (q * q ^ 6) * hi ≤ (hi + 1) * (q - 1) * q ^ 6 := by
      have := Nat.mul_le_mul_right (q ^ 6) h4; linarith
    linarith
  have hq1_pos : 0 < q - 1 := by omega
  nlinarith

lemma sigma6_mod16_of_mod8 {q : ℕ} (hq : q % 8 = 5 ∨ q % 8 = 7) :
    (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 16 = 1 ∨
    (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 16 = 3 ∨
    (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 16 = 9 ∨
    (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 16 = 11 := by
  have h16 : q % 16 = 5 ∨ q % 16 = 7 ∨ q % 16 = 13 ∨ q % 16 = 15 := by omega
  have hred : (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 16 =
      ((q % 16) ^ 6 + (q % 16) ^ 5 + (q % 16) ^ 4 + (q % 16) ^ 3 +
       (q % 16) ^ 2 + (q % 16) + 1) % 16 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rw [hred]
  rcases h16 with h | h | h | h <;> simp [h]

lemma q_mod8_of_sigma_mod16 {q M : ℕ} (hq_odd : q % 2 = 1)
    (hM : M % 16 = 1 ∨ M % 16 = 3 ∨ M % 16 = 9 ∨ M % 16 = 11)
    (hprod : (M * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) % 16 = 3) :
    q % 8 = 5 ∨ q % 8 = 7 := by
  have h8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  have hM8 : M % 8 = 1 ∨ M % 8 = 3 := by omega
  have hp8 : (M * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) % 8 = 3 := by
    have := Nat.mod_mod_of_dvd (M * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1))
      (by decide : 8 ∣ 16)
    omega
  have hred : (M * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) % 8 =
      ((M % 8) * (((q % 8) ^ 6 + (q % 8) ^ 5 + (q % 8) ^ 4 + (q % 8) ^ 3 +
        (q % 8) ^ 2 + (q % 8) + 1) % 8)) % 8 := by
    rw [Nat.mul_mod]
    simp [Nat.add_mod, Nat.pow_mod]
  rw [hred] at hp8
  rcases h8 with h | h | h | h
  · rcases hM8 with hm | hm <;> simp [h, hm] at hp8
  · rcases hM8 with hm | hm <;> simp [h, hm] at hp8
  · exact Or.inl h
  · exact Or.inr h

lemma isAdmissibleV6_of_qpn
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hq_mem : q ∈ N.primeFactors) (hq_gt5 : 5 < q) (hq8 : q % 8 = 5 ∨ q % 8 = 7)
    (hvq : N.factorization q = 6) :
    isAdmissibleV6 q = true := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have htab : isTableExcludedV6 q = false := isTableExcludedV6_false_of_val_eq_6 h_floor h_qpn hq_mem hvq
  have hcat : isCattaneoBadV6 q = false := isCattaneoBadV6_false_of_val_eq_6 h_qpn hq_mem hvq
  have hpb : isPrimeBool q = true := isPrimeBool_complete hq_p
  unfold isAdmissibleV6
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Nat.blt_eq, nat_mod_eq, nat_beq_eq_beq, beq_iff_eq]
  exact ⟨⟨⟨⟨hq_gt5, hq8⟩, htab⟩, hcat⟩, hpb⟩

private lemma overflow_2_sq {N5 S5 a b : ℕ} (hS5 : 2 ≤ S5) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (heq : S5 * (a * a + a + 1) * (b * b + b + 1) = 2 * (N5 * (a * a) * (b * b)) + 1) :
    S5 < 2 * N5 := by
  by_contra hge; push Not at hge
  have hdiff : (a * a) * (b * b) + 2 ≤ (a * a + a + 1) * (b * b + b + 1) := by nlinarith
  have ha' : 2 * N5 * ((a * a) * (b * b)) ≤ S5 * ((a * a) * (b * b)) :=
    Nat.mul_le_mul_right _ hge
  have hb' : S5 * ((a * a) * (b * b)) + S5 * 2 ≤
      S5 * ((a * a + a + 1) * (b * b + b + 1)) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S5 hdiff
  have hre : S5 * ((a * a + a + 1) * (b * b + b + 1)) =
      2 * N5 * ((a * a) * (b * b)) + 1 := by
    calc S5 * ((a * a + a + 1) * (b * b + b + 1))
        = S5 * (a * a + a + 1) * (b * b + b + 1) := by ring
      _ = 2 * (N5 * (a * a) * (b * b)) + 1 := heq
      _ = 2 * N5 * ((a * a) * (b * b)) + 1 := by ring
  omega

lemma overflow_3_mixed {N4 S4 x sx y sy z sz : ℕ}
    (hS4 : 2 ≤ S4) (hx : x + 1 ≤ sx) (hy : y + 1 ≤ sy) (hz : z + 1 ≤ sz) (hx1 : 1 ≤ x)
    (heq : S4 * sx * sy * sz = 2 * (N4 * x * y * z) + 1) :
    S4 < 2 * N4 := by
  by_contra hge; push Not at hge
  have h1 : (x + 1) * (y + 1) * (z + 1) ≤ sx * sy * sz :=
    Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz
  have h2 : (x + 1) * (y + 1) * (z + 1) =
      x * y * z + x * y + x * z + y * z + x + y + z + 1 := by ring
  have hdiff : x * y * z + 2 ≤ sx * sy * sz := by omega
  have ha : 2 * N4 * (x * y * z) ≤ S4 * (x * y * z) := Nat.mul_le_mul_right _ hge
  have hb : S4 * (x * y * z) + S4 * 2 ≤ S4 * (sx * sy * sz) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S4 hdiff
  have hre : S4 * (sx * sy * sz) = 2 * N4 * (x * y * z) + 1 := by
    calc S4 * (sx * sy * sz) = S4 * sx * sy * sz := by ring
      _ = 2 * (N4 * x * y * z) + 1 := heq
      _ = 2 * N4 * (x * y * z) + 1 := by ring
  omega

lemma ub3_mixed {N4 S4 hi x sx y sy z sz : ℕ}
    (hS4 : 0 < S4) (hub : S4 * ((hi + 1) * (hi + 1) * (hi + 1)) ≤ 2 * N4 * (hi * hi * hi))
    (hx : sx * hi < (hi + 1) * x) (hy : sy * hi < (hi + 1) * y) (hz : sz * hi < (hi + 1) * z)
    (heq : S4 * sx * sy * sz = 2 * (N4 * x * y * z) + 1) : False := by
  have hmall := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hx hy) hz
  have h1 : S4 * ((sx * hi) * (sy * hi) * (sz * hi)) <
      S4 * (((hi + 1) * x) * ((hi + 1) * y) * ((hi + 1) * z)) :=
    Nat.mul_lt_mul_of_pos_left hmall hS4
  have h2 : S4 * (((hi + 1) * x) * ((hi + 1) * y) * ((hi + 1) * z)) ≤
      2 * N4 * (hi * hi * hi) * (x * y * z) := by
    have := Nat.mul_le_mul_right (x * y * z) hub; linarith
  have h3 : S4 * ((sx * hi) * (sy * hi) * (sz * hi)) =
      2 * N4 * (hi * hi * hi) * (x * y * z) + hi * hi * hi := by
    have : S4 * ((sx * hi) * (sy * hi) * (sz * hi)) =
        (S4 * sx * sy * sz) * (hi * hi * hi) := by ring
    rw [this, heq]; ring
  omega

private lemma ub2_dynamic_mixed {N5 S5 A5 x sx y sy : ℕ}
    (hS5 : 2 ≤ S5) (hA5_eq : A5 + S5 = 2 * N5) (hA5_pos : 1 ≤ A5)
    (hx : sx * (2 * S5 / A5 + 2) < (2 * S5 / A5 + 2 + 1) * x)
    (hy : sy * (2 * S5 / A5 + 2) < (2 * S5 / A5 + 2 + 1) * y)
    (heq : S5 * sx * sy = 2 * (N5 * x * y) + 1) : False := by
  set hi := 2 * S5 / A5 + 2
  have hmall := Nat.mul_lt_mul'' hx hy
  have hhi_ub : S5 * (hi + 1) ^ 2 ≤ 2 * N5 * hi ^ 2 := by
    have hdiv : 2 * S5 < A5 * (2 * S5 / A5 + 1) := by
      have := Nat.div_add_mod (2 * S5) A5
      have := Nat.mod_lt (2 * S5) hA5_pos
      nlinarith
    have hAhi : 2 * S5 + A5 < A5 * hi := by
      have : A5 * hi = A5 * (2 * S5 / A5 + 1) + A5 := by dsimp [hi]; ring
      omega
    have hhi_ge : 2 ≤ hi := Nat.le_add_left 2 _
    have hsq : S5 * (2 * hi + 1) < A5 * (hi * hi) := by nlinarith
    nlinarith
  have h1 : S5 * ((sx * hi) * (sy * hi)) < S5 * (((hi + 1) * x) * ((hi + 1) * y)) :=
    Nat.mul_lt_mul_of_pos_left hmall (by omega)
  have h2 : S5 * (((hi + 1) * x) * ((hi + 1) * y)) ≤ 2 * N5 * (hi * hi) * (x * y) := by
    have := Nat.mul_le_mul_right (x * y) hhi_ub; linarith
  have h3 : S5 * ((sx * hi) * (sy * hi)) = 2 * N5 * (hi * hi) * (x * y) + hi * hi := by
    have : S5 * ((sx * hi) * (sy * hi)) = (S5 * sx * sy) * (hi * hi) := by ring
    rw [this, heq]; ring
  omega

/-! ### Pos 0, 1, 2, 3 Soundness Lemmas -/

lemma checkPos0One_sound {q hi2 p2 p3 p4 : ℕ}
    (hq8 : q % 8 = 5 ∨ q % 8 = 7) (hq_ge : 18 ≤ q)
    (h12 : q < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hadm2 : isAdmissibleV2 p2 = true) (hm2 : p2 % 24 = 17 ∨ p2 % 24 = 23)
    (hm3 : p3 % 24 = 17 ∨ p3 % 24 = 23) (hp3_p : p3.Prime) (hcat3 : isCattaneoBadV2 p3 = false)
    (hm4 : p4 % 24 = 17 ∨ p4 % 24 = 23)
    (h16 : (S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1)) % 16 = 3)
    (heq : S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) =
      2 * (N3 * q ^ 6 * (p2 * p2) * (p3 * p3) * (p4 * p4)) + 1)
    (hchk : checkPos0One q hi2 = true) : False := by
  set N4 := N3 * q ^ 6
  set S4 := S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)
  have hN4_pos : 1 ≤ N4 := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  have hS4_ge : 2 ≤ S4 := le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
  have hS4_lt : S4 < 2 * N4 :=
    overflow_3_mixed hS4_ge (by omega) (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq
  unfold checkPos0One at hchk
  rw [pow6_eq, sigma6_eq] at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot : ¬ (2 * N4 ≤ S4) := by omega
  simp only [show ¬ (2 * (N3 * q ^ 6) ≤ S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1))
    from hnot, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hub3, htree⟩ := hchk
  unfold checkUB3 at hub3
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
  have hp2_le : p2 ≤ hi2 := by
    by_contra hgt; push Not at hgt
    exact ub3_mixed (by omega) hub3
      (sigma2_mul_lt_succ_mul_sq (show hi2 + 1 ≤ p2 by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi2 + 1 ≤ p3 by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi2 + 1 ≤ p4 by omega)) heq
  have hchk2 := checkRangeTree_sound _ hi2 (Nat.log2 (hi2 - (q + 1) + 1) + 1) (q + 1) htree p2
    (by omega) (by have := lt_two_pow_log2_succ (hi2 - (q + 1) + 1); omega) hp2_le
  simp only [hadm2] at hchk2
  have hS4_16 : S4 % 16 = 1 ∨ S4 % 16 = 3 ∨ S4 % 16 = 9 ∨ S4 % 16 = 11 :=
    mul_mod16_valid (Or.inr (Or.inr (Or.inl (by decide)))) (sigma6_mod16_of_mod8 hq8)
  exact checkP3Pair_sound hN4_pos hS4_ge hS4_16 hm2 h23 h34 hm3 hp3_p hcat3 hm4 h16 heq hchk2

lemma checkPos1One_sound {p2 hi_b q p3 p4 : ℕ}
    (hp2_ge : 18 ≤ p2) (hm2 : p2 % 24 = 17 ∨ p2 % 24 = 23)
    (h12 : p2 < q) (h23 : q < p3) (h34 : p3 < p4)
    (hq8 : q % 8 = 5 ∨ q % 8 = 7) (hadm_q : isAdmissibleV6 q = true)
    (hm3 : p3 % 24 = 17 ∨ p3 % 24 = 23) (hp3_p : p3.Prime) (hcat3 : isCattaneoBadV2 p3 = false)
    (hm4 : p4 % 24 = 17 ∨ p4 % 24 = 23)
    (h16 : (S3 * (p2 * p2 + p2 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1)) % 16 = 3)
    (heq : S3 * (p2 * p2 + p2 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) =
      2 * (N3 * (p2 * p2) * q ^ 6 * (p3 * p3) * (p4 * p4)) + 1)
    (hchk : checkPos1One p2 hi_b = true) : False := by
  set N4 := N3 * (p2 * p2)
  set S4 := S3 * (p2 * p2 + p2 + 1)
  have hN4_pos : 1 ≤ N4 := Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))
  have hS4_ge : 2 ≤ S4 := le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
  have hS4_lt : S4 < 2 * N4 :=
    overflow_3_mixed hS4_ge (by omega) (by omega) (by omega) (Nat.pow_pos (by omega)) heq
  unfold checkPos1One at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot4 : ¬ (2 * (N3 * (p2 * p2)) ≤ S3 * (p2 * p2 + p2 + 1)) := by omega
  simp only [hnot4, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hub3, htree⟩ := hchk
  unfold checkUB3 at hub3
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
  have hq_le : q ≤ hi_b := by
    by_contra hgt; push Not at hgt
    exact ub3_mixed (by omega) hub3
      (sigma6_mul_lt_succ_mul_pow6 (show hi_b + 1 ≤ q by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi_b + 1 ≤ p3 by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi_b + 1 ≤ p4 by omega)) heq
  have hpair := checkRangeTree_sound _ hi_b (Nat.log2 (hi_b - (p2 + 1) + 1) + 1) (p2 + 1) htree q
    (by omega) (by have := lt_two_pow_log2_succ (hi_b - (p2 + 1) + 1); omega) hq_le
  simp only [hadm_q] at hpair
  set N5 := N4 * q ^ 6
  set S5 := S4 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)
  have hN5_pos : 1 ≤ N5 := Nat.mul_pos hN4_pos (Nat.pow_pos (by omega))
  have hS5_ge : 2 ≤ S5 := le_trans hS4_ge (Nat.le_mul_of_pos_right S4 (Nat.succ_pos _))
  have hS5_lt : S5 < 2 * N5 := overflow_2_sq hS5_ge (by omega) (by omega) heq
  unfold checkPos1Pair at hpair
  rw [pow6_eq, sigma6_eq] at hpair
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq, nat_div_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hpair
  have hnot5 : ¬ (2 * N5 ≤ S5) := by omega
  simp only [show ¬ (2 * (N3 * (p2 * p2) * q ^ 6) ≤
    S3 * (p2 * p2 + p2 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) from hnot5,
    ↓reduceIte] at hpair
  set A5 := 2 * N5 - S5
  have hA5_eq : A5 + S5 = 2 * N5 := by omega
  have hA5_pos : 1 ≤ A5 := by omega
  set hi3 := 2 * S5 / A5 + 2
  have hp3_le : p3 ≤ hi3 := by
    by_contra hgt; push Not at hgt
    exact ub2_dynamic_mixed hS5_ge hA5_eq hA5_pos
      (sigma2_mul_lt_succ_mul_sq (show hi3 + 1 ≤ p3 by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi3 + 1 ≤ p4 by omega)) heq
  have hp3_5 : p3 % 5 ≠ 0 := by
    intro h5; rcases (Nat.dvd_prime hp3_p).mp (Nat.dvd_of_mod_eq_zero h5) with h | h <;> omega
  have hp3_7 : p3 % 7 ≠ 0 ∧ p3 % 7 ≠ 2 ∧ p3 % 7 ≠ 4 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h7; rcases (Nat.dvd_prime hp3_p).mp (Nat.dvd_of_mod_eq_zero h7) with h | h <;> omega
    · intro h2; unfold isCattaneoBadV2 at hcat3; simp [nat_mod_eq, nat_beq_eq_beq, h2] at hcat3
    · intro h4; unfold isCattaneoBadV2 at hcat3; simp [nat_mod_eq, nat_beq_eq_beq, h4] at hcat3
  have hS4_16 : S4 % 16 = 1 ∨ S4 % 16 = 3 ∨ S4 % 16 = 9 ∨ S4 % 16 = 11 := by
    rcases odd_sq_mod16_of_mod24 hm2 with h | h | h | h
    · exact mul_mod16_valid (Or.inr (Or.inr (Or.inl (by decide)))) (Or.inr (Or.inl h))
    · exact mul_mod16_valid (Or.inr (Or.inr (Or.inl (by decide)))) (Or.inr (Or.inr (Or.inr h)))
    · exact mul_mod16_valid (Or.inr (Or.inr (Or.inl (by decide)))) (Or.inl h)
    · exact mul_mod16_valid (Or.inr (Or.inr (Or.inl (by decide)))) (Or.inr (Or.inr (Or.inl h)))
  have hS5_16 : S5 % 16 = 1 ∨ S5 % 16 = 3 ∨ S5 % 16 = 9 ∨ S5 % 16 = 11 :=
    mul_mod16_valid hS4_16 (sigma6_mod16_of_mod8 hq8)
  set m0 := (q + 1) / 1680
  set mHi := hi3 / 1680
  set depth := Nat.log2 (mHi - m0 + 1) + 1
  set m := p3 / 1680
  have hm_lo : m0 ≤ m := Nat.div_le_div_right (by omega)
  have hm_le_hi : m ≤ mHi := Nat.div_le_div_right hp3_le
  have hm_lt : m < m0 + 2 ^ depth := by
    have : mHi - m0 + 1 < 2 ^ depth := lt_two_pow_log2_succ (mHi - m0 + 1); omega
  have hm_bound : 1680 * m + 17 ≤ hi3 := by
    have hr : p3 % 1680 ≥ 17 := by
      have h24 : (p3 % 1680) % 24 = p3 % 24 := Nat.mod_mod_of_dvd p3 (by decide); omega
    have hdm := Nat.div_add_mod p3 1680; omega
  have hw := checkTree1680_sound depth m0 hpair m hm_lo hm_lt hm_bound
  exact checkWheel1680_refutes hN5_pos hS5_ge hA5_eq hS5_16 (by omega) hm3 hp3_5 hp3_7 hm4 h16 heq hw

lemma checkPos2One_sound {p2 hi_b p3 q p4 : ℕ}
    (hp2_ge : 18 ≤ p2) (h12 : p2 < p3) (h23 : p3 < q) (h34 : q < p4)
    (hadm3 : isAdmissibleV2 p3 = true)
    (hq_p : q.Prime) (hq8 : q % 8 = 5 ∨ q % 8 = 7) (hq_cat : isCattaneoBadV6 q = false)
    (heq : S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
      (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p4 * p4 + p4 + 1) =
      2 * (N3 * (p2 * p2) * (p3 * p3) * q ^ 6 * (p4 * p4)) + 1)
    (hchk : checkPos2One p2 hi_b = true) : False := by
  set N4 := N3 * (p2 * p2)
  set S4 := S3 * (p2 * p2 + p2 + 1)
  have hS4_ge : 2 ≤ S4 := le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
  have hS4_lt : S4 < 2 * N4 :=
    overflow_3_mixed hS4_ge (by omega) (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq
  unfold checkPos2One at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot4 : ¬ (2 * (N3 * (p2 * p2)) ≤ S3 * (p2 * p2 + p2 + 1)) := by omega
  simp only [hnot4, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hub3, htree⟩ := hchk
  unfold checkUB3 at hub3
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
  have hp3_le : p3 ≤ hi_b := by
    by_contra hgt; push Not at hgt
    exact ub3_mixed (by omega) hub3
      (sigma2_mul_lt_succ_mul_sq (show hi_b + 1 ≤ p3 by omega))
      (sigma6_mul_lt_succ_mul_pow6 (show hi_b + 1 ≤ q by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi_b + 1 ≤ p4 by omega)) heq
  have hpair := checkRangeTree_sound _ hi_b (Nat.log2 (hi_b - (p2 + 1) + 1) + 1) (p2 + 1) htree p3
    (by omega) (by have := lt_two_pow_log2_succ (hi_b - (p2 + 1) + 1); omega) hp3_le
  simp only [hadm3] at hpair
  set N5 := N4 * (p3 * p3)
  set S5 := S4 * (p3 * p3 + p3 + 1)
  have hN5_pos : 1 ≤ N5 := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
    (Nat.mul_pos (by omega) (by omega))
  have hS5_ge : 2 ≤ S5 := le_trans hS4_ge (Nat.le_mul_of_pos_right S4 (Nat.succ_pos _))
  have hS5_lt : S5 < 2 * N5 := by
    by_contra hge; push Not at hge
    have hdiff : q ^ 6 * (p4 * p4) + 2 ≤
        (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p4 * p4 + p4 + 1) := by
      have h1 : (q ^ 6 + 1) * (p4 * p4 + 1) ≤
          (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p4 * p4 + p4 + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (q ^ 6 + 1) * (p4 * p4 + 1) = q ^ 6 * (p4 * p4) + q ^ 6 + p4 * p4 + 1 := by ring
      have h3 : 1 ≤ q ^ 6 := Nat.pow_pos (by omega)
      omega
    have ha : 2 * N5 * (q ^ 6 * (p4 * p4)) ≤ S5 * (q ^ 6 * (p4 * p4)) :=
      Nat.mul_le_mul_right _ hge
    have hb : S5 * (q ^ 6 * (p4 * p4)) + S5 * 2 ≤
        S5 * ((q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p4 * p4 + p4 + 1)) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S5 hdiff
    have hre : S5 * ((q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p4 * p4 + p4 + 1)) =
        2 * N5 * (q ^ 6 * (p4 * p4)) + 1 := by
      calc S5 * ((q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p4 * p4 + p4 + 1))
          = S5 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (p4 * p4 + p4 + 1) := by ring
        _ = 2 * (N5 * q ^ 6 * (p4 * p4)) + 1 := heq
        _ = 2 * N5 * (q ^ 6 * (p4 * p4)) + 1 := by ring
    omega
  unfold checkPos2Pair at hpair
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq, nat_div_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hpair
  have hnot5 : ¬ (2 * (N3 * (p2 * p2) * (p3 * p3)) ≤
      S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1)) := hS5_lt.not_ge
  simp only [hnot5, ↓reduceIte] at hpair
  set A5 := 2 * N5 - S5
  have hA5_eq : A5 + S5 = 2 * N5 := by omega
  have hA5_pos : 1 ≤ A5 := by omega
  set hi_c := 2 * S5 / A5 + 2
  have hq_le : q ≤ hi_c := by
    by_contra hgt; push Not at hgt
    exact ub2_dynamic_mixed hS5_ge hA5_eq hA5_pos
      (sigma6_mul_lt_succ_mul_pow6 (show hi_c + 1 ≤ q by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi_c + 1 ≤ p4 by omega)) heq
  have hq_chk := checkRangeTree_sound _ hi_c (Nat.log2 (hi_c - (p3 + 1) + 1) + 1) (p3 + 1) hpair q
    (by omega) (by have := lt_two_pow_log2_succ (hi_c - (p3 + 1) + 1); omega) hq_le
  have hq3 : q % 3 ≠ 0 := by
    intro h; rcases (Nat.dvd_prime hq_p).mp (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hq5 : q % 5 ≠ 0 := by
    intro h; rcases (Nat.dvd_prime hq_p).mp (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hq7_0 : q % 7 ≠ 0 := by
    intro h; rcases (Nat.dvd_prime hq_p).mp (Nat.dvd_of_mod_eq_zero h) with h' | h' <;> omega
  have hq7_1 : q % 7 ≠ 1 := by
    intro h; unfold isCattaneoBadV6 at hq_cat; simp [nat_mod_eq, nat_beq_eq_beq, h] at hq_cat
  have hcond : ((Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
      !Nat.beq (Nat.mod q 3) 0 && !Nat.beq (Nat.mod q 5) 0 &&
      !Nat.beq (Nat.mod q 7) 0 && !Nat.beq (Nat.mod q 7) 1) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      nat_mod_eq, nat_beq_eq_beq, beq_iff_eq, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨hq8, hq3⟩, hq5⟩, hq7_0⟩, hq7_1⟩
  simp only [hcond, pow6_eq, sigma6_eq] at hq_chk
  exact checkQuadFast_sound (Nat.mul_pos hN5_pos (Nat.pow_pos (by omega)))
    (le_trans hS5_ge (Nat.le_mul_of_pos_right S5 (Nat.succ_pos _))) heq hq_chk

lemma checkPos3One_sound {p2 hi_b p3 p4 q : ℕ}
    (hp2_ge : 18 ≤ p2) (h12 : p2 < p3) (h23 : p3 < p4) (h34 : p4 < q)
    (hadm3 : isAdmissibleV2 p3 = true) (hm4 : p4 % 24 = 17 ∨ p4 % 24 = 23)
    (heq : S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
      (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) =
      2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * q ^ 6) + 1)
    (hchk : checkPos3One p2 hi_b = true) : False := by
  set N4 := N3 * (p2 * p2)
  set S4 := S3 * (p2 * p2 + p2 + 1)
  have hS4_ge : 2 ≤ S4 := le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
  have hS4_lt : S4 < 2 * N4 :=
    overflow_3_mixed hS4_ge (by omega) (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq
  unfold checkPos3One at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot4 : ¬ (2 * (N3 * (p2 * p2)) ≤ S3 * (p2 * p2 + p2 + 1)) := by omega
  simp only [hnot4, ↓reduceIte, Bool.and_eq_true] at hchk
  obtain ⟨hub3, htree⟩ := hchk
  unfold checkUB3 at hub3
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
  have hp3_le : p3 ≤ hi_b := by
    by_contra hgt; push Not at hgt
    exact ub3_mixed (by omega) hub3
      (sigma2_mul_lt_succ_mul_sq (show hi_b + 1 ≤ p3 by omega))
      (sigma2_mul_lt_succ_mul_sq (show hi_b + 1 ≤ p4 by omega))
      (sigma6_mul_lt_succ_mul_pow6 (show hi_b + 1 ≤ q by omega)) heq
  have hpair := checkRangeTree_sound _ hi_b (Nat.log2 (hi_b - (p2 + 1) + 1) + 1) (p2 + 1) htree p3
    (by omega) (by have := lt_two_pow_log2_succ (hi_b - (p2 + 1) + 1); omega) hp3_le
  simp only [hadm3] at hpair
  set N5 := N4 * (p3 * p3)
  set S5 := S4 * (p3 * p3 + p3 + 1)
  have hN5_pos : 1 ≤ N5 := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
    (Nat.mul_pos (by omega) (by omega))
  have hS5_ge : 2 ≤ S5 := le_trans hS4_ge (Nat.le_mul_of_pos_right S4 (Nat.succ_pos _))
  have hS5_lt : S5 < 2 * N5 := by
    by_contra hge; push Not at hge
    have hdiff : (p4 * p4) * q ^ 6 + 2 ≤
        (p4 * p4 + p4 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
      have h1 : (p4 * p4 + 1) * (q ^ 6 + 1) ≤
          (p4 * p4 + p4 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (p4 * p4 + 1) * (q ^ 6 + 1) = (p4 * p4) * q ^ 6 + p4 * p4 + q ^ 6 + 1 := by ring
      have h3 : 1 ≤ q ^ 6 := Nat.pow_pos (by omega)
      omega
    have ha : 2 * N5 * ((p4 * p4) * q ^ 6) ≤ S5 * ((p4 * p4) * q ^ 6) :=
      Nat.mul_le_mul_right _ hge
    have hb : S5 * ((p4 * p4) * q ^ 6) + S5 * 2 ≤
        S5 * ((p4 * p4 + p4 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) := by
      rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S5 hdiff
    have hre : S5 * ((p4 * p4 + p4 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) =
        2 * N5 * ((p4 * p4) * q ^ 6) + 1 := by
      calc S5 * ((p4 * p4 + p4 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1))
          = S5 * (p4 * p4 + p4 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by ring
        _ = 2 * (N5 * (p4 * p4) * q ^ 6) + 1 := heq
        _ = 2 * N5 * ((p4 * p4) * q ^ 6) + 1 := by ring
    omega
  unfold checkPos3Pair at hpair
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq, nat_div_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hpair
  have hnot5 : ¬ (2 * (N3 * (p2 * p2) * (p3 * p3)) ≤
      S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1)) := hS5_lt.not_ge
  simp only [hnot5, ↓reduceIte] at hpair
  set A5 := 2 * N5 - S5
  have hA5_eq : A5 + S5 = 2 * N5 := by omega
  have hA5_pos : 1 ≤ A5 := by omega
  set hi_c := 2 * S5 / A5 + 2
  have hp4_le : p4 ≤ hi_c := by
    by_contra hgt; push Not at hgt
    exact ub2_dynamic_mixed hS5_ge hA5_eq hA5_pos
      (sigma2_mul_lt_succ_mul_sq (show hi_c + 1 ≤ p4 by omega))
      (sigma6_mul_lt_succ_mul_pow6 (show hi_c + 1 ≤ q by omega)) heq
  have hp4_chk := checkRangeTree_sound _ hi_c (Nat.log2 (hi_c - (p3 + 1) + 1) + 1) (p3 + 1) hpair p4
    (by omega) (by have := lt_two_pow_log2_succ (hi_c - (p3 + 1) + 1); omega) hp4_le
  have hcond : (Nat.beq (Nat.mod p4 24) 17 || Nat.beq (Nat.mod p4 24) 23) = true := by
    simp only [Bool.or_eq_true, nat_mod_eq, nat_beq_eq_beq, beq_iff_eq]; exact hm4
  simp only [hcond] at hp4_chk
  exact checkSexticNoRoot_sound (Nat.mul_pos hN5_pos (Nat.mul_pos (by omega) (by omega)))
    (le_trans hS5_ge (Nat.le_mul_of_pos_right S5 (Nat.succ_pos _))) (by omega) heq hp4_chk

end UALBF.QPN.Div15ConfigC
