import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Quasiperfect.Kernel.Div15ConfigCVerifier.No17
import Quasiperfect.Kernel.Div15ConfigFCore
/-!
# Soundness of Inner Tail Checkers for Config F (`(4, 6, 4, 4, 2^3)`)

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

lemma sigma4_mul_lt_succ_mul_pow4 {hi q : ℕ} (hq : hi + 1 ≤ q) :
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * hi < (hi + 1) * q ^ 4 := by
  have h1 : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) < q * q ^ 4 := by
    have hident : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) + 1 = q ^ 5 := by
      zify [Nat.one_le_of_lt (by omega : 0 < q)]; ring
    have : q * q ^ 4 = q ^ 5 := by ring
    omega
  have h2 : q * hi ≤ (hi + 1) * (q - 1) := by
    have : q - 1 + 1 = q := by omega
    nlinarith
  rcases Nat.eq_zero_or_pos hi with rfl | hhi
  · simp; exact Nat.pow_pos (by omega)
  · have h3 : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * hi * (q - 1) < (hi + 1) * q ^ 4 * (q - 1) := by
      calc (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * hi * (q - 1)
          = ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1)) * hi := by ring
        _ < (q * q ^ 4) * hi := Nat.mul_lt_mul_of_pos_right h1 hhi
        _ = (q * hi) * q ^ 4 := by ring
        _ ≤ ((hi + 1) * (q - 1)) * q ^ 4 := Nat.mul_le_mul_right _ h2
        _ = (hi + 1) * q ^ 4 * (q - 1) := by ring
    exact Nat.lt_of_mul_lt_mul_right h3

lemma sigma4_mod16_of_mod4 {q : ℕ} (hq4 : q % 4 = 3) :
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 16 = 1 ∨
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 16 = 9 := by
  have h16 : q % 16 = 3 ∨ q % 16 = 7 ∨ q % 16 = 11 ∨ q % 16 = 15 := by omega
  have hred : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 16 =
      ((q % 16) ^ 4 + (q % 16) ^ 3 + (q % 16) ^ 2 + (q % 16) + 1) % 16 := by
    simp [Nat.add_mod, Nat.pow_mod]
  rw [hred]
  rcases h16 with h | h | h | h <;> rw [h] <;> decide

lemma checkStepTree_sound (f : ℕ → Bool) (step hi : ℕ) :
    ∀ (depth x0 : ℕ), checkStepTree f step hi depth x0 = true →
      ∀ k, k < 2 ^ depth → x0 + k * step ≤ hi → f (x0 + k * step) = true
  | 0, x0, h, k, hk, hle => by
    have hk0 : k = 0 := by omega
    subst hk0
    unfold checkStepTree at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.blt_eq] at h
    have hnot : ¬ hi < x0 := by omega
    simpa [hnot] using h
  | d + 1, x0, h, k, hk, hle => by
    unfold checkStepTree at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.blt_eq,
      nat_add_eq, nat_mul_eq] at h
    have hnot : ¬ hi < x0 := by
      have : x0 ≤ x0 + k * step := Nat.le_add_right _ _
      omega
    simp only [hnot, ↓reduceIte] at h
    split at h
    · rename_i hleft
      have hshift : Nat.shiftLeft 1 d = 2 ^ d := by
        change 1 <<< d = 2 ^ d; rw [Nat.shiftLeft_eq, one_mul]
      rw [hshift] at h
      by_cases hkl : k < 2 ^ d
      · exact checkStepTree_sound f step hi d x0 hleft k hkl hle
      · have hkr : k - 2 ^ d < 2 ^ d := by
          have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
          omega
        have heq : x0 + step * 2 ^ d + (k - 2 ^ d) * step = x0 + k * step := by
          have hsub : 2 ^ d + (k - 2 ^ d) = k := by omega
          calc x0 + step * 2 ^ d + (k - 2 ^ d) * step
              = x0 + (2 ^ d + (k - 2 ^ d)) * step := by ring
            _ = x0 + k * step := by rw [hsub]
        have hres := checkStepTree_sound f step hi d (x0 + step * 2 ^ d) h (k - 2 ^ d) hkr
          (by rw [heq]; exact hle)
        rwa [heq] at hres
    · simp at h

lemma overflow_2_mixed {N5 S5 a sa b sb : ℕ} (hS5 : 2 ≤ S5)
    (ha : a + 1 ≤ sa) (hb : b + 1 ≤ sb) (ha_pos : 1 ≤ a)
    (heq : S5 * sa * sb = 2 * (N5 * a * b) + 1) : S5 < 2 * N5 := by
  by_contra hge; push Not at hge
  have h1 : (a + 1) * (b + 1) ≤ sa * sb := Nat.mul_le_mul ha hb
  have h2 : (a + 1) * (b + 1) = a * b + a + b + 1 := by ring
  have h3 : a * b + 2 ≤ sa * sb := by omega
  have h4 : 2 * N5 * (a * b) ≤ S5 * (a * b) := Nat.mul_le_mul_right _ hge
  have h5 : S5 * (a * b) + S5 * 2 ≤ S5 * (sa * sb) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S5 h3
  have hre : S5 * (sa * sb) = 2 * N5 * (a * b) + 1 := by
    calc S5 * (sa * sb) = S5 * sa * sb := by ring
      _ = 2 * (N5 * a * b) + 1 := heq
      _ = 2 * N5 * (a * b) + 1 := by ring
  omega

lemma ub2_mixed {N5 S5 a a_pow b_pow sa sb : ℕ}
    (hS5_lt : S5 < 2 * N5)
    (ha : sa * (a - 1) ≤ a * a_pow) (hb : sb * (a - 1) ≤ a * b_pow)
    (ha_pos : 2 ≤ a)
    (heq : S5 * sa * sb = 2 * (N5 * a_pow * b_pow) + 1) :
    a ≤ 2 * S5 / (2 * N5 - S5) + 2 := by
  set A := 2 * N5 - S5
  have hA_eq : A + S5 = 2 * N5 := by omega
  have hA_pos : 1 ≤ A := by omega
  have hprod : (sa * (a - 1)) * (sb * (a - 1)) ≤ (a * a_pow) * (a * b_pow) :=
    Nat.mul_le_mul ha hb
  have hmul : S5 * (sa * sb) * ((a - 1) * (a - 1)) ≤ S5 * (a * a) * (a_pow * b_pow) := by
    calc S5 * (sa * sb) * ((a - 1) * (a - 1))
        = S5 * ((sa * (a - 1)) * (sb * (a - 1))) := by ring
      _ ≤ S5 * ((a * a_pow) * (a * b_pow)) := Nat.mul_le_mul_left S5 hprod
      _ = S5 * (a * a) * (a_pow * b_pow) := by ring
  have hlhs : 2 * N5 * (a_pow * b_pow) * ((a - 1) * (a - 1)) <
      S5 * (sa * sb) * ((a - 1) * (a - 1)) := by
    have h1 : S5 * (sa * sb) = 2 * N5 * (a_pow * b_pow) + 1 := by
      calc S5 * (sa * sb) = S5 * sa * sb := by ring
        _ = 2 * (N5 * a_pow * b_pow) + 1 := heq
        _ = 2 * N5 * (a_pow * b_pow) + 1 := by ring
    rw [h1]
    have hpos : 0 < (a - 1) * (a - 1) := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have hcore : 2 * N5 * ((a - 1) * (a - 1)) < S5 * (a * a) := by
    have hlt' : 2 * N5 * ((a - 1) * (a - 1)) * (a_pow * b_pow) <
        S5 * (a * a) * (a_pow * b_pow) := by
      calc 2 * N5 * ((a - 1) * (a - 1)) * (a_pow * b_pow)
          = 2 * N5 * (a_pow * b_pow) * ((a - 1) * (a - 1)) := by ring
        _ < S5 * (sa * sb) * ((a - 1) * (a - 1)) := hlhs
        _ ≤ S5 * (a * a) * (a_pow * b_pow) := hmul
    exact Nat.lt_of_mul_lt_mul_right hlt'
  have hlin : A * (a - 2) < 2 * S5 := by
    by_contra hge; push Not at hge
    have ha_eq : (a - 1) + 1 = a := by omega
    have ha2_eq : (a - 2) + 1 = a - 1 := by omega
    have hstep : 2 * S5 * (a - 1) ≤ A * (a - 2) * (a - 1) := Nat.mul_le_mul_right (a - 1) hge
    have hA_sq : A * ((a - 1) * (a - 1)) = A * (a - 2) * (a - 1) + A * (a - 1) := by
      have : (a - 1) * (a - 1) = (a - 2) * (a - 1) + (a - 1) := by nlinarith
      rw [this, Nat.mul_add]; ring
    have hS_sq : S5 * (a * a) = S5 * ((a - 1) * (a - 1)) + 2 * S5 * (a - 1) + S5 := by
      have : a * a = (a - 1) * (a - 1) + 2 * (a - 1) + 1 := by nlinarith
      rw [this]; ring
    have h2N : 2 * N5 * ((a - 1) * (a - 1)) =
        A * ((a - 1) * (a - 1)) + S5 * ((a - 1) * (a - 1)) := by
      rw [← hA_eq]; ring
    have hA_ge_S : S5 ≤ A * (a - 1) ∨ a = 2 := by
      by_cases ha2 : a = 2
      · exact Or.inr ha2
      · left
        have h1 : 2 * S5 ≤ A * (a - 2) := hge
        have h2 : A * (a - 2) ≤ A * (a - 1) := Nat.mul_le_mul_left A (by omega)
        omega
    rcases hA_ge_S with hAS | rfl
    · omega
    · simp at hge; omega
  have hdiv : a - 2 ≤ 2 * S5 / A := (Nat.le_div_iff_mul_le hA_pos).mpr (by nlinarith)
  omega

private lemma euler_ratio_pow2 {u p : ℕ} (hu : 2 ≤ u) (hup : u ≤ p) :
    (p * p + p + 1) * (u - 1) ≤ u * (p * p) := by
  have hp : (p * p + p + 1) * (p - 1) ≤ p * (p * p) := by
    have : (p * p + p + 1) * (p - 1) + 1 = p * p * p := by
      zify [Nat.one_le_of_lt (by omega : 0 < p)]; ring
    have : p * (p * p) = p * p * p := by ring
    omega
  have h2 : p * (u - 1) ≤ u * (p - 1) := by
    have : u - 1 + 1 = u := by omega
    have : p - 1 + 1 = p := by omega
    nlinarith
  have h3 : (p * p + p + 1) * (u - 1) * (p - 1) ≤ u * (p * p) * (p - 1) := by
    calc (p * p + p + 1) * (u - 1) * (p - 1)
        = ((p * p + p + 1) * (p - 1)) * (u - 1) := by ring
      _ ≤ (p * (p * p)) * (u - 1) := Nat.mul_le_mul_right _ hp
      _ = (p * (u - 1)) * (p * p) := by ring
      _ ≤ (u * (p - 1)) * (p * p) := Nat.mul_le_mul_right _ h2
      _ = u * (p * p) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

private lemma euler_ratio_pow4 {u q : ℕ} (hu : 2 ≤ u) (huq : u ≤ q) :
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (u - 1) ≤ u * q ^ 4 := by
  have hq : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) ≤ q * q ^ 4 := by
    have : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) + 1 = q ^ 5 := by
      zify [Nat.one_le_of_lt (by omega : 0 < q)]; ring
    have : q * q ^ 4 = q ^ 5 := by ring
    omega
  have h2 : q * (u - 1) ≤ u * (q - 1) := by
    have : u - 1 + 1 = u := by omega
    have : q - 1 + 1 = q := by omega
    nlinarith
  have h3 : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (u - 1) * (q - 1) ≤ u * q ^ 4 * (q - 1) := by
    calc (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (u - 1) * (q - 1)
        = ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1)) * (u - 1) := by ring
      _ ≤ (q * q ^ 4) * (u - 1) := Nat.mul_le_mul_right _ hq
      _ = (q * (u - 1)) * q ^ 4 := by ring
      _ ≤ (u * (q - 1)) * q ^ 4 := Nat.mul_le_mul_right _ h2
      _ = u * q ^ 4 * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

lemma checkTailV2V2_sound {N5 S5 lo pa pb : ℕ}
    (hN5 : 1 ≤ N5) (hS5 : 2 ≤ S5)
    (hS5_16 : S5 % 16 = 1 ∨ S5 % 16 = 3 ∨ S5 % 16 = 9 ∨ S5 % 16 = 11)
    (hlo : lo < pa) (hab : pa < pb)
    (hma : pa % 24 = 17 ∨ pa % 24 = 23) (ha_p : pa.Prime)
    (hcat_a : isCattaneoBadV2 pa = false) (hmb : pb % 24 = 17 ∨ pb % 24 = 23)
    (h16 : (S5 * (pa * pa + pa + 1) * (pb * pb + pb + 1)) % 16 = 3)
    (heq : S5 * (pa * pa + pa + 1) * (pb * pb + pb + 1) =
      2 * (N5 * (pa * pa) * (pb * pb)) + 1)
    (hchk : checkTailV2V2 N5 S5 lo = true) : False := by
  have hS5_lt : S5 < 2 * N5 :=
    overflow_2_mixed hS5 (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq
  unfold checkTailV2V2 at hchk
  simp only [nat_mul_eq, nat_sub_eq, nat_div_eq, nat_add_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot : ¬ (2 * N5 ≤ S5) := hS5_lt.not_ge
  simp only [hnot, ↓reduceIte] at hchk
  set A5 := 2 * N5 - S5
  set hi := 2 * S5 / A5 + 2
  have hpa_ge2 : 2 ≤ pa := ha_p.two_le
  have hpa_le : pa ≤ hi :=
    ub2_mixed hS5_lt (euler_ratio_pow2 hpa_ge2 le_rfl)
      (euler_ratio_pow2 hpa_ge2 (le_of_lt hab)) hpa_ge2 heq
  have hm0_le : (lo + 1) / 1680 ≤ pa / 1680 := Nat.div_le_div_right (by omega)
  have hpa_div_le : pa / 1680 ≤ hi / 1680 := Nat.div_le_div_right hpa_le
  have hm_lt : pa / 1680 < (lo + 1) / 1680 + 2 ^ (Nat.log2 (hi / 1680 - (lo + 1) / 1680 + 1) + 1) := by
    have := lt_two_pow_log2_succ (hi / 1680 - (lo + 1) / 1680 + 1); omega
  have hbound : 1680 * (pa / 1680) + 17 ≤ hi := by
    have : pa % 1680 ≥ 17 := by
      have : (pa % 1680) % 24 = pa % 24 := Nat.mod_mod_of_dvd pa (by decide)
      omega
    omega
  have hw := checkTree1680_sound (Nat.log2 (hi / 1680 - (lo + 1) / 1680 + 1) + 1)
    ((lo + 1) / 1680) hchk (pa / 1680) hm0_le hm_lt hbound
  have hpa_5 : pa % 5 ≠ 0 := by
    intro h0; have : 5 ∣ pa := Nat.dvd_of_mod_eq_zero h0
    rcases ha_p.eq_one_or_self_of_dvd 5 this with h | h <;> omega
  have hpa_7 : pa % 7 ≠ 0 ∧ pa % 7 ≠ 2 ∧ pa % 7 ≠ 4 := by
    have h0 : pa % 7 ≠ 0 := by
      intro h0'; have : 7 ∣ pa := Nat.dvd_of_mod_eq_zero h0'
      rcases ha_p.eq_one_or_self_of_dvd 7 this with h | h <;> omega
    unfold isCattaneoBadV2 at hcat_a
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mod_eq,
      Bool.or_eq_true, Nat.beq_eq] at hcat_a
    split at hcat_a
    · exact absurd hcat_a (by decide)
    · rename_i hne; omega
  exact checkWheel1680_refutes hN5 hS5 (by omega) hS5_16 hpa_ge2 hma hpa_5 hpa_7 hmb h16 heq hw

lemma checkTailV4V2_sound {N5 S5 lo r12 q2 pb : ℕ}
    (hN5 : 1 ≤ N5) (hS5 : 2 ≤ S5)
    (hlo : lo < q2) (hqb : q2 < pb) (hq2_ge2 : 2 ≤ q2)
    (hm12 : q2 % 12 = r12) (hq5 : q2 % 5 ≠ 1)
    (heq : S5 * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (pb * pb + pb + 1) =
      2 * (N5 * q2 ^ 4 * (pb * pb)) + 1)
    (hchk : checkTailV4V2 N5 S5 lo r12 = true) : False := by
  have hS5_lt : S5 < 2 * N5 :=
    overflow_2_mixed hS5 (by omega) (by omega) (Nat.pow_pos (by omega)) heq
  unfold checkTailV4V2 at hchk
  simp only [nat_mul_eq, nat_sub_eq, nat_div_eq, nat_add_eq, nat_mod_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot : ¬ (2 * N5 ≤ S5) := hS5_lt.not_ge
  simp only [hnot, ↓reduceIte] at hchk
  set A5 := 2 * N5 - S5
  set hi := 2 * S5 / A5 + 2
  set start := lo + 1
  set x0 := start + (12 + r12 - start % 12) % 12
  have hq2_le : q2 ≤ hi :=
    ub2_mixed hS5_lt (euler_ratio_pow4 hq2_ge2 le_rfl)
      (euler_ratio_pow2 hq2_ge2 (le_of_lt hqb)) hq2_ge2 heq
  have hx0_mod : x0 % 12 = r12 := by omega
  have hx0_le : x0 ≤ q2 := by omega
  set k := (q2 - x0) / 12
  have hq2_eq : x0 + k * 12 = q2 := by omega
  have hk_lt : k < 2 ^ (Nat.log2 ((hi - x0) / 12 + 1) + 1) := by
    have hk_le : k ≤ (hi - x0) / 12 := Nat.div_le_div_right (by omega)
    have := lt_two_pow_log2_succ ((hi - x0) / 12 + 1); omega
  have hq2_ok := checkStepTree_sound _ 12 hi (Nat.log2 ((hi - x0) / 12 + 1) + 1) x0 hchk
    k hk_lt (by rw [hq2_eq]; exact hq2_le)
  rw [hq2_eq] at hq2_ok
  simp only [Nat.beq_eq, hq5, ↓reduceIte, pow4_eq, sigma4_eq] at hq2_ok
  exact checkQuadFast_sound (Nat.mul_pos hN5 (Nat.pow_pos (by omega)))
    (le_trans hS5 (Nat.le_mul_of_pos_right S5 (Nat.succ_pos _))) heq hq2_ok

lemma checkTailV2V4_sound {N5 S5 lo pa qb : ℕ}
    (hN5 : 1 ≤ N5) (hS5 : 2 ≤ S5)
    (hlo : lo < pa) (hab : pa < qb) (hpa_ge2 : 2 ≤ pa)
    (hma : pa % 24 = 17 ∨ pa % 24 = 23)
    (heq : S5 * (pa * pa + pa + 1) * (qb ^ 4 + qb ^ 3 + qb ^ 2 + qb + 1) =
      2 * (N5 * (pa * pa) * qb ^ 4) + 1)
    (hchk : checkTailV2V4 N5 S5 lo = true) : False := by
  have hS5_lt : S5 < 2 * N5 :=
    overflow_2_mixed hS5 (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq
  unfold checkTailV2V4 at hchk
  simp only [nat_mul_eq, nat_sub_eq, nat_div_eq, nat_add_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot : ¬ (2 * N5 ≤ S5) := hS5_lt.not_ge
  simp only [hnot, ↓reduceIte] at hchk
  set A5 := 2 * N5 - S5
  set hi := 2 * S5 / A5 + 2
  set b0 := 24 * ((lo + 1) / 24)
  have hpa_le : pa ≤ hi :=
    ub2_mixed hS5_lt (euler_ratio_pow2 hpa_ge2 le_rfl)
      (euler_ratio_pow4 hpa_ge2 (le_of_lt hab)) hpa_ge2 heq
  set b := 24 * (pa / 24)
  set k := pa / 24 - (lo + 1) / 24
  have hb_eq : b0 + k * 24 = b := by
    have : (lo + 1) / 24 ≤ pa / 24 := Nat.div_le_div_right (by omega)
    dsimp only [b0, b, k]; omega
  have hb_le : b ≤ hi := by omega
  have hk_lt : k < 2 ^ (Nat.log2 ((hi - b0) / 24 + 1) + 1) := by
    have hk_le : k ≤ (hi - b0) / 24 := by omega
    have := lt_two_pow_log2_succ ((hi - b0) / 24 + 1); omega
  have hb_ok := checkStepTree_sound _ 24 hi (Nat.log2 ((hi - b0) / 24 + 1) + 1) b0 hchk
    k hk_lt (by rw [hb_eq]; exact hb_le)
  rw [hb_eq] at hb_ok
  simp only [Nat.blt_eq] at hb_ok
  have hN6 : 1 ≤ N5 * (pa * pa) := Nat.mul_pos hN5 (Nat.mul_pos (by omega) (by omega))
  have hS6 : 2 ≤ S5 * (pa * pa + pa + 1) := le_trans hS5 (Nat.le_mul_of_pos_right S5 (Nat.succ_pos _))
  rcases hma with h17 | h23
  · have hpa_eq : b + 17 = pa := by omega
    rw [hpa_eq] at hb_ok
    have hnot_hi : ¬ hi < pa := by omega
    simp only [hnot_hi, ↓reduceIte] at hb_ok
    split at hb_ok
    · rename_i hq; exact checkQuarticNoRoot_sound hN6 hS6 (by omega) heq hq
    · simp at hb_ok
  · have hpa_eq : b + 23 = pa := by omega
    rw [hpa_eq] at hb_ok
    have hnot_hi : ¬ hi < pa := by omega
    simp only [hnot_hi, ↓reduceIte] at hb_ok
    split at hb_ok
    · exact checkQuarticNoRoot_sound hN6 hS6 (by omega) heq hb_ok
    · split at hb_ok
      · exact checkQuarticNoRoot_sound hN6 hS6 (by omega) heq hb_ok
      · simp at hb_ok

lemma checkTailV4V4_sound {N5 S5 lo q1 q2 : ℕ}
    (hN5 : 1 ≤ N5) (hS5 : 2 ≤ S5)
    (hlo : lo < q1) (h12 : q1 < q2) (hq1_ge2 : 2 ≤ q1)
    (hq4 : q1 % 4 = 3) (hq3 : q1 % 3 ≠ 0) (hq5 : q1 % 5 ≠ 1)
    (heq : S5 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) =
      2 * (N5 * q1 ^ 4 * q2 ^ 4) + 1)
    (hchk : checkTailV4V4 N5 S5 lo = true) : False := by
  have hS5_lt : S5 < 2 * N5 :=
    overflow_2_mixed hS5 (by omega) (by omega) (Nat.pow_pos (by omega)) heq
  unfold checkTailV4V4 at hchk
  simp only [nat_mul_eq, nat_sub_eq, nat_div_eq, nat_add_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot : ¬ (2 * N5 ≤ S5) := hS5_lt.not_ge
  simp only [hnot, ↓reduceIte] at hchk
  set A5 := 2 * N5 - S5
  set hi := 2 * S5 / A5 + 2
  set b0 := 12 * ((lo + 1) / 12)
  have hq1_le : q1 ≤ hi :=
    ub2_mixed hS5_lt (euler_ratio_pow4 hq1_ge2 le_rfl)
      (euler_ratio_pow4 hq1_ge2 (le_of_lt h12)) hq1_ge2 heq
  set b := 12 * (q1 / 12)
  set k := q1 / 12 - (lo + 1) / 12
  have hb_eq : b0 + k * 12 = b := by
    have : (lo + 1) / 12 ≤ q1 / 12 := Nat.div_le_div_right (by omega)
    dsimp only [b0, b, k]; omega
  have hb_le : b ≤ hi := by omega
  have hk_lt : k < 2 ^ (Nat.log2 ((hi - b0) / 12 + 1) + 1) := by
    have hk_le : k ≤ (hi - b0) / 12 := by omega
    have := lt_two_pow_log2_succ ((hi - b0) / 12 + 1); omega
  have hb_ok := checkStepTree_sound _ 12 hi (Nat.log2 ((hi - b0) / 12 + 1) + 1) b0 hchk
    k hk_lt (by rw [hb_eq]; exact hb_le)
  rw [hb_eq] at hb_ok
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, nat_mod_eq, pow4_eq, sigma4_eq] at hb_ok
  have hN6 : 1 ≤ N5 * q1 ^ 4 := Nat.mul_pos hN5 (Nat.pow_pos (by omega))
  have hS6 : 2 ≤ S5 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) :=
    le_trans hS5 (Nat.le_mul_of_pos_right S5 (Nat.succ_pos _))
  have hm12 : q1 % 12 = 7 ∨ q1 % 12 = 11 := by omega
  rcases hm12 with h7 | h11
  · have hq1_eq : b + 7 = q1 := by omega
    rw [hq1_eq] at hb_ok
    have hnot_cond : ¬ (hi < q1 ∨ q1 % 5 = 1) := by omega
    simp only [hnot_cond, ↓reduceIte] at hb_ok
    split at hb_ok
    · rename_i hq; exact checkQuarticNoRoot_sound hN6 hS6 (by omega) heq hq
    · simp at hb_ok
  · have hq1_eq : b + 11 = q1 := by omega
    rw [hq1_eq] at hb_ok
    have hnot_cond : ¬ (hi < q1 ∨ q1 % 5 = 1) := by omega
    simp only [hnot_cond, ↓reduceIte] at hb_ok
    split at hb_ok
    · exact checkQuarticNoRoot_sound hN6 hS6 (by omega) heq hb_ok
    · split at hb_ok
      · exact checkQuarticNoRoot_sound hN6 hS6 (by omega) heq hb_ok
      · simp at hb_ok

end UALBF.QPN.Div15ConfigF
