import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Kernel.Div15ConfigBVerifier.Helpers
import Quasiperfect.Kernel.Div15ConfigDECore
import Quasiperfect.Kernel.Div15MixedVerifier.WheelSoundness
/-!
# Shared Range-Tree & Admissibility Helpers for `15 ∣ N` Configs D & E

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigDE

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15Mixed

lemma checkRangeTree_sound (f : ℕ → Bool) (hi : ℕ) :
    ∀ (depth x0 : ℕ), checkRangeTree f hi depth x0 = true →
      ∀ x, x0 ≤ x → x < x0 + 2 ^ depth → x ≤ hi → f x = true
  | 0, x0, h, x, hlo, hhi, hle => by
    unfold checkRangeTree at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.blt_eq] at h
    have hnot : ¬ (hi < x0) := by omega
    simp only [hnot, ↓reduceIte] at h
    have : x = x0 := by omega
    subst this; exact h
  | depth + 1, x0, h, x, hlo, hhi, hle => by
    unfold checkRangeTree at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq, Nat.blt_eq] at h
    have hnot : ¬ (hi < x0) := by omega
    simp only [hnot, ↓reduceIte] at h
    split at h
    · rename_i hleft
      by_cases hside : x < x0 + 2 ^ depth
      · exact checkRangeTree_sound f hi depth x0 hleft x hlo hside hle
      · have hsh : Nat.shiftLeft 1 depth = 2 ^ depth := by
          change 1 <<< depth = 2 ^ depth; rw [Nat.shiftLeft_eq, one_mul]
        rw [hsh] at h
        exact checkRangeTree_sound f hi depth (x0 + 2 ^ depth) h x (by omega)
          (by rw [pow_succ] at hhi; omega) hle
    · simp at h

lemma lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (Nat.log2 n + 1) :=
  Nat.lt_log2_self

lemma sigma2_mul_lt_succ_mul_sq {p hi : ℕ} (hp : hi + 1 ≤ p) :
    (p * p + p + 1) * hi < (hi + 1) * (p * p) := by
  nlinarith

lemma isAdmissibleV2_of_qpn
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N p : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hp_mem : p ∈ N.primeFactors) (hp3 : p ≠ 3) (hvp : N.factorization p = 2) :
    isAdmissibleV2 p = true := by
  obtain ⟨hp_prime, hmod24, htab⟩ := qpn_admissible_of_val_eq_2 h_floor h_qpn h3 hp_mem hp3 hvp
  have hcat : isCattaneoBadV2 p = false :=
    isCattaneoBadV2_false_of_val_eq_2 h_qpn hp_mem hvp
  have hpb : isPrimeBool p = true := isPrimeBool_complete hp_prime
  unfold isAdmissibleV2
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    nat_mod_eq, nat_beq_eq_beq, beq_iff_eq]
  exact ⟨⟨⟨hmod24, htab⟩, hcat⟩, hpb⟩

lemma odd_sq_mod16_of_mod24 {p : ℕ} (hp : p % 24 = 17 ∨ p % 24 = 23) :
    (p * p + p + 1) % 16 = 3 ∨ (p * p + p + 1) % 16 = 11 ∨
    (p * p + p + 1) % 16 = 1 ∨ (p * p + p + 1) % 16 = 9 := by
  have h16 : p % 16 = 1 ∨ p % 16 = 7 ∨ p % 16 = 9 ∨ p % 16 = 15 := by omega
  have hred : (p * p + p + 1) % 16 = ((p % 16) * (p % 16) + (p % 16) + 1) % 16 := by
    simp [Nat.add_mod, Nat.mul_mod]
  rw [hred]
  rcases h16 with h | h | h | h <;> simp [h]

lemma mul_mod16_valid {a b : ℕ}
    (ha : a % 16 = 1 ∨ a % 16 = 3 ∨ a % 16 = 9 ∨ a % 16 = 11)
    (hb : b % 16 = 1 ∨ b % 16 = 3 ∨ b % 16 = 9 ∨ b % 16 = 11) :
    (a * b) % 16 = 1 ∨ (a * b) % 16 = 3 ∨ (a * b) % 16 = 9 ∨ (a * b) % 16 = 11 := by
  have h : (a * b) % 16 = ((a % 16) * (b % 16)) % 16 := Nat.mul_mod a b 16
  rw [h]
  rcases ha with h1 | h1 | h1 | h1 <;> rcases hb with h2 | h2 | h2 | h2 <;>
    simp [h1, h2]

lemma sigma_3_pow_12 : sigma (3 ^ 12) = 797161 := by
  rw [sigma_pp_eq_sum (by norm_num)]; norm_num

lemma sigma_5_pow_16 : sigma (5 ^ 16) = 190734863281 := by
  rw [sigma_pp_eq_sum (by norm_num)]; norm_num

private def smallNo17Pred (p : Nat) : Bool :=
  if p == 17 then true
  else if !(p % 24 == 17 || p % 24 == 23) then true
  else if isTableExcluded p then true
  else if !isPrimeBool p then true
  else (p == 41 || p == 71 || p == 89 || p == 167)

private lemma small_admissible_no17_tree :
    checkRangeTree smallNo17Pred 238 8 0 = true := rfl

lemma small_admissible_no17 {p : ℕ} (hlt : p < 239) (h17 : p ≠ 17)
    (hm : p % 24 = 17 ∨ p % 24 = 23) (ht : isTableExcluded p = false) (hp : p.Prime) :
    p = 41 ∨ p = 71 ∨ p = 89 ∨ p = 167 := by
  have h := checkRangeTree_sound smallNo17Pred 238 8 0 small_admissible_no17_tree p
    (Nat.zero_le p) (by omega) (by omega)
  unfold smallNo17Pred at h
  have hpb : isPrimeBool p = true := isPrimeBool_complete hp
  have hm_b : (p % 24 == 17 || p % 24 == 23) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]; exact hm
  simp only [beq_iff_eq, h17, ↓reduceIte, hm_b, Bool.not_true,
    Bool.false_eq_true, ht, hpb, Bool.or_eq_true] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> omega

private lemma dynamic_hi4_ub {N5 S5 A5 p4 p5 : ℕ}
    (hS5 : 2 ≤ S5) (hA5_eq : A5 + S5 = 2 * N5) (hA5_pos : 1 ≤ A5)
    (hp5_gt : p4 < p5)
    (heq : S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
      2 * (N5 * (p4 * p4) * (p5 * p5)) + 1) :
    p4 ≤ 2 * S5 / A5 + 2 := by
  set hi4 := 2 * S5 / A5 + 2
  by_contra hgt
  push Not at hgt
  have h4 := sigma2_mul_lt_succ_mul_sq (show hi4 + 1 ≤ p4 by omega)
  have h5 := sigma2_mul_lt_succ_mul_sq (show hi4 + 1 ≤ p5 by omega)
  have hmul := Nat.mul_lt_mul'' h4 h5
  have hhi4_ub : S5 * (hi4 + 1) ^ 2 ≤ 2 * N5 * hi4 ^ 2 := by
    have hdiv : 2 * S5 < A5 * (2 * S5 / A5 + 1) := by
      have := Nat.div_add_mod (2 * S5) A5
      have := Nat.mod_lt (2 * S5) hA5_pos
      nlinarith
    have hAhi : 2 * S5 + A5 < A5 * hi4 := by
      have : A5 * hi4 = A5 * (2 * S5 / A5 + 1) + A5 := by dsimp [hi4]; ring
      omega
    have hhi4_ge : 2 ≤ hi4 := Nat.le_add_left 2 _
    have hsq : S5 * (2 * hi4 + 1) < A5 * (hi4 * hi4) := by nlinarith
    nlinarith
  have h1 : S5 * (((p4 * p4 + p4 + 1) * hi4) * ((p5 * p5 + p5 + 1) * hi4)) <
      S5 * (((hi4 + 1) * (p4 * p4)) * ((hi4 + 1) * (p5 * p5))) :=
    Nat.mul_lt_mul_of_pos_left hmul (by omega)
  have h2 : S5 * (((hi4 + 1) * (p4 * p4)) * ((hi4 + 1) * (p5 * p5))) ≤
      2 * N5 * (hi4 * hi4) * ((p4 * p4) * (p5 * p5)) := by
    have := Nat.mul_le_mul_right ((p4 * p4) * (p5 * p5)) hhi4_ub
    linarith
  have heq_mul : S5 * (((p4 * p4 + p4 + 1) * hi4) * ((p5 * p5 + p5 + 1) * hi4)) =
      (2 * N5 * ((p4 * p4) * (p5 * p5)) + 1) * (hi4 * hi4) := by
    calc S5 * (((p4 * p4 + p4 + 1) * hi4) * ((p5 * p5 + p5 + 1) * hi4))
        = (S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)) * (hi4 * hi4) := by ring
      _ = (2 * (N5 * (p4 * p4) * (p5 * p5)) + 1) * (hi4 * hi4) := by rw [heq]
      _ = (2 * N5 * ((p4 * p4) * (p5 * p5)) + 1) * (hi4 * hi4) := by ring
  nlinarith

lemma checkP3Pair_sound {N4 S4 p3 p4 p5 : ℕ}
    (hN4 : 1 ≤ N4) (hS4 : 2 ≤ S4)
    (hS4_16 : S4 % 16 = 1 ∨ S4 % 16 = 3 ∨ S4 % 16 = 9 ∨ S4 % 16 = 11)
    (hp3_24 : p3 % 24 = 17 ∨ p3 % 24 = 23)
    (hp4_gt : p3 < p4) (hp5_gt : p4 < p5)
    (hp4_24 : p4 % 24 = 17 ∨ p4 % 24 = 23) (hp4_p : p4.Prime)
    (hp4_cat : isCattaneoBadV2 p4 = false)
    (hp5_24 : p5 % 24 = 17 ∨ p5 % 24 = 23)
    (h16 : (S4 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)) % 16 = 3)
    (heq : S4 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
      2 * (N4 * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1)
    (hchk : checkP3Pair N4 S4 p3 = true) : False := by
  set N5 := N4 * (p3 * p3)
  set S5 := S4 * (p3 * p3 + p3 + 1)
  have hp3_ge : 17 ≤ p3 := by omega
  have hN5_ge : 1 ≤ N5 := Nat.mul_pos hN4 (by nlinarith)
  have hS5_ge : 2 ≤ S5 := by
    have : 1 ≤ p3 * p3 + p3 + 1 := by nlinarith
    exact le_trans hS4 (Nat.le_mul_of_pos_right S4 this)
  have hS5_lt : S5 < 2 * N5 := by
    by_contra hge
    push Not at hge
    have hdiff : (p4 * p4) * (p5 * p5) + 2 ≤ (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) := by
      nlinarith
    have h1 : 2 * N5 * ((p4 * p4) * (p5 * p5)) + 2 ≤
        S5 * ((p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)) := by
      have ha : 2 * N5 * ((p4 * p4) * (p5 * p5)) ≤ S5 * ((p4 * p4) * (p5 * p5)) :=
        Nat.mul_le_mul_right _ hge
      have hb : S5 * ((p4 * p4) * (p5 * p5)) + S5 * 2 ≤
          S5 * ((p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S5 hdiff
      omega
    have hre : S5 * ((p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)) =
        2 * N5 * ((p4 * p4) * (p5 * p5)) + 1 := by
      calc S5 * ((p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1))
          = S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) := by ring
        _ = 2 * (N5 * (p4 * p4) * (p5 * p5)) + 1 := heq
        _ = 2 * N5 * ((p4 * p4) * (p5 * p5)) + 1 := by ring
    omega
  unfold checkP3Pair at hchk
  simp only [nat_mul_eq, nat_add_eq, nat_sub_eq, nat_div_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot : ¬ (2 * (N4 * (p3 * p3)) ≤ S4 * (p3 * p3 + p3 + 1)) := by omega
  simp only [hnot, ↓reduceIte] at hchk
  set A5 := 2 * N5 - S5
  have hA5_eq : A5 + S5 = 2 * N5 := by omega
  have hA5_pos : 1 ≤ A5 := by omega
  set hi4 := 2 * S5 / A5 + 2
  have hp4_le : p4 ≤ hi4 := dynamic_hi4_ub hS5_ge hA5_eq hA5_pos hp5_gt heq
  have hp4_5 : p4 % 5 ≠ 0 := by
    intro h5
    have hdvd : 5 ∣ p4 := Nat.dvd_of_mod_eq_zero h5
    rcases (Nat.dvd_prime hp4_p).mp hdvd with h | h <;> omega
  have hp4_7 : p4 % 7 ≠ 0 ∧ p4 % 7 ≠ 2 ∧ p4 % 7 ≠ 4 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h7
      have hdvd : 7 ∣ p4 := Nat.dvd_of_mod_eq_zero h7
      rcases (Nat.dvd_prime hp4_p).mp hdvd with h | h <;> omega
    · intro h2; unfold isCattaneoBadV2 at hp4_cat
      simp [nat_mod_eq, nat_beq_eq_beq, h2] at hp4_cat
    · intro h4; unfold isCattaneoBadV2 at hp4_cat
      simp [nat_mod_eq, nat_beq_eq_beq, h4] at hp4_cat
  have hS5_16 : S5 % 16 = 1 ∨ S5 % 16 = 3 ∨ S5 % 16 = 9 ∨ S5 % 16 = 11 := by
    rcases odd_sq_mod16_of_mod24 hp3_24 with h | h | h | h
    · exact mul_mod16_valid hS4_16 (Or.inr (Or.inl h))
    · exact mul_mod16_valid hS4_16 (Or.inr (Or.inr (Or.inr h)))
    · exact mul_mod16_valid hS4_16 (Or.inl h)
    · exact mul_mod16_valid hS4_16 (Or.inr (Or.inr (Or.inl h)))
  set m0 := (p3 + 1) / 1680
  set mHi := hi4 / 1680
  set depth := Nat.log2 (mHi - m0 + 1) + 1
  set m := p4 / 1680
  have hm_lo : m0 ≤ m := Nat.div_le_div_right (by omega)
  have hm_le_hi : m ≤ mHi := Nat.div_le_div_right hp4_le
  have hm_lt : m < m0 + 2 ^ depth := by
    have hlog : mHi - m0 + 1 < 2 ^ depth := lt_two_pow_log2_succ (mHi - m0 + 1)
    omega
  have hm_bound : 1680 * m + 17 ≤ hi4 := by
    have hr : p4 % 1680 ≥ 17 := by
      have h24 : (p4 % 1680) % 24 = p4 % 24 := Nat.mod_mod_of_dvd p4 (by decide)
      omega
    have hdm := Nat.div_add_mod p4 1680
    omega
  have hw := checkTree1680_sound depth m0 hchk m hm_lo hm_lt hm_bound
  exact checkWheel1680_refutes hN5_ge hS5_ge hA5_eq hS5_16 (by omega) hp4_24 hp4_5 hp4_7
    hp5_24 h16 heq hw

end UALBF.QPN.Div15ConfigDE
