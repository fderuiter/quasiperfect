import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Quasiperfect.Kernel.Div15ConfigDEVerifier.Helpers
import Quasiperfect.Kernel.Div15ConfigFVerifier.Tails
import Quasiperfect.Kernel.Div15MixedVerifier.Helpers
import Quasiperfect.Kernel.Div15MixedVerifier.WheelSoundness
import Quasiperfect.Kernel.Div15Omega22Core
/-!
# Soundness Helpers for `15 ∣ N` 8-Prime Profile `(4, 6, 2^6)` (`Ω(N) = 22`)

Proves soundness of `checkCattaneoSmallWit`, `hasCattaneoWit`, `ub5_sq`,
`checkTailV2V2_8`, `checkP4Range`, `refute_omega22_no17`, and `dom_small_p4_overflow`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Omega22

open Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15ConfigDE
open UALBF.QPN.Div15ConfigF
open UALBF.QPN.Div15Mixed

lemma euler_ratio_pow2_o22 {u p : ℕ} (hu : 2 ≤ u) (hup : u ≤ p) :
    (p * p + p + 1) * (u - 1) ≤ u * (p * p) := by
  have hp1 : (p * p + p + 1) * (p - 1) ≤ p * (p * p) := by
    have : (p * p + p + 1) * (p - 1) + 1 = p * (p * p) := by
      zify [Nat.one_le_of_lt (by omega : 0 < p)]; ring
    omega
  have h2 : p * (u - 1) ≤ u * (p - 1) := by
    have : u - 1 + 1 = u := by omega
    have : p - 1 + 1 = p := by omega
    nlinarith
  have h3 : (p * p + p + 1) * (u - 1) * (p - 1) ≤ u * (p * p) * (p - 1) := by
    calc (p * p + p + 1) * (u - 1) * (p - 1)
        = ((p * p + p + 1) * (p - 1)) * (u - 1) := by ring
      _ ≤ (p * (p * p)) * (u - 1) := Nat.mul_le_mul_right _ hp1
      _ = (p * (u - 1)) * (p * p) := by ring
      _ ≤ (u * (p - 1)) * (p * p) := Nat.mul_le_mul_right _ h2
      _ = u * (p * p) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

lemma checkCattaneoSmallWit_sound {N p q : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) (hv : N.factorization p = 2)
    (hchk : checkCattaneoSmallWit p q = true) : False := by
  unfold checkCattaneoSmallWit at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, nat_mod_eq, nat_add_eq, nat_mul_eq,
    Nat.beq_eq] at hchk
  obtain ⟨⟨hpr, hmod8⟩, hdvd0⟩ := hchk
  have hqp : q.Prime := prime_of_isPrimeBool hpr
  have hp_p := Nat.prime_of_mem_primeFactors hp
  have hsig : sigma (p ^ (2 * 1)) = p * p + p + 1 := by
    rw [show 2 * 1 = 2 from rfl, sigma_prime_sq hp_p]
  exact qpn_not_cattaneo_dvd_sigma_pp h_qpn hp (by omega) hqp hmod8
    (hsig ▸ Nat.dvd_of_mod_eq_zero hdvd0)

lemma hasCattaneoWit_sound {N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) (hv : N.factorization p = 2) :
    ∀ wits : List (ℕ × ℕ), hasCattaneoWit p wits = true → False
  | [], h => by simp [hasCattaneoWit] at h
  | (p', q) :: rest, h => by
    unfold hasCattaneoWit at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.beq_eq] at h
    split at h
    · exact checkCattaneoSmallWit_sound h_qpn hp hv h
    · exact hasCattaneoWit_sound h_qpn hp hv rest h

lemma ub5_sq {N S hi p2 p3 p4 p5 p6 : ℕ}
    (hS : 0 < S) (hhi : 1 ≤ hi)
    (hub : S * ((hi + 1) * (hi + 1) * ((hi + 1) * (hi + 1)) * (hi + 1)) ≤
      2 * N * (hi * hi * (hi * hi) * hi))
    (h2 : hi < p2) (h3 : hi < p3) (h4 : hi < p4) (h5 : hi < p5) (h6 : hi < p6)
    (heq : S * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
      (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1) =
      2 * (N * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) + 1) : False := by
  have hb2 := sigma2_mul_lt_succ_mul_sq (show hi + 1 ≤ p2 by omega)
  have hb3 := sigma2_mul_lt_succ_mul_sq (show hi + 1 ≤ p3 by omega)
  have hb4 := sigma2_mul_lt_succ_mul_sq (show hi + 1 ≤ p4 by omega)
  have hb5 := sigma2_mul_lt_succ_mul_sq (show hi + 1 ≤ p5 by omega)
  have hb6 := sigma2_mul_lt_succ_mul_sq (show hi + 1 ≤ p6 by omega)
  have hprod := Nat.mul_lt_mul'' hb2
    (Nat.mul_lt_mul'' hb3 (Nat.mul_lt_mul'' hb4 (Nat.mul_lt_mul'' hb5 hb6)))
  have hlhs := Nat.mul_lt_mul_of_pos_left hprod hS
  have hre_l : S * (((p2 * p2 + p2 + 1) * hi) * (((p3 * p3 + p3 + 1) * hi) *
      (((p4 * p4 + p4 + 1) * hi) * (((p5 * p5 + p5 + 1) * hi) * ((p6 * p6 + p6 + 1) * hi))))) =
      (S * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
        (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1)) * (hi * hi * (hi * hi) * hi) := by ring
  have hre_r : S * (((hi + 1) * (p2 * p2)) * (((hi + 1) * (p3 * p3)) *
      (((hi + 1) * (p4 * p4)) * (((hi + 1) * (p5 * p5)) * ((hi + 1) * (p6 * p6)))))) =
      (S * ((hi + 1) * (hi + 1) * ((hi + 1) * (hi + 1)) * (hi + 1))) *
        ((p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) := by ring
  have hmul := Nat.mul_le_mul_right ((p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) hub
  rw [hre_l, hre_r, heq] at hlhs
  have hge : 2 * N * (hi * hi * (hi * hi) * hi) *
      ((p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) <
      (2 * (N * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) + 1) *
        (hi * hi * (hi * hi) * hi) := by
    have hhi5 : 0 < hi * hi * (hi * hi) * hi := by positivity
    have hEq : (2 * (N * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) + 1) *
        (hi * hi * (hi * hi) * hi) =
        2 * N * (hi * hi * (hi * hi) * hi) *
          ((p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) +
          hi * hi * (hi * hi) * hi := by ring
    omega
  omega

lemma checkTailV2V2_8_sound {N6 S6 p4 p5 p6 : ℕ}
    (hN6 : 1 ≤ N6) (hS6 : 2 ≤ S6)
    (hS6_16 : S6 % 16 = 1 ∨ S6 % 16 = 3 ∨ S6 % 16 = 9 ∨ S6 % 16 = 11)
    (h45 : p4 < p5) (h56 : p5 < p6)
    (hm5 : p5 % 24 = 17 ∨ p5 % 24 = 23) (hp5_p : p5.Prime) (hcat5 : isCattaneoBadV2 p5 = false)
    (hm6 : p6 % 24 = 17 ∨ p6 % 24 = 23)
    (h16 : (S6 * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1)) % 16 = 3)
    (heq : S6 * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1) =
      2 * (N6 * (p5 * p5) * (p6 * p6)) + 1)
    (hchk : checkTailV2V2_8 N6 S6 p4 = true) : False := by
  have hS6_lt : S6 < 2 * N6 :=
    overflow_2_mixed hS6 (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq
  unfold checkTailV2V2_8 at hchk
  simp only [nat_mul_eq, nat_sub_eq, nat_div_eq, nat_add_eq,
    NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk
  have hnot : ¬ (2 * N6 ≤ S6) := hS6_lt.not_ge
  simp only [hnot, ↓reduceIte] at hchk
  set A6 := 2 * N6 - S6
  have hA6_pos : 1 ≤ A6 := by omega
  have hA6_eq : A6 + S6 = 2 * N6 := by omega
  have hS7_lt : S6 * (p5 * p5 + p5 + 1) < 2 * (N6 * (p5 * p5)) := by
    by_contra hle; push Not at hle
    have h1 := Nat.mul_le_mul_right (p6 * p6 + p6 + 1) hle
    have h2 : 2 * (N6 * (p5 * p5) * (p6 * p6)) + 2 * (N6 * (p5 * p5)) ≤
        2 * (N6 * (p5 * p5)) * (p6 * p6 + p6 + 1) := by
      have : 2 * (N6 * (p5 * p5) * (p6 * p6)) + 2 * (N6 * (p5 * p5)) =
          2 * (N6 * (p5 * p5)) * (p6 * p6 + 1) := by ring
      rw [this]; apply Nat.mul_le_mul_left; omega
    have hpos : 1 ≤ N6 * (p5 * p5) := Nat.mul_pos hN6 (Nat.mul_pos (by omega) (by omega))
    omega
  have hq0_lt : S6 / A6 < p5 := by
    have h1 : S6 * (p5 + 1) < A6 * (p5 * p5) := by nlinarith
    have h2 : S6 * p5 < (A6 * p5) * p5 := by nlinarith
    have h3 : S6 < A6 * p5 := Nat.lt_of_mul_lt_mul_right h2
    exact Nat.div_lt_of_lt_mul (by linarith)
  set lo := if p4 ≤ S6 / A6 then S6 / A6 else p4
  have hlo_lt : lo < p5 := by dsimp only [lo]; split <;> omega
  set hi := 2 * S6 / A6 + 2
  have hp5_ge2 : 2 ≤ p5 := hp5_p.two_le
  have hp5_le : p5 ≤ hi :=
    ub2_mixed hS6_lt (euler_ratio_pow2_o22 hp5_ge2 le_rfl)
      (euler_ratio_pow2_o22 hp5_ge2 (le_of_lt h56)) hp5_ge2 heq
  have hm0_le : (lo + 1) / 1680 ≤ p5 / 1680 := Nat.div_le_div_right (by omega)
  have hp5_div_le : p5 / 1680 ≤ hi / 1680 := Nat.div_le_div_right hp5_le
  have hm_lt : p5 / 1680 < (lo + 1) / 1680 + 2 ^ (Nat.log2 (hi / 1680 - (lo + 1) / 1680 + 1) + 1) := by
    have := lt_two_pow_log2_succ (hi / 1680 - (lo + 1) / 1680 + 1); omega
  have hbound : 1680 * (p5 / 1680) + 17 ≤ hi := by
    have : p5 % 1680 ≥ 17 := by
      have : (p5 % 1680) % 24 = p5 % 24 := Nat.mod_mod_of_dvd p5 (by decide)
      omega
    omega
  have hw := checkTree1680_sound (Nat.log2 (hi / 1680 - (lo + 1) / 1680 + 1) + 1)
    ((lo + 1) / 1680) hchk (p5 / 1680) hm0_le hm_lt hbound
  have hp5_5 : p5 % 5 ≠ 0 := by
    intro h0; have : 5 ∣ p5 := Nat.dvd_of_mod_eq_zero h0
    rcases hp5_p.eq_one_or_self_of_dvd 5 this with h | h <;> omega
  have hp5_7 : p5 % 7 ≠ 0 ∧ p5 % 7 ≠ 2 ∧ p5 % 7 ≠ 4 := by
    have h0 : p5 % 7 ≠ 0 := by
      intro h0'; have : 7 ∣ p5 := Nat.dvd_of_mod_eq_zero h0'
      rcases hp5_p.eq_one_or_self_of_dvd 7 this with h | h <;> omega
    unfold isCattaneoBadV2 at hcat5
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mod_eq,
      Bool.or_eq_true, Nat.beq_eq] at hcat5
    split at hcat5
    · exact absurd hcat5 (by decide)
    · rename_i hne; omega
  exact checkWheel1680_refutes hN6 hS6 hA6_eq hS6_16 hp5_ge2 hm5 hp5_5 hp5_7 hm6 h16 heq hw

lemma odd_sq_mod16_mul {S p : ℕ}
    (hS : S % 16 = 1 ∨ S % 16 = 3 ∨ S % 16 = 9 ∨ S % 16 = 11)
    (hp : p % 24 = 17 ∨ p % 24 = 23) :
    (S * (p * p + p + 1)) % 16 = 1 ∨ (S * (p * p + p + 1)) % 16 = 3 ∨
    (S * (p * p + p + 1)) % 16 = 9 ∨ (S * (p * p + p + 1)) % 16 = 11 := by
  rcases odd_sq_mod16_of_mod24 hp with h | h | h | h
  · exact mul_mod16_valid hS (Or.inr (Or.inl h))
  · exact mul_mod16_valid hS (Or.inr (Or.inr (Or.inr h)))
  · exact mul_mod16_valid hS (Or.inl h)
  · exact mul_mod16_valid hS (Or.inr (Or.inr (Or.inl h)))

lemma checkP4Range_sound {N N5 S5 lo hi p4 p5 p6 : ℕ} {wits : List (ℕ × ℕ)}
    (h_qpn : IsQuasiperfect N)
    (hN5 : 1 ≤ N5) (hS5 : 2 ≤ S5)
    (hS5_16 : S5 % 16 = 1 ∨ S5 % 16 = 3 ∨ S5 % 16 = 9 ∨ S5 % 16 = 11)
    (hlo : lo ≤ p4) (hhi : p4 ≤ hi) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp4_pf : p4 ∈ N.primeFactors) (hv4 : N.factorization p4 = 2)
    (hadm4 : isAdmissibleV2 p4 = true) (hm4 : p4 % 24 = 17 ∨ p4 % 24 = 23)
    (hm5 : p5 % 24 = 17 ∨ p5 % 24 = 23) (hp5_p : p5.Prime) (hcat5 : isCattaneoBadV2 p5 = false)
    (hm6 : p6 % 24 = 17 ∨ p6 % 24 = 23)
    (h16 : (S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1)) % 16 = 3)
    (heq : S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1) =
      2 * (N5 * (p4 * p4) * (p5 * p5) * (p6 * p6)) + 1)
    (hchk : checkP4Range N5 S5 lo hi wits = true) : False := by
  unfold checkP4Range at hchk
  simp only [nat_add_eq, nat_sub_eq] at hchk
  have hp4_ok := checkRangeTree_sound _ hi (Nat.log2 (hi - lo + 1) + 1) lo hchk p4
    hlo (by have := lt_two_pow_log2_succ (hi - lo + 1); omega) hhi
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, hadm4, ↓reduceIte,
    nat_mul_eq, Nat.ble_eq] at hp4_ok
  have hS6_ge : 2 ≤ S5 * (p4 * p4 + p4 + 1) :=
    le_trans hS5 (Nat.le_mul_of_pos_right S5 (Nat.succ_pos _))
  have hS6_lt : S5 * (p4 * p4 + p4 + 1) < 2 * (N5 * (p4 * p4)) :=
    overflow_2_mixed hS6_ge (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq
  have hnot6 : ¬ (2 * (N5 * (p4 * p4)) ≤ S5 * (p4 * p4 + p4 + 1)) := hS6_lt.not_ge
  simp only [hnot6, ↓reduceIte] at hp4_ok
  split at hp4_ok
  · rename_i hwit; exact hasCattaneoWit_sound h_qpn hp4_pf hv4 wits hwit
  · exact checkTailV2V2_8_sound (Nat.mul_pos hN5 (Nat.mul_pos (by omega) (by omega)))
      hS6_ge (odd_sq_mod16_mul hS5_16 hm4) h45 h56 hm5 hp5_p hcat5 hm6 h16 heq hp4_ok

lemma v2_no17_ge_bounds {p1 p2 p3 p4 p5 p6 : ℕ}
    (hp1_ne17 : p1 ≠ 17)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5) (h56 : p5 < p6)
    (hp1_p : p1.Prime) (hm1 : p1 % 24 = 17 ∨ p1 % 24 = 23) (ht1 : isTableExcluded p1 = false)
    (hp2_p : p2.Prime) (hm2 : p2 % 24 = 17 ∨ p2 % 24 = 23) (ht2 : isTableExcluded p2 = false)
    (hp3_p : p3.Prime) (hm3 : p3 % 24 = 17 ∨ p3 % 24 = 23) (ht3 : isTableExcluded p3 = false)
    (hp4_p : p4.Prime) (hm4 : p4 % 24 = 17 ∨ p4 % 24 = 23) (ht4 : isTableExcluded p4 = false)
    (hp5_p : p5.Prime) (hm5 : p5 % 24 = 17 ∨ p5 % 24 = 23) (ht5 : isTableExcluded p5 = false)
    (hp6_p : p6.Prime) (hm6 : p6 % 24 = 17 ∨ p6 % 24 = 23) (ht6 : isTableExcluded p6 = false) :
    41 ≤ p1 ∧ 71 ≤ p2 ∧ 89 ≤ p3 ∧ 167 ≤ p4 ∧ 239 ≤ p5 ∧ 311 ≤ p6 := by
  have htree : checkRangeTree (fun x =>
      cond (Nat.beq x 17) true
        (cond (isPrimeBool x && (Nat.beq (Nat.mod x 24) 17 || Nat.beq (Nat.mod x 24) 23) &&
               !(isTableExcluded x))
          (Nat.beq x 41 || Nat.beq x 71 || Nat.beq x 89 || Nat.beq x 167 || Nat.beq x 239)
          true)) 310 9 0 = true := by decide
  have hc : ∀ p : ℕ, p < 311 → p ≠ 17 → p.Prime → (p % 24 = 17 ∨ p % 24 = 23) →
      isTableExcluded p = false → p = 41 ∨ p = 71 ∨ p = 89 ∨ p = 167 ∨ p = 239 := by
    intro p hlt hne hp hm ht
    have hok := checkRangeTree_sound _ 310 9 0 htree p (Nat.zero_le _) (by omega) (by omega)
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', nat_mod_eq, Nat.beq_eq, hne, isPrimeBool_complete hp, ht, hm,
      ↓reduceIte, and_self] at hok
    omega
  have h1 : 41 ≤ p1 := by
    by_contra h; rcases hc p1 (by omega) hp1_ne17 hp1_p hm1 ht1 with rfl | rfl | rfl | rfl | rfl <;> omega
  have h2 : 71 ≤ p2 := by
    by_contra h; rcases hc p2 (by omega) (by omega) hp2_p hm2 ht2 with rfl | rfl | rfl | rfl | rfl <;> omega
  have h3 : 89 ≤ p3 := by
    by_contra h; rcases hc p3 (by omega) (by omega) hp3_p hm3 ht3 with rfl | rfl | rfl | rfl | rfl <;> omega
  have h4 : 167 ≤ p4 := by
    by_contra h; rcases hc p4 (by omega) (by omega) hp4_p hm4 ht4 with rfl | rfl | rfl | rfl | rfl <;> omega
  have h5 : 239 ≤ p5 := by
    by_contra h; rcases hc p5 (by omega) (by omega) hp5_p hm5 ht5 with rfl | rfl | rfl | rfl | rfl <;> omega
  have h6 : 311 ≤ p6 := by
    by_contra h; rcases hc p6 (by omega) (by omega) hp6_p hm6 ht6 with rfl | rfl | rfl | rfl | rfl <;> omega
  exact ⟨h1, h2, h3, h4, h5, h6⟩

lemma refute_omega22_no17 {p1 p2 p3 p4 p5 p6 : ℕ}
    (h1 : 41 ≤ p1) (h2 : 71 ≤ p2) (h3 : 89 ≤ p3) (h4 : 167 ≤ p4) (h5 : 239 ≤ p5) (h6 : 311 ≤ p6)
    (heq : 121 * 19531 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
      (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1) =
      2 * (81 * 15625 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) + 1) :
    False := by
  have e1 := euler_ratio_pow2_o22 (by decide : 2 ≤ 41) h1
  have e2 := euler_ratio_pow2_o22 (by decide : 2 ≤ 71) h2
  have e3 := euler_ratio_pow2_o22 (by decide : 2 ≤ 89) h3
  have e4 := euler_ratio_pow2_o22 (by decide : 2 ≤ 167) h4
  have e5 := euler_ratio_pow2_o22 (by decide : 2 ≤ 239) h5
  have e6 := euler_ratio_pow2_o22 (by decide : 2 ≤ 311) h6
  have hprod := Nat.mul_le_mul e1 (Nat.mul_le_mul e2 (Nat.mul_le_mul e3
    (Nat.mul_le_mul e4 (Nat.mul_le_mul e5 e6))))
  have hlhs := Nat.mul_le_mul_left (121 * 19531) hprod
  have hconst : 121 * 19531 * (41 * (71 * (89 * (167 * (239 * 311))))) ≤
      2 * (81 * 15625) * (40 * (70 * (88 * (166 * (238 * 310))))) := by decide
  have hrhs := Nat.mul_le_mul_right ((p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) hconst
  have hre_l : 121 * 19531 * ((p1 * p1 + p1 + 1) * (41 - 1) * ((p2 * p2 + p2 + 1) * (71 - 1) *
      ((p3 * p3 + p3 + 1) * (89 - 1) * ((p4 * p4 + p4 + 1) * (167 - 1) *
      ((p5 * p5 + p5 + 1) * (239 - 1) * ((p6 * p6 + p6 + 1) * (311 - 1))))))) =
      (121 * 19531 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1)) *
        (40 * (70 * (88 * (166 * (238 * 310))))) := by ring
  have hre_r : 121 * 19531 * (41 * (p1 * p1) * (71 * (p2 * p2) * (89 * (p3 * p3) *
      (167 * (p4 * p4) * (239 * (p5 * p5) * (311 * (p6 * p6))))))) =
      121 * 19531 * (41 * (71 * (89 * (167 * (239 * 311))))) *
        ((p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) := by ring
  rw [hre_l, hre_r, heq] at hlhs
  have hcomb := le_trans hlhs hrhs
  have hEq : (2 * (81 * 15625 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) + 1) *
      (40 * (70 * (88 * (166 * (238 * 310))))) =
      2 * (81 * 15625) * (40 * (70 * (88 * (166 * (238 * 310))))) *
        ((p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) +
        40 * (70 * (88 * (166 * (238 * 310)))) := by ring
  omega

lemma dom_small_p4_overflow {p4 : ℕ} (hp4_le : p4 ≤ 53980) :
    2 * (N5_dom * (p4 * p4)) ≤ S5_dom * (p4 * p4 + p4 + 1) := by
  by_cases h53980 : p4 = 53980
  · subst h53980; decide
  · have hp4_le' : p4 ≤ 53979 := by omega
    have hA : (2 * N5_dom - S5_dom) * 53979 ≤ S5_dom := by decide
    have hS : S5_dom ≤ 2 * N5_dom := by decide
    have h1 : (2 * N5_dom - S5_dom) * p4 ≤ S5_dom :=
      le_trans (Nat.mul_le_mul_left _ hp4_le') hA
    have h2 : (2 * N5_dom - S5_dom) * (p4 * p4) ≤ S5_dom * p4 := by
      calc (2 * N5_dom - S5_dom) * (p4 * p4) = ((2 * N5_dom - S5_dom) * p4) * p4 := by ring
        _ ≤ S5_dom * p4 := Nat.mul_le_mul_right p4 h1
    have h3 : 2 * (N5_dom * (p4 * p4)) = (2 * N5_dom - S5_dom) * (p4 * p4) + S5_dom * (p4 * p4) := by
      have : (2 * N5_dom - S5_dom) + S5_dom = 2 * N5_dom := Nat.sub_add_cancel hS
      nlinarith
    have h4 : S5_dom * (p4 * p4 + p4 + 1) = S5_dom * (p4 * p4) + S5_dom * p4 + S5_dom := by ring
    omega

lemma checkOtherList_append :
    ∀ (l1 l2 : List (ℕ × ℕ × ℕ)),
      checkOtherList l1 = true → checkOtherList l2 = true → checkOtherList (l1 ++ l2) = true
  | [], _, _, h2 => h2
  | (_, _, _) :: tl, l2, h1, h2 => by
    unfold checkOtherList at h1 ⊢
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h1 ⊢
    split at h1
    · rename_i hhd; simp [hhd, checkOtherList_append tl l2 h1 h2]
    · simp at h1

lemma checkP3CoverList_mem :
    ∀ (l : List (ℕ × ℕ)) (e : ℕ × ℕ),
      checkP3CoverList l = true → e ∈ l → checkP3CoverOne e.1 e.2 = true
  | [], _, _, hmem => by simp at hmem
  | (a, b) :: tl, e, h, hmem => by
    unfold checkP3CoverList at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hhd
      · exact checkP3CoverList_mem tl e h htl
    · simp at h

lemma checkOtherList_mem :
    ∀ (l : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ × ℕ),
      checkOtherList l = true → e ∈ l → checkOtherTriple e.1 e.2.1 e.2.2 = true
  | [], _, _, hmem => by simp at hmem
  | (a, b, c) :: tl, e, h, hmem => by
    unfold checkOtherList at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hhd
      · exact checkOtherList_mem tl e h htl
    · simp at h

end UALBF.QPN.Div15Omega22
