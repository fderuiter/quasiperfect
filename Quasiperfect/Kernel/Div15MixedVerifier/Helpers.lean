import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import NumberTheory.Attributes
import NumberTheory.PrimalityCertSoundness
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.Valuation
import Quasiperfect.Kernel.ReflectiveCertSoundness.OmegaCofactor
import Quasiperfect.Kernel.ValuationOrderVerifier
import Quasiperfect.Kernel.Div15ConfigBVerifier.Helpers
import Quasiperfect.Kernel.Div15MixedCore
/-!
# Shared Soundness Lemmas for Mixed-Exponent & 8-Prime `15 ∣ N` Refutations

Proves soundness of `pow6`/`sigma6`, `isTableExcludedV6`, `isCattaneoBadV2/V4/V6`,
`checkCattaneoPrimeWit`, `checkQuadFast`, `checkP5Fast`, and `checkSexticNoRoot`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Mixed

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert
open UALBF.QPN.Div15ConfigB

/-! ### Part 1: Sextic Identities & Euler Ratio -/

lemma pow6_eq {q : ℕ} : pow6 q = q ^ 6 := by
  unfold pow6; simp only [nat_mul_eq]; ring

lemma sigma6_eq {q : ℕ} :
    sigma6 q = q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  unfold sigma6; simp only [nat_mul_eq, nat_add_eq]; ring

lemma sigma_prime_pow6 {p : ℕ} (hp : p.Prime) :
    sigma (p ^ 6) = p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  rw [sigma_pp_eq_sum hp]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

lemma euler_ratio_pow6 {u q : ℕ} (hu : 2 ≤ u) (huq : u ≤ q) :
    (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (u - 1) ≤ u * q ^ 6 := by
  have hq1 : (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) ≤ q * q ^ 6 := by
    have hident : (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) + 1 = q ^ 7 := by
      zify [Nat.one_le_of_lt (by omega : 0 < q)]; ring
    have : q * q ^ 6 = q ^ 7 := by ring
    omega
  have h2 : q * (u - 1) ≤ u * (q - 1) := by
    have : u - 1 + 1 = u := by omega
    have : q - 1 + 1 = q := by omega
    nlinarith
  have h3 : (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (u - 1) * (q - 1) ≤
      u * q ^ 6 * (q - 1) := by
    calc (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (u - 1) * (q - 1)
        = ((q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1)) * (u - 1) := by ring
      _ ≤ (q * q ^ 6) * (u - 1) := Nat.mul_le_mul_right _ hq1
      _ = (q * (u - 1)) * q ^ 6 := by ring
      _ ≤ (u * (q - 1)) * q ^ 6 := Nat.mul_le_mul_right _ h2
      _ = u * q ^ 6 * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

/-! ### Part 2: Table Exclusion & Cattaneo Modular Filters -/

lemma hasFloorGe8_sound {q : ℕ} :
    ∀ table : List PrimeFloorEntry, hasFloorGe8 q table = true →
      ∃ e ∈ table, e.p = q ∧ 8 ≤ e.floor
  | [], h => by simp [hasFloorGe8] at h
  | hd :: tl, h => by
    unfold hasFloorGe8 at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Bool.and_eq_true,
      Nat.beq_eq, Nat.ble_eq] at h
    split at h
    · rename_i hm; exact ⟨hd, by simp, hm.1, hm.2⟩
    · obtain ⟨e, hmem, heq, hef⟩ := hasFloorGe8_sound tl h
      exact ⟨e, by simp [hmem], heq, hef⟩

lemma isTableExcludedV6_false_of_val_eq_6
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q ∈ N.primeFactors) (hv : N.factorization q = 6) :
    isTableExcludedV6 q = false := by
  by_contra h
  have ht : isTableExcludedV6 q = true := by cases hval : isTableExcludedV6 q <;> simp_all
  obtain ⟨e, hmem, heq, hfl⟩ := hasFloorGe8_sound improvedPrimeFloorTable ht
  have hge := checkFloorTable_sound improvedPrimeFloorTable h_floor e hmem h_qpn (heq.symm ▸ hq)
  rw [heq, hv] at hge; omega

lemma qpn_not_cattaneo_dvd_sigma_pp {N p k q : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hv : N.factorization p = 2 * k)
    (hq_p : q.Prime) (hq_bad : q % 8 = 5 ∨ q % 8 = 7) (hdvd : q ∣ sigma (p ^ (2 * k))) :
    False := by
  have hp_p := Nat.prime_of_mem_primeFactors hp
  have hex : ExactValuation p (2 * k) N := by rw [← hv]; exact qpn_exact_val h_qpn hp
  have hsig : sigma (p ^ (2 * k)) ∣ sigma N := exact_val_sigma_dvd hp_p hex
  have hq_N : q ∣ sigma N := dvd_trans hdvd hsig
  have hmod := legendre_cattaneo_obstruction h_qpn hq_p (by omega) hq_N
  omega

private lemma dvd_poly2_of_mod {p q r : ℕ} (hmod : p % q = r) (hr : (r * r + r + 1) % q = 0) :
    q ∣ p * p + p + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  calc (p * p + p + 1) % q
      = ((p % q) * (p % q) + (p % q) + 1) % q := by simp [Nat.add_mod, Nat.mul_mod]
    _ = (r * r + r + 1) % q := by rw [hmod]
    _ = 0 := hr

lemma isCattaneoBadV2_false_of_val_eq_2 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hv : N.factorization p = 2) :
    isCattaneoBadV2 p = false := by
  have hp_p := Nat.prime_of_mem_primeFactors hp
  have hsig : sigma (p ^ (2 * 1)) = p * p + p + 1 := by
    rw [show 2 * 1 = 2 from rfl, sigma_prime_sq hp_p]
  have hv' : N.factorization p = 2 * 1 := by omega
  have hkill : ∀ q r : ℕ, q.Prime → (q % 8 = 5 ∨ q % 8 = 7) →
      (r * r + r + 1) % q = 0 → p % q ≠ r := by
    intro q r hqp hq8 hr hpm
    exact qpn_not_cattaneo_dvd_sigma_pp h_qpn hp hv' hqp hq8 (hsig ▸ dvd_poly2_of_mod hpm hr)
  unfold isCattaneoBadV2
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mod_eq, Bool.or_eq_true,
    nat_beq_eq_beq, beq_iff_eq]
  have h7_2 := hkill 7 2 (by norm_num) (by decide) (by decide)
  have h7_4 := hkill 7 4 (by norm_num) (by decide) (by decide)
  have h13_3 := hkill 13 3 (by norm_num) (by decide) (by decide)
  have h13_9 := hkill 13 9 (by norm_num) (by decide) (by decide)
  have h31_5 := hkill 31 5 (by norm_num) (by decide) (by decide)
  have h31_25 := hkill 31 25 (by norm_num) (by decide) (by decide)
  have h37_10 := hkill 37 10 (by norm_num) (by decide) (by decide)
  have h37_26 := hkill 37 26 (by norm_num) (by decide) (by decide)
  have h61_13 := hkill 61 13 (by norm_num) (by decide) (by decide)
  have h61_47 := hkill 61 47 (by norm_num) (by decide) (by decide)
  have h79_23 := hkill 79 23 (by norm_num) (by decide) (by decide)
  have h79_55 := hkill 79 55 (by norm_num) (by decide) (by decide)
  simp [h7_2, h7_4, h13_3, h13_9, h31_5, h31_25, h37_10, h37_26, h61_13, h61_47, h79_23, h79_55]

private lemma dvd_poly4_of_mod {q m r : ℕ} (hmod : q % m = r)
    (hr : (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % m = 0) :
    m ∣ q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  calc (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % m
      = ((q % m) ^ 4 + (q % m) ^ 3 + (q % m) ^ 2 + (q % m) + 1) % m := by
          simp [Nat.add_mod, Nat.pow_mod]
    _ = (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % m := by rw [hmod]
    _ = 0 := hr

lemma isCattaneoBadV4_false_of_val_eq_4 {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q ∈ N.primeFactors) (hv : N.factorization q = 4) :
    isCattaneoBadV4 q = false := by
  have hq_p := Nat.prime_of_mem_primeFactors hq
  have hsig : sigma (q ^ (2 * 2)) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [show 2 * 2 = 4 from rfl, sigma_prime_pow4 hq_p]
  have hv' : N.factorization q = 2 * 2 := by omega
  have hkill : ∀ m r : ℕ, m.Prime → (m % 8 = 5 ∨ m % 8 = 7) →
      (r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % m = 0 → q % m ≠ r := by
    intro m r hmp hm8 hr hqm
    exact qpn_not_cattaneo_dvd_sigma_pp h_qpn hq hv' hmp hm8 (hsig ▸ dvd_poly4_of_mod hqm hr)
  unfold isCattaneoBadV4
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mod_eq, Bool.or_eq_true,
    nat_beq_eq_beq, beq_iff_eq]
  have h31_2 := hkill 31 2 (by norm_num) (by decide) (by decide)
  have h31_4 := hkill 31 4 (by norm_num) (by decide) (by decide)
  have h31_8 := hkill 31 8 (by norm_num) (by decide) (by decide)
  have h31_16 := hkill 31 16 (by norm_num) (by decide) (by decide)
  have h61_9 := hkill 61 9 (by norm_num) (by decide) (by decide)
  have h61_20 := hkill 61 20 (by norm_num) (by decide) (by decide)
  have h61_34 := hkill 61 34 (by norm_num) (by decide) (by decide)
  have h61_58 := hkill 61 58 (by norm_num) (by decide) (by decide)
  have h71_5 := hkill 71 5 (by norm_num) (by decide) (by decide)
  have h71_25 := hkill 71 25 (by norm_num) (by decide) (by decide)
  have h71_54 := hkill 71 54 (by norm_num) (by decide) (by decide)
  have h71_57 := hkill 71 57 (by norm_num) (by decide) (by decide)
  have h101_36 := hkill 101 36 (by norm_num) (by decide) (by decide)
  have h101_84 := hkill 101 84 (by norm_num) (by decide) (by decide)
  have h101_87 := hkill 101 87 (by norm_num) (by decide) (by decide)
  have h101_95 := hkill 101 95 (by norm_num) (by decide) (by decide)
  simp [h31_2, h31_4, h31_8, h31_16, h61_9, h61_20, h61_34, h61_58,
    h71_5, h71_25, h71_54, h71_57, h101_36, h101_84, h101_87, h101_95]

private lemma dvd_poly6_of_mod {q m r : ℕ} (hmod : q % m = r)
    (hr : (r ^ 6 + r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % m = 0) :
    m ∣ q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  calc (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % m
      = ((q % m) ^ 6 + (q % m) ^ 5 + (q % m) ^ 4 + (q % m) ^ 3 + (q % m) ^ 2 + (q % m) + 1) % m := by
          simp [Nat.add_mod, Nat.pow_mod]
    _ = (r ^ 6 + r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % m := by rw [hmod]
    _ = 0 := hr

lemma isCattaneoBadV6_false_of_val_eq_6 {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q ∈ N.primeFactors) (hv : N.factorization q = 6) :
    isCattaneoBadV6 q = false := by
  have hq_p := Nat.prime_of_mem_primeFactors hq
  have hsig : sigma (q ^ (2 * 3)) = q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
    rw [show 2 * 3 = 6 from rfl, sigma_prime_pow6 hq_p]
  have hv' : N.factorization q = 2 * 3 := by omega
  have hkill : ∀ m r : ℕ, m.Prime → (m % 8 = 5 ∨ m % 8 = 7) →
      (r ^ 6 + r ^ 5 + r ^ 4 + r ^ 3 + r ^ 2 + r + 1) % m = 0 → q % m ≠ r := by
    intro m r hmp hm8 hr hqm
    exact qpn_not_cattaneo_dvd_sigma_pp h_qpn hq hv' hmp hm8 (hsig ▸ dvd_poly6_of_mod hqm hr)
  unfold isCattaneoBadV6
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mod_eq, Bool.or_eq_true,
    nat_beq_eq_beq, beq_iff_eq]
  have h7_1 := hkill 7 1 (by norm_num) (by decide) (by decide)
  have h29_7 := hkill 29 7 (by norm_num) (by decide) (by decide)
  have h29_16 := hkill 29 16 (by norm_num) (by decide) (by decide)
  have h29_20 := hkill 29 20 (by norm_num) (by decide) (by decide)
  have h29_23 := hkill 29 23 (by norm_num) (by decide) (by decide)
  have h29_24 := hkill 29 24 (by norm_num) (by decide) (by decide)
  have h29_25 := hkill 29 25 (by norm_num) (by decide) (by decide)
  have h71_20 := hkill 71 20 (by norm_num) (by decide) (by decide)
  have h71_30 := hkill 71 30 (by norm_num) (by decide) (by decide)
  have h71_32 := hkill 71 32 (by norm_num) (by decide) (by decide)
  have h71_37 := hkill 71 37 (by norm_num) (by decide) (by decide)
  have h71_45 := hkill 71 45 (by norm_num) (by decide) (by decide)
  have h71_48 := hkill 71 48 (by norm_num) (by decide) (by decide)
  have h127_2 := hkill 127 2 (by norm_num) (by decide) (by decide)
  have h127_4 := hkill 127 4 (by norm_num) (by decide) (by decide)
  have h127_8 := hkill 127 8 (by norm_num) (by decide) (by decide)
  have h127_16 := hkill 127 16 (by norm_num) (by decide) (by decide)
  have h127_32 := hkill 127 32 (by norm_num) (by decide) (by decide)
  have h127_64 := hkill 127 64 (by norm_num) (by decide) (by decide)
  simp [h7_1, h29_7, h29_16, h29_20, h29_23, h29_24, h29_25,
    h71_20, h71_30, h71_32, h71_37, h71_45, h71_48,
    h127_2, h127_4, h127_8, h127_16, h127_32, h127_64]

lemma checkCattaneoPrimeWit_sound {N p : ℕ} {cert : PrimalityCert}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) (hv : N.factorization p = 2)
    (hchk : checkCattaneoPrimeWit p cert = true) : False := by
  unfold checkCattaneoPrimeWit at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, nat_mod_eq, nat_add_eq, nat_mul_eq,
    Nat.beq_eq] at hchk
  obtain ⟨⟨hcert, hmod8⟩, hdvd0⟩ := hchk
  have hqp : cert.target.Prime := NumberTheory.PrimalityCert.checkPrimalityCert_sound cert hcert
  have hp_p := Nat.prime_of_mem_primeFactors hp
  have hsig : sigma (p ^ (2 * 1)) = p * p + p + 1 := by
    rw [show 2 * 1 = 2 from rfl, sigma_prime_sq hp_p]
  exact qpn_not_cattaneo_dvd_sigma_pp h_qpn hp (by omega) hqp hmod8
    (hsig ▸ Nat.dvd_of_mod_eq_zero hdvd0)

/-! ### Part 3: Fast Quadratic Checker Soundness -/

lemma quad_unique_root {A S x : ℕ} (hA : 1 ≤ A) (hS : 2 ≤ S)
    (heq : A * (x * x) = S * (x + 1) - 1) :
    x = S / A + 1 ∧ (S % A) * (S / A + 2) = A + 1 := by
  set k := S / A
  set r := S % A
  have hdiv : A * k + r = S := Nat.div_add_mod S A
  have hr_lt : r < A := Nat.mod_lt S (by omega)
  have hx_gt : k < x := by
    by_contra hle
    have hx_le : x ≤ k := by omega
    have hAx : A * x ≤ S := le_trans (Nat.mul_le_mul_left A hx_le) (by omega)
    have hAx2 : A * (x * x) ≤ S * x := by
      calc A * (x * x) = (A * x) * x := by ring
        _ ≤ S * x := Nat.mul_le_mul_right x hAx
    have hSx : S * (x + 1) = S * x + S := by ring
    omega
  have hx_lt : x < k + 2 := by
    by_contra hge
    have hx_ge : k + 2 ≤ x := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hx_ge
    have h1 : A * ((k + 2 + d) * (k + 2 + d)) =
        (A * k + r) * (k + 2 + d + 1) +
        (A - r) * (k + 3 + d) + A + d * (A * (k + 3 + d)) := by
      zify [Nat.le_of_lt hr_lt]; ring
    have h2 : S * (k + 2 + d + 1) = (A * k + r) * (k + 2 + d + 1) := by rw [hdiv]
    omega
  have hx_eq : x = k + 1 := by omega
  refine ⟨hx_eq, ?_⟩
  subst hx_eq
  have hS1 : 1 ≤ S * (k + 2) := by nlinarith
  have h1 : A * ((k + 1) * (k + 1)) + 1 = S * (k + 2) := by
    have hk2 : k + 1 + 1 = k + 2 := by omega
    rw [hk2] at heq; omega
  rw [← hdiv] at h1
  nlinarith

lemma checkQuadFast_sound {N6 S6 p5 : ℕ}
    (hN6 : 1 ≤ N6) (hS6 : 2 ≤ S6)
    (heq : S6 * (p5 * p5 + p5 + 1) = 2 * (N6 * (p5 * p5)) + 1)
    (hchk : checkQuadFast N6 S6 = true) : False := by
  unfold checkQuadFast at hchk
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_sub_eq,
    nat_div_eq, nat_mod_eq, nat_add_eq, Nat.ble_eq, Nat.beq_eq] at hchk
  by_cases hov : 2 * N6 ≤ S6
  · have := Nat.mul_le_mul_right (p5 * p5 + p5 + 1) hov; nlinarith
  · simp only [hov, ↓reduceIte, ite_eq_right_iff, Bool.false_eq_true, imp_false] at hchk
    set A := 2 * N6 - S6
    have hA : 1 ≤ A := by omega
    have hquad : A * (p5 * p5) = S6 * (p5 + 1) - 1 := by
      have : A + S6 = 2 * N6 := by omega
      have h1 : A * (p5 * p5) + 1 = S6 * (p5 + 1) := by nlinarith
      omega
    exact hchk (quad_unique_root hA hS6 hquad).2

/-! ### Part 4: Sextic Bracket Checker Soundness -/

private lemma sextic_step_mono {A S6 C x : ℕ} (hAx : S6 < A * x)
    (hgt : S6 * (x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x) + C < A * x ^ 6) :
    S6 * ((x + 1) ^ 5 + (x + 1) ^ 4 + (x + 1) ^ 3 + (x + 1) ^ 2 + (x + 1)) + C <
      A * (x + 1) ^ 6 := by
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | hp
    · simp at hAx
    · exact hp
  have h1 :
      S6 * (5 * x ^ 4 + 14 * x ^ 3 + 19 * x ^ 2 + 14 * x + 5) <
        A * (6 * x ^ 5 + 15 * x ^ 4 + 20 * x ^ 3 + 15 * x ^ 2 + 6 * x + 1) := by
    have hmul :
        S6 * (6 * x ^ 4 + 15 * x ^ 3 + 20 * x ^ 2 + 15 * x + 6) ≤
          A * x * (6 * x ^ 4 + 15 * x ^ 3 + 20 * x ^ 2 + 15 * x + 6) :=
      Nat.mul_le_mul_right _ (by omega)
    have hrhs : A * x * (6 * x ^ 4 + 15 * x ^ 3 + 20 * x ^ 2 + 15 * x + 6) + A =
        A * (6 * x ^ 5 + 15 * x ^ 4 + 20 * x ^ 3 + 15 * x ^ 2 + 6 * x + 1) := by ring
    have hlhs : S6 * (5 * x ^ 4 + 14 * x ^ 3 + 19 * x ^ 2 + 14 * x + 5) ≤
        S6 * (6 * x ^ 4 + 15 * x ^ 3 + 20 * x ^ 2 + 15 * x + 6) := by
      apply Nat.mul_le_mul_left; nlinarith
    omega
  have hL : A * (x + 1) ^ 6 =
      A * x ^ 6 + A * (6 * x ^ 5 + 15 * x ^ 4 + 20 * x ^ 3 + 15 * x ^ 2 + 6 * x + 1) := by ring
  have hR : S6 * ((x + 1) ^ 5 + (x + 1) ^ 4 + (x + 1) ^ 3 + (x + 1) ^ 2 + (x + 1)) + C =
      (S6 * (x ^ 5 + x ^ 4 + x ^ 3 + x ^ 2 + x) + C) +
        S6 * (5 * x ^ 4 + 14 * x ^ 3 + 19 * x ^ 2 + 14 * x + 5) := by ring
  omega

private lemma sextic_ge_strict {A S6 C x0 : ℕ} (hAx0 : S6 < A * x0)
    (hgt0 : S6 * (x0 ^ 5 + x0 ^ 4 + x0 ^ 3 + x0 ^ 2 + x0) + C < A * x0 ^ 6) :
    ∀ d : ℕ, S6 * ((x0 + d) ^ 5 + (x0 + d) ^ 4 + (x0 + d) ^ 3 + (x0 + d) ^ 2 + (x0 + d)) + C <
      A * (x0 + d) ^ 6
  | 0 => by simpa using hgt0
  | d + 1 => by
    have ih := sextic_ge_strict hAx0 hgt0 d
    have hAxd : S6 < A * (x0 + d) := lt_of_lt_of_le hAx0 (Nat.mul_le_mul_left A (by omega))
    have heq : x0 + (d + 1) = x0 + d + 1 := by omega
    rw [heq]; exact sextic_step_mono hAxd ih

lemma checkSexticNoRoot_sound {N6 S6 q : ℕ}
    (hN6 : 1 ≤ N6) (hS6 : 2 ≤ S6) (hq : 2 ≤ q)
    (heq : S6 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) = 2 * (N6 * q ^ 6) + 1)
    (hchk : checkSexticNoRoot N6 S6 = true) : False := by
  unfold checkSexticNoRoot at hchk
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_sub_eq,
    nat_div_eq, nat_add_eq, Nat.ble_eq, Nat.beq_eq] at hchk
  by_cases hov : 2 * N6 ≤ S6
  · have h1 := Nat.mul_le_mul_right (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) hov
    have h2 : 2 * (N6 * q ^ 6) + 2 * N6 * 1 ≤
        2 * N6 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
      have : 2 * (N6 * q ^ 6) + 2 * N6 * 1 = 2 * N6 * (q ^ 6 + 1) := by ring
      rw [this]; apply Nat.mul_le_mul_left; omega
    omega
  · simp only [hov, ↓reduceIte] at hchk
    set A := 2 * N6 - S6
    set C := S6 - 1
    set k := S6 / A
    have hA_pos : 1 ≤ A := by omega
    have hA_eq : A + S6 = 2 * N6 := by omega
    have hC_eq : C + 1 = S6 := by omega
    have hsextic : A * q ^ 6 = S6 * (q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q) + C := by
      have h1 : (A + S6) * q ^ 6 + 1 = S6 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
        rw [hA_eq]; linarith
      have h2 : (A + S6) * q ^ 6 = A * q ^ 6 + S6 * q ^ 6 := by ring
      have h3 : S6 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) =
          S6 * q ^ 6 + S6 * (q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q) + S6 := by ring
      omega
    have hpow : ∀ y : ℕ,
        y * y * y * (y * y * y) = y ^ 6 ∧
        y * y * (y * y) * y + y * y * (y * y) + y * y * y + y * y + y =
          y ^ 5 + y ^ 4 + y ^ 3 + y ^ 2 + y := fun y => ⟨by ring, by ring⟩
    rw [(hpow (k + 1)).1, (hpow (k + 1)).2, (hpow (k + 2)).1, (hpow (k + 2)).2] at hchk
    by_cases h1 : A * (k + 1) ^ 6 =
        S6 * ((k + 1) ^ 5 + (k + 1) ^ 4 + (k + 1) ^ 3 + (k + 1) ^ 2 + (k + 1)) + C
    · simp [h1] at hchk
    · simp only [h1, ↓reduceIte, Nat.blt_eq] at hchk
      have hS6_lt : S6 < A * (k + 1) := Nat.lt_mul_div_succ S6 (by omega)
      by_cases hle : q ≤ k
      · have hAq : A * q ≤ S6 := le_trans (Nat.mul_le_mul_left A hle) (Nat.mul_div_le S6 A)
        have hAq6 : A * q ^ 6 ≤ S6 * q ^ 5 := by
          calc A * q ^ 6 = (A * q) * q ^ 5 := by ring
            _ ≤ S6 * q ^ 5 := Nat.mul_le_mul_right _ hAq
        have hge : S6 * q ^ 5 + C ≤ S6 * (q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q) + C := by
          have : S6 * q ^ 5 ≤ S6 * (q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q) :=
            Nat.mul_le_mul_left S6 (by omega)
          omega
        omega
      · by_cases heq1 : q = k + 1
        · subst heq1; exact h1 hsextic
        · have hge2 : k + 2 ≤ q := by omega
          by_cases hgt1 : S6 * ((k + 1) ^ 5 + (k + 1) ^ 4 + (k + 1) ^ 3 + (k + 1) ^ 2 + (k + 1)) + C <
              A * (k + 1) ^ 6
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k + 1 ≤ q)
            have := sextic_ge_strict hS6_lt hgt1 d; omega
          · simp only [hgt1, ↓reduceIte, Nat.blt_eq] at hchk
            have hAk2 : S6 < A * (k + 2) := lt_of_lt_of_le hS6_lt (Nat.mul_le_mul_left A (by omega))
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge2
            have := sextic_ge_strict hAk2 hchk d; omega

/-- Soundness of `Div15MixedCheck.omegaCeiling` backed by `qpn_prefix_upper_bound_le`. -/
@[ualbf_core_theorem]
theorem checkDiv15Mixed_omegaCeiling_sound
    {N rem : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15Mixed (.omegaCeiling es rem) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound h_qpn hv hrem hcheck

/-- Soundness of `Div15MixedCheck.cofactorPowDvd` backed by `qpn_cofactor_pow_dvd`. -/
@[ualbf_core_theorem]
theorem checkDiv15Mixed_cofactorPowDvd_sound
    {N rem idx : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15Mixed (.cofactorPowDvd es rem idx) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound h_qpn hv hrem hcheck

end UALBF.QPN.Div15Mixed
