import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Zify
import Quasiperfect.Basic
import NumberTheory.Arithmetic
import NumberTheory.EulerProduct
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.Valuation
import Quasiperfect.Kernel.ValuationOrderVerifier
import Quasiperfect.Kernel.Div15Omega20Core
import Quasiperfect.Kernel.Div15ConfigBCore
/-!
# Shared Soundness Lemmas for Config B and `3 ∣ N, 5 ∤ N` Refutations

Proves soundness of `checkQuadNoRoot`, `checkQuarticNoRoot`, Euler and quadratic
upper-bound checkers, mod-24 `{17, 23}` and `{11, 23}` sweeps, and the modular
obstructions (`v_17 ≠ 4`, `v_167 ≠ 4`, `q % 5 ≠ 1`, `q % 8 ∈ {3, 7}`, mod-3 `σ` parity).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.EulerProduct
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert
open UALBF.QPN.Div15Omega20

/-! ### Part 1: Divisor-Sum Identities and Prime-Power Inequalities -/

lemma sigma_pp_eq_sum {p k : ℕ} (hp : p.Prime) :
    sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  unfold sigma; rw [Nat.divisors_prime_pow hp, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk]

lemma sigma_prime_sq {p : ℕ} (hp : p.Prime) : sigma (p ^ 2) = p * p + p + 1 := by
  rw [sigma_pp_eq_sum hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]; ring

lemma sigma_prime_pow4 {p : ℕ} (hp : p.Prime) : sigma (p ^ 4) = p ^ 4 + p ^ 3 + p ^ 2 + p + 1 := by
  rw [sigma_pp_eq_sum hp, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; ring

lemma sigma4_eq {q : ℕ} : sigma4 q = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  unfold sigma4; simp only [nat_mul_eq, nat_add_eq]; ring

lemma pow4_eq {q : ℕ} : pow4 q = q ^ 4 := by unfold pow4; simp only [nat_mul_eq]; ring

lemma sigma_3_pow_4 : sigma (3 ^ 4) = 121 := by rw [sigma_pp_eq_sum (by norm_num)]; norm_num
lemma sigma_5_pow_6 : sigma (5 ^ 6) = 19531 := by rw [sigma_pp_eq_sum (by norm_num)]; norm_num
lemma sigma_7_pow_4 : sigma (7 ^ 4) = 2801 := by rw [sigma_pp_eq_sum (by norm_num)]; norm_num
lemma sigma_17_pow_2 : sigma (17 ^ 2) = 307 := by rw [sigma_pp_eq_sum (by norm_num)]; norm_num
lemma sigma_23_pow_4 : sigma (23 ^ 4) = 292561 := by rw [sigma_pp_eq_sum (by norm_num)]; norm_num
lemma sigma_43_pow_4 : sigma (43 ^ 4) = 3500201 := by rw [sigma_pp_eq_sum (by norm_num)]; norm_num

lemma quad_ratio_decreasing {x y : ℕ} (hxy : x ≤ y) :
    (y * y + y + 1) * (x * x) ≤ (x * x + x + 1) * (y * y) := by
  have h1 : x * x ≤ y * y := Nat.mul_le_mul hxy hxy
  have h2 : y * x * x ≤ x * y * y := by have := Nat.mul_le_mul_left (x * y) hxy; linarith
  nlinarith

lemma euler_ratio_sq {u p : ℕ} (hu : 2 ≤ u) (hup : u ≤ p) :
    (p * p + p + 1) * (u - 1) ≤ u * (p * p) := by
  have h2 : (p * p + p + 1) * (p - 1) ≤ p * (p * p) := by have : p - 1 + 1 = p := (by omega); nlinarith
  have h3 : p * (u - 1) ≤ u * (p - 1) := by
    have : u - 1 + 1 = u := by omega
    have : p - 1 + 1 = p := by omega
    nlinarith
  have h4 : (p * p + p + 1) * (u - 1) * (p - 1) ≤ u * (p * p) * (p - 1) := by
    calc (p * p + p + 1) * (u - 1) * (p - 1) = ((p * p + p + 1) * (p - 1)) * (u - 1) := by ring
      _ ≤ (p * (p * p)) * (u - 1) := Nat.mul_le_mul_right _ h2
      _ = (p * (u - 1)) * (p * p) := by ring
      _ ≤ (u * (p - 1)) * (p * p) := Nat.mul_le_mul_right _ h3
      _ = u * (p * p) * (p - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h4 (by omega)

lemma euler_ratio_pow4 {u q : ℕ} (hu : 2 ≤ u) (huq : u ≤ q) :
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (u - 1) ≤ u * q ^ 4 := by
  have hq1 : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) ≤ q * q ^ 4 := by
    have hident : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (q - 1) + 1 = q ^ 5 := by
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
      _ ≤ (q * q ^ 4) * (u - 1) := Nat.mul_le_mul_right _ hq1
      _ = (q * (u - 1)) * q ^ 4 := by ring
      _ ≤ (u * (q - 1)) * q ^ 4 := Nat.mul_le_mul_right _ h2
      _ = u * q ^ 4 * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right h3 (by omega)

/-! ### Part 2: Table Exclusion and QPN Modular Obstructions -/

lemma hasFloorGe4_sound {p : ℕ} :
    ∀ table : List PrimeFloorEntry, hasFloorGe4 p table = true →
      ∃ e ∈ table, e.p = p ∧ 4 ≤ e.floor
  | [], h => by simp [hasFloorGe4] at h
  | hd :: tl, h => by
    unfold hasFloorGe4 at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Bool.and_eq_true,
      Nat.beq_eq, Nat.ble_eq] at h
    split at h
    · rename_i hm; exact ⟨hd, by simp, hm.1, hm.2⟩
    · obtain ⟨e, hmem, hep, hef⟩ := hasFloorGe4_sound tl h
      exact ⟨e, by simp [hmem], hep, hef⟩

lemma hasFloorGe6_sound {q : ℕ} :
    ∀ table : List PrimeFloorEntry, hasFloorGe6 q table = true →
      ∃ e ∈ table, e.p = q ∧ 6 ≤ e.floor
  | [], h => by simp [hasFloorGe6] at h
  | hd :: tl, h => by
    unfold hasFloorGe6 at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Bool.and_eq_true,
      Nat.beq_eq, Nat.ble_eq] at h
    split at h
    · rename_i hm; exact ⟨hd, by simp, hm.1, hm.2⟩
    · obtain ⟨e, hmem, hep, hef⟩ := hasFloorGe6_sound tl h
      exact ⟨e, by simp [hmem], hep, hef⟩

lemma isTableExcluded_false_of_val_eq_2
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hv : N.factorization p = 2) :
    isTableExcluded p = false := by
  by_contra h
  have ht : isTableExcluded p = true := by cases hval : isTableExcluded p <;> simp_all
  obtain ⟨e, hmem, hep, hfl⟩ := hasFloorGe4_sound improvedPrimeFloorTable ht
  have hge := checkFloorTable_sound improvedPrimeFloorTable h_floor e hmem h_qpn (hep.symm ▸ hp)
  rw [hep, hv] at hge; omega

lemma isTableExcludedV4_false_of_val_eq_4
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q ∈ N.primeFactors) (hv : N.factorization q = 4) :
    isTableExcludedV4 q = false := by
  by_contra h
  have ht : isTableExcludedV4 q = true := by cases hval : isTableExcludedV4 q <;> simp_all
  obtain ⟨e, hmem, heq, hfl⟩ := hasFloorGe6_sound improvedPrimeFloorTable ht
  have hge := checkFloorTable_sound improvedPrimeFloorTable h_floor e hmem h_qpn (heq.symm ▸ hq)
  rw [heq, hv] at hge; omega

lemma qpn_admissible_of_val_eq_2
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hp : p ∈ N.primeFactors) (hp3 : p ≠ 3) (hv : N.factorization p = 2) :
    p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧ isTableExcluded p = false := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : p % 2 = 1 := qpn_prime_odd h_qpn hp
  have h83 : p % 8 ≠ 3 := fun hm => by
    have := qpn_exp_ge_four_of_mod h_qpn h3 hp (Or.inl hm); omega
  have h85 : p % 8 ≠ 5 := fun hm => by
    have := qpn_exp_ge_four_of_mod h_qpn h3 hp (Or.inr (Or.inl hm)); omega
  have h31 : p % 3 ≠ 1 := fun hm => by
    have := qpn_exp_ge_four_of_mod h_qpn h3 hp (Or.inr (Or.inr hm)); omega
  have h30 : p % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp_prime).mp h3dvd
    exact hp3 this.symm
  exact ⟨hp_prime, by omega, isTableExcluded_false_of_val_eq_2 h_floor h_qpn hp hv⟩

lemma qpn_not_val4_17 {N : ℕ} (h_qpn : IsQuasiperfect N) (h17 : 17 ∈ N.primeFactors) :
    N.factorization 17 ≠ 4 := by
  intro hv
  have h8 := qpn_exp_mod8_1 h_qpn h17 (by decide)
  omega

lemma qpn_not_val4_167 {N : ℕ} (h_qpn : IsQuasiperfect N) (h167 : 167 ∈ N.primeFactors) :
    N.factorization 167 ≠ 4 := by
  intro hv
  have h167p : Nat.Prime 167 := by norm_num
  have hex : ExactValuation 167 (2 * 2) N := by rw [show 2 * 2 = 4 from rfl, ← hv]; exact qpn_exact_val h_qpn h167
  have hsig : sigma (167 ^ (2 * 2)) ∣ sigma N := exact_val_sigma_dvd h167p hex
  have h71_sig : 71 ∣ sigma (167 ^ (2 * 2)) := by
    rw [show 2 * 2 = 4 from rfl, sigma_prime_pow4 h167p]; norm_num
  have h71_N : 71 ∣ sigma N := dvd_trans h71_sig hsig
  have hmod := legendre_cattaneo_obstruction h_qpn (by norm_num : Nat.Prime 71) (by decide) h71_N
  omega

lemma qpn_v4_mod8_3_or_7 {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hq : q ∈ N.primeFactors) (hv : N.factorization q = 4) :
    q % 8 = 3 ∨ q % 8 = 7 := by
  have hodd := qpn_prime_odd h_qpn hq
  have h81 : q % 8 ≠ 1 := fun hm => by have := qpn_exp_mod8_1 h_qpn hq hm; omega
  have h85 : q % 8 ≠ 5 := fun hm => by have := qpn_exp_mod8_5 h_qpn hq hm; omega
  omega

lemma qpn_v4_mod5_ne_1 {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h5 : 5 ∣ N) (hq : q ∈ N.primeFactors) (hv : N.factorization q = 4) :
    q % 5 ≠ 1 := by
  intro hmod
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hex : ExactValuation q (2 * 2) N := by rw [show 2 * 2 = 4 from rfl, ← hv]; exact qpn_exact_val h_qpn hq
  have hsig : sigma (q ^ (2 * 2)) ∣ sigma N := exact_val_sigma_dvd hqp hex
  have h5_sig : 5 ∣ sigma (q ^ (2 * 2)) := by
    rw [show 2 * 2 = 4 from rfl, sigma_prime_pow4 hqp]
    have h4 : q ^ 4 % 5 = 1 := by rw [Nat.pow_mod, hmod]
    have h3 : q ^ 3 % 5 = 1 := by rw [Nat.pow_mod, hmod]
    have h2 : q ^ 2 % 5 = 1 := by rw [Nat.pow_mod, hmod]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h5_2N1 : 5 ∣ 2 * N + 1 := h_qpn.2 ▸ dvd_trans h5_sig hsig
  obtain ⟨a, ha⟩ := h5
  obtain ⟨b, hb⟩ := h5_2N1
  omega

lemma sigma_sq_mod_3 {p : ℕ} (hp : p % 3 = 2) : (p * p + p + 1) % 3 = 1 := by
  have : (p * p) % 3 = 1 := by rw [Nat.mul_mod, hp]
  omega

lemma sigma4_mod_3_of_mod1 {q : ℕ} (hq : q % 3 = 1) :
    (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 3 = 2 := by
  have h4 : q ^ 4 % 3 = 1 := by rw [Nat.pow_mod, hq]
  have h3 : q ^ 3 % 3 = 1 := by rw [Nat.pow_mod, hq]
  have h2 : q ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hq]
  omega

lemma overflow_contra {N M R : ℕ} (h_qpn : IsQuasiperfect N)
    (hN : N = M * R) (hcop : Nat.Coprime M R) (hM : 1 ≤ M) (hR : 2 ≤ R)
    (hge : 2 * M ≤ sigma M) : False := by
  have hsig_mul : sigma N = sigma M * sigma R := by
    rw [hN]; unfold sigma; exact Nat.Coprime.sum_divisors_mul hcop
  have hsig_R : R + 1 ≤ sigma R := by
    have h1 : 1 ∈ R.divisors := Nat.one_mem_divisors.mpr (by omega)
    have h2 : R ∈ R.divisors := Nat.mem_divisors.mpr ⟨dvd_refl R, by omega⟩
    have hsub : ({1, R} : Finset ℕ) ⊆ R.divisors := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hsum : ∑ d ∈ ({1, R} : Finset ℕ), d ≤ ∑ d ∈ R.divisors, d :=
      Finset.sum_le_sum_of_subset hsub
    rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ R)] at hsum
    change R + 1 ≤ ∑ d ∈ R.divisors, d; omega
  have h1 : 2 * M * (R + 1) ≤ sigma M * sigma R := Nat.mul_le_mul hge hsig_R
  rw [← hsig_mul, h_qpn.2, hN] at h1
  nlinarith

/-! ### Part 3: Soundness of Quadratic & Quartic Bracket Checkers -/

lemma checkQuadNoRoot_sound {N6 S6 p5 : ℕ}
    (hN6 : 1 ≤ N6) (hS6 : 2 ≤ S6) (hp5 : 2 ≤ p5)
    (heq : S6 * (p5 * p5 + p5 + 1) = 2 * (N6 * (p5 * p5)) + 1)
    (hchk : checkQuadNoRoot N6 S6 = true) : False := by
  unfold checkQuadNoRoot at hchk
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_sub_eq,
    nat_div_eq, nat_add_eq, Nat.ble_eq, Nat.beq_eq] at hchk
  by_cases hov : 2 * N6 ≤ S6
  · have := Nat.mul_le_mul_right (p5 * p5 + p5 + 1) hov; nlinarith
  · simp only [hov, ↓reduceIte] at hchk
    set A := 2 * N6 - S6
    set C := S6 - 1
    set k := S6 / A
    have hA_pos : 1 ≤ A := by omega
    have hA_eq : A + S6 = 2 * N6 := by omega
    have hC_pos : 1 ≤ C := by omega
    have hC_eq : C + 1 = S6 := by omega
    have hquad : A * (p5 * p5) = S6 * p5 + C := by nlinarith
    by_cases h1 : A * ((k + 1) * (k + 1)) = S6 * (k + 1) + C
    · simp [h1] at hchk
    · simp only [h1, ↓reduceIte, Nat.blt_eq] at hchk
      by_cases hle : p5 ≤ k
      · have hAk : A * k ≤ S6 := Nat.mul_div_le S6 A
        have hAp5 : A * p5 ≤ S6 := le_trans (Nat.mul_le_mul_left A hle) hAk
        have hAp5sq : A * (p5 * p5) ≤ S6 * p5 := by
          calc A * (p5 * p5) = (A * p5) * p5 := by ring
            _ ≤ S6 * p5 := Nat.mul_le_mul_right p5 hAp5
        omega
      · by_cases heq1 : p5 = k + 1
        · subst heq1; exact h1 hquad
        · have hge2 : k + 2 ≤ p5 := by omega
          have hS6_lt : S6 < A * (k + 1) := Nat.lt_mul_div_succ S6 (by omega)
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge2
          have hstep : d * S6 ≤ d * (A * (2 * (k + 2) + d)) :=
            Nat.mul_le_mul_left d (by nlinarith)
          have hident :
              A * ((k + 2 + d) * (k + 2 + d)) + d * S6 =
                A * ((k + 2) * (k + 2)) + d * (A * (2 * (k + 2) + d)) + d * S6 := by ring
          have hrhs : S6 * (k + 2 + d) + C = (S6 * (k + 2) + C) + d * S6 := by ring
          omega

private lemma quartic_step_mono {A S6 C x : ℕ} (hAx : S6 < A * x)
    (hgt : S6 * (x * x * x + x * x + x) + C < A * (x * x * (x * x))) :
    S6 * ((x + 1) * (x + 1) * (x + 1) + (x + 1) * (x + 1) + (x + 1)) + C <
      A * ((x + 1) * (x + 1) * ((x + 1) * (x + 1))) := by
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with rfl | hp
    · simp at hAx
    · exact hp
  have h1 : S6 * (3 * x * x + 5 * x + 3) < A * (4 * x * x * x + 6 * x * x + 4 * x + 1) := by
    have hmul : S6 * (4 * x * x + 6 * x + 4) ≤ A * x * (4 * x * x + 6 * x + 4) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have hL :
      A * ((x + 1) * (x + 1) * ((x + 1) * (x + 1))) =
        A * (x * x * (x * x)) + A * (4 * x * x * x + 6 * x * x + 4 * x + 1) := by ring
  have hR :
      S6 * ((x + 1) * (x + 1) * (x + 1) + (x + 1) * (x + 1) + (x + 1)) + C =
        (S6 * (x * x * x + x * x + x) + C) + S6 * (3 * x * x + 5 * x + 3) := by ring
  omega

private lemma quartic_ge_strict {A S6 C x0 : ℕ} (hAx0 : S6 < A * x0)
    (hgt0 : S6 * (x0 * x0 * x0 + x0 * x0 + x0) + C < A * (x0 * x0 * (x0 * x0))) :
    ∀ d : ℕ, S6 * ((x0 + d) * (x0 + d) * (x0 + d) + (x0 + d) * (x0 + d) + (x0 + d)) + C <
      A * ((x0 + d) * (x0 + d) * ((x0 + d) * (x0 + d)))
  | 0 => by simpa using hgt0
  | d + 1 => by
    have ih := quartic_ge_strict hAx0 hgt0 d
    have hAxd : S6 < A * (x0 + d) := by
      calc S6 < A * x0 := hAx0
        _ ≤ A * (x0 + d) := Nat.mul_le_mul_left A (by omega)
    have hstep := quartic_step_mono hAxd ih
    have heq : x0 + (d + 1) = x0 + d + 1 := by omega
    rw [heq]; exact hstep

lemma checkQuarticNoRoot_sound {N6 S6 q : ℕ}
    (hN6 : 1 ≤ N6) (hS6 : 2 ≤ S6) (hq : 2 ≤ q)
    (heq : S6 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) = 2 * (N6 * q ^ 4) + 1)
    (hchk : checkQuarticNoRoot N6 S6 = true) : False := by
  unfold checkQuarticNoRoot at hchk
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_sub_eq,
    nat_div_eq, nat_add_eq, Nat.ble_eq, Nat.beq_eq] at hchk
  by_cases hov : 2 * N6 ≤ S6
  · have h1 := Nat.mul_le_mul_right (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) hov
    have hq3 : 8 ≤ q ^ 3 := by nlinarith
    nlinarith
  · simp only [hov, ↓reduceIte] at hchk
    set A := 2 * N6 - S6
    set C := S6 - 1
    set k := S6 / A
    have hA_pos : 1 ≤ A := by omega
    have hA_eq : A + S6 = 2 * N6 := by omega
    have hC_pos : 1 ≤ C := by omega
    have hC_eq : C + 1 = S6 := by omega
    have hq4_eq : q ^ 4 = q * q * (q * q) := by ring
    have hq3_eq : q ^ 3 + q ^ 2 + q = q * q * q + q * q + q := by ring
    have hquartic : A * (q * q * (q * q)) = S6 * (q * q * q + q * q + q) + C := by
      have : A * q ^ 4 = S6 * (q ^ 3 + q ^ 2 + q) + C := by nlinarith
      rwa [hq4_eq, hq3_eq] at this
    by_cases h1 : A * ((k + 1) * (k + 1) * ((k + 1) * (k + 1))) =
        S6 * ((k + 1) * (k + 1) * (k + 1) + (k + 1) * (k + 1) + (k + 1)) + C
    · simp [h1] at hchk
    · simp only [h1, ↓reduceIte, Nat.blt_eq] at hchk
      have hS6_lt : S6 < A * (k + 1) := Nat.lt_mul_div_succ S6 (by omega)
      by_cases hle : q ≤ k
      · have hAk : A * k ≤ S6 := Nat.mul_div_le S6 A
        have hAq : A * q ≤ S6 := le_trans (Nat.mul_le_mul_left A hle) hAk
        have hAq4 : A * (q * q * (q * q)) ≤ S6 * (q * q * q) := by
          calc A * (q * q * (q * q)) = (A * q) * (q * q * q) := by ring
            _ ≤ S6 * (q * q * q) := Nat.mul_le_mul_right _ hAq
        nlinarith
      · by_cases heq1 : q = k + 1
        · subst heq1; exact h1 hquartic
        · have hge2 : k + 2 ≤ q := by omega
          by_cases hgt1 : S6 * ((k + 1) * (k + 1) * (k + 1) + (k + 1) * (k + 1) + (k + 1)) + C <
              A * ((k + 1) * (k + 1) * ((k + 1) * (k + 1)))
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k + 1 ≤ q)
            have := quartic_ge_strict hS6_lt hgt1 d
            omega
          · simp only [hgt1, ↓reduceIte, Nat.blt_eq] at hchk
            have hAk2 : S6 < A * (k + 2) := by
              calc S6 < A * (k + 1) := hS6_lt
                _ ≤ A * (k + 2) := Nat.mul_le_mul_left A (by omega)
            obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge2
            have := quartic_ge_strict hAk2 hchk d
            omega

/-! ### Part 4: Soundness of Upper-Bound and Range/Tree Checkers -/

lemma checkP4UpperBound_sound {N5 S5 p4 p5 hi : ℕ} (h45 : p4 < p5)
    (heq : S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
      2 * (N5 * (p4 * p4) * (p5 * p5)) + 1)
    (hchk : checkP4UpperBound N5 S5 hi = true) : p4 ≤ hi := by
  by_contra hgt
  have hu4 : hi + 1 ≤ p4 := by omega
  have hu5 : hi + 1 ≤ p5 := by omega
  unfold checkP4UpperBound at hchk
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hchk
  set u := hi + 1
  have hu_pos : 0 < u * u * (u * u) := by positivity
  have hdec4 := quad_ratio_decreasing hu4; have hdec5 := quad_ratio_decreasing hu5
  have hprod :
      S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (u * u * (u * u)) ≤
        2 * (N5 * (p4 * p4) * (p5 * p5)) * (u * u * (u * u)) := by
    calc S5 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (u * u * (u * u))
        = S5 * ((p4 * p4 + p4 + 1) * (u * u)) * ((p5 * p5 + p5 + 1) * (u * u)) := by ring
      _ ≤ S5 * ((u * u + u + 1) * (p4 * p4)) * ((u * u + u + 1) * (p5 * p5)) := by gcongr
      _ = (S5 * ((u * u + u + 1) * (u * u + u + 1))) * (p4 * p4 * (p5 * p5)) := by ring
      _ ≤ (2 * N5 * (u * u * (u * u))) * (p4 * p4 * (p5 * p5)) := Nat.mul_le_mul_right _ hchk
      _ = 2 * (N5 * (p4 * p4) * (p5 * p5)) * (u * u * (u * u)) := by ring
  rw [heq] at hprod; nlinarith

lemma checkP3UpperBound_sound {N4 S4 p3 p4 p5 hi : ℕ} (h34 : p3 < p4) (h45 : p4 < p5)
    (heq : S4 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
      2 * (N4 * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1)
    (hchk : checkP3UpperBound N4 S4 hi = true) : p3 ≤ hi := by
  by_contra hgt
  have hu3 : hi + 1 ≤ p3 := by omega
  have hu4 : hi + 1 ≤ p4 := by omega
  have hu5 : hi + 1 ≤ p5 := by omega
  unfold checkP3UpperBound at hchk
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hchk
  set u := hi + 1
  have hu_pos : 0 < u * u * (u * u) * (u * u) := by positivity
  have hdec3 := quad_ratio_decreasing hu3
  have hdec4 := quad_ratio_decreasing hu4
  have hdec5 := quad_ratio_decreasing hu5
  have hprod :
      S4 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) *
          (u * u * (u * u) * (u * u)) ≤
        2 * (N4 * (p3 * p3) * (p4 * p4) * (p5 * p5)) * (u * u * (u * u) * (u * u)) := by
    calc S4 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) *
            (u * u * (u * u) * (u * u))
        = S4 * ((p3 * p3 + p3 + 1) * (u * u)) * ((p4 * p4 + p4 + 1) * (u * u)) *
            ((p5 * p5 + p5 + 1) * (u * u)) := by ring
      _ ≤ S4 * ((u * u + u + 1) * (p3 * p3)) * ((u * u + u + 1) * (p4 * p4)) *
            ((u * u + u + 1) * (p5 * p5)) := by gcongr
      _ = (S4 * ((u * u + u + 1) * (u * u + u + 1) * (u * u + u + 1))) *
            (p3 * p3 * (p4 * p4) * (p5 * p5)) := by ring
      _ ≤ (2 * N4 * (u * u * (u * u) * (u * u))) * (p3 * p3 * (p4 * p4) * (p5 * p5)) :=
          Nat.mul_le_mul_right _ hchk
      _ = 2 * (N4 * (p3 * p3) * (p4 * p4) * (p5 * p5)) * (u * u * (u * u) * (u * u)) := by ring
  rw [heq] at hprod; nlinarith

lemma checkEulerUB2_sound {Np Sp hi a b sa sb na nb : ℕ} (hhi : 1 ≤ hi)
    (ha : hi + 1 ≤ a → sa * hi ≤ (hi + 1) * na)
    (hb : hi + 1 ≤ b → sb * hi ≤ (hi + 1) * nb)
    (hab : a < b)
    (heq : Sp * sa * sb = 2 * (Np * na * nb) + 1)
    (hchk : checkEulerUB2 Np Sp hi = true) : a ≤ hi := by
  by_contra hgt
  have h1 := ha (by omega)
  have h2 := hb (by omega)
  unfold checkEulerUB2 at hchk
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hchk
  have hhi_pos : 0 < hi * hi := by positivity
  have hprod : Sp * sa * sb * (hi * hi) ≤ 2 * (Np * na * nb) * (hi * hi) := by
    calc Sp * sa * sb * (hi * hi)
        = Sp * (sa * hi) * (sb * hi) := by ring
      _ ≤ Sp * ((hi + 1) * na) * ((hi + 1) * nb) := by gcongr
      _ = (Sp * ((hi + 1) * (hi + 1))) * (na * nb) := by ring
      _ ≤ (2 * Np * (hi * hi)) * (na * nb) := Nat.mul_le_mul_right _ hchk
      _ = 2 * (Np * na * nb) * (hi * hi) := by ring
  rw [heq] at hprod; nlinarith

lemma checkEulerUB3_sound {Np Sp hi a b c sa sb sc na nb nc : ℕ} (hhi : 1 ≤ hi)
    (ha : hi + 1 ≤ a → sa * hi ≤ (hi + 1) * na) (hb : hi + 1 ≤ b → sb * hi ≤ (hi + 1) * nb)
    (hc : hi + 1 ≤ c → sc * hi ≤ (hi + 1) * nc) (hab : a < b) (hbc : b < c)
    (heq : Sp * sa * sb * sc = 2 * (Np * na * nb * nc) + 1)
    (hchk : checkEulerUB3 Np Sp hi = true) : a ≤ hi := by
  by_contra hgt
  have h1 := ha (by omega); have h2 := hb (by omega); have h3 := hc (by omega)
  unfold checkEulerUB3 at hchk; simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hchk
  have hhi_pos : 0 < hi * hi * hi := by positivity
  have hprod : Sp * sa * sb * sc * (hi * hi * hi) ≤ 2 * (Np * na * nb * nc) * (hi * hi * hi) :=
    calc Sp * sa * sb * sc * (hi * hi * hi)
        = Sp * (sa * hi) * (sb * hi) * (sc * hi) := by ring
      _ ≤ Sp * ((hi + 1) * na) * ((hi + 1) * nb) * ((hi + 1) * nc) := by gcongr
      _ = (Sp * ((hi + 1) * (hi + 1) * (hi + 1))) * (na * nb * nc) := by ring
      _ ≤ (2 * Np * (hi * hi * hi)) * (na * nb * nc) := Nat.mul_le_mul_right _ hchk
      _ = 2 * (Np * na * nb * nc) * (hi * hi * hi) := by ring
  rw [heq] at hprod; nlinarith

lemma checkEulerUB4_sound {Np Sp hi a b c d sa sb sc sd na nb nc nd : ℕ} (hhi : 1 ≤ hi)
    (ha : hi + 1 ≤ a → sa * hi ≤ (hi + 1) * na) (hb : hi + 1 ≤ b → sb * hi ≤ (hi + 1) * nb)
    (hc : hi + 1 ≤ c → sc * hi ≤ (hi + 1) * nc) (hd : hi + 1 ≤ d → sd * hi ≤ (hi + 1) * nd)
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (heq : Sp * sa * sb * sc * sd = 2 * (Np * na * nb * nc * nd) + 1)
    (hchk : checkEulerUB4 Np Sp hi = true) : a ≤ hi := by
  by_contra hgt
  have h1 := ha (by omega); have h2 := hb (by omega)
  have h3 := hc (by omega); have h4 := hd (by omega)
  unfold checkEulerUB4 at hchk; simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hchk
  have hhi_pos : 0 < hi * hi * (hi * hi) := by positivity
  have hprod : Sp * sa * sb * sc * sd * (hi * hi * (hi * hi)) ≤
      2 * (Np * na * nb * nc * nd) * (hi * hi * (hi * hi)) :=
    calc Sp * sa * sb * sc * sd * (hi * hi * (hi * hi))
        = Sp * (sa * hi) * (sb * hi) * (sc * hi) * (sd * hi) := by ring
      _ ≤ Sp * ((hi + 1) * na) * ((hi + 1) * nb) * ((hi + 1) * nc) * ((hi + 1) * nd) := by gcongr
      _ = (Sp * (((hi + 1) * (hi + 1)) * ((hi + 1) * (hi + 1)))) * (na * nb * nc * nd) := by ring
      _ ≤ (2 * Np * (hi * hi * (hi * hi))) * (na * nb * nc * nd) := Nat.mul_le_mul_right _ hchk
      _ = 2 * (Np * na * nb * nc * nd) * (hi * hi * (hi * hi)) := by ring
  rw [heq] at hprod; nlinarith

end UALBF.QPN.Div15ConfigB
