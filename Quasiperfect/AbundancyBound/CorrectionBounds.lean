import Quasiperfect.AbundancyBound.HeadProducts

/-!
# Partitioned Full Correction Factor Bounds
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-! ### Full Correction Factor Bounds (Partitioned) -/

/-- The full correction factor C = ∏ p^{v+1}/(p^{v+1}-1) over all
    prime factors of a QPN with gcd(N,15) = 1 is < 100333/100000.
    Uses partition-aware valuation floors on head primes (7 ≤ p ≤ 61)
    and the mod-6 prime tail bound (p > 61). -/
lemma correction_factor_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    100333 / 100000 := by
  have h_ge7 := qpn_coprime_15_primes_ge_7 h_qpn h_coprime
  have h_sub := correction_factor_ge7_subset_bound_coprime3 h_qpn N.primeFactors
    (Finset.Subset.refl _) h_ge7
  have h_arith : (100328 / 100000 : ℚ) * (21600 / 21599) < 100333 / 100000 := by
    norm_num
  exact lt_trans h_sub h_arith

/-- Partitioned correction factor bound for `3 ∤ N ∧ 5 ∣ N`:
    using `v_5(N) ≥ 6` (`val_5_ge_6`), the factor at `p = 5` is `≤ 5^7 / (5^7 - 1)`
    and all remaining prime factors satisfy `p ≥ 7`, yielding `C < 100334 / 100000`. -/
@[ualbf_core_theorem]
lemma correction_factor_bound_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) (h_div_5 : 5 ∣ N) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    100334 / 100000 := by
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h_div_5, Nat.ne_of_gt h_qpn.1⟩
  have h_split :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) *
      ∏ p ∈ N.primeFactors.erase 5,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors _ h5_mem).symm
  have h5_le :
      ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) ≤
        (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) :=
    correction_factor_le_pow_factor (by decide) (val_5_ge_6 h_qpn h5_mem)
  have h_ge7 : ∀ p ∈ N.primeFactors.erase 5, p ≥ 7 := by
    intro p hp
    have hp_ne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
    have hp_pf : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
    have hp_prime := (Nat.mem_primeFactors.mp hp_pf).1
    have hp_dvd := (Nat.mem_primeFactors.mp hp_pf).2.1
    have hp_odd := qpn_prime_odd h_qpn hp_pf
    have hp_ne3 : p ≠ 3 := by
      rintro rfl
      have h3_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd hp_dvd (dvd_refl 3)
      rw [h_coprime_3] at h3_gcd
      omega
    have hp2 := hp_prime.two_le
    have hp_ne2 : p ≠ 2 := by omega
    have hp_ne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
    have hp_ne6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp_prime (by decide)
    omega
  have h_rest := correction_factor_ge7_subset_bound_coprime3 h_qpn (N.primeFactors.erase 5)
    (Finset.erase_subset 5 N.primeFactors) h_ge7
  have h_rest_pos :
      (0 : ℚ) < ∏ p ∈ N.primeFactors.erase 5,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    exact correction_factor_pos (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1
  rw [h_split]
  have h_mul :
      ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) *
        (∏ p ∈ N.primeFactors.erase 5,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))) <
      ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
        ((100328 / 100000 : ℚ) * (21600 / 21599)) :=
    mul_lt_mul' h5_le h_rest (le_of_lt h_rest_pos) (by positivity)
  have h_arith :
      ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
        ((100328 / 100000 : ℚ) * (21600 / 21599)) < 100334 / 100000 := by
    norm_num
  exact lt_trans h_mul h_arith

/-- Partitioned correction factor bound for `3 ∣ N`:
    using `v_3(N) ≥ 4` (`val_3_ge_4`), `v_5(N) ≥ 6` (`val_5_ge_6`) when `5 ∣ N`,
    and partition-aware valuation floors for `p ≥ 7`, yielding `C < 100458 / 100000`. -/
@[ualbf_core_theorem]
lemma correction_factor_bound_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_div_3 : 3 ∣ N) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    100458 / 100000 := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h_div_3, Nat.ne_of_gt h_qpn.1⟩
  have h_split3 :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
      ∏ p ∈ N.primeFactors.erase 3,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors _ h3_mem).symm
  have h3_le :
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) ≤
        (3 : ℚ) ^ 5 / ((3 : ℚ) ^ 5 - 1) :=
    correction_factor_le_pow_factor (by decide) (val_3_ge_4 h_qpn h3_mem)
  set S1 := N.primeFactors.erase 3
  have hS1_pos :
      (0 : ℚ) < ∏ p ∈ S1,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    exact correction_factor_pos (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1
  have hS1_bound :
      ∏ p ∈ S1,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
        ((100038 / 100000 : ℚ) * (21600 / 21599)) := by
    by_cases h5_mem : 5 ∈ S1
    · have h5_pf : 5 ∈ N.primeFactors := (Finset.mem_erase.mp h5_mem).2
      have h_split5 :
          ∏ p ∈ S1,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
          ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) *
          ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        (Finset.mul_prod_erase S1 _ h5_mem).symm
      have h5_le :
          ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) ≤
            (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) :=
        correction_factor_le_pow_factor (by decide) (val_5_ge_6 h_qpn h5_pf)
      have h_ge7 : ∀ p ∈ S1.erase 5, p ≥ 7 := by
        intro p hp
        have hp_ne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
        have hp_s1 : p ∈ S1 := (Finset.mem_erase.mp hp).2
        have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp_s1).1
        have hp_pf : p ∈ N.primeFactors := (Finset.mem_erase.mp hp_s1).2
        have hp_prime := (Nat.mem_primeFactors.mp hp_pf).1
        have hp_odd := qpn_prime_odd h_qpn hp_pf
        have hp2 := hp_prime.two_le
        have hp_ne2 : p ≠ 2 := by omega
        have hp_ne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
        have hp_ne6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp_prime (by decide)
        omega
      have h_sub : S1.erase 5 ⊆ N.primeFactors :=
        Finset.Subset.trans (Finset.erase_subset 5 S1) (Finset.erase_subset 3 N.primeFactors)
      have h_rest := correction_factor_ge7_subset_bound_div3 h_qpn h_div_3 (S1.erase 5) h_sub h_ge7
      have h_rest_pos :
          (0 : ℚ) < ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
        apply Finset.prod_pos
        intro p hp
        exact correction_factor_pos (Nat.mem_primeFactors.mp (h_sub hp)).1
      rw [h_split5]
      exact mul_lt_mul' h5_le h_rest (le_of_lt h_rest_pos) (by positivity)
    · have h_ge7 : ∀ p ∈ S1, p ≥ 7 := by
        intro p hp
        have hp_ne5 : p ≠ 5 := by rintro rfl; exact h5_mem hp
        have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
        have hp_pf : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
        have hp_prime := (Nat.mem_primeFactors.mp hp_pf).1
        have hp_odd := qpn_prime_odd h_qpn hp_pf
        have hp2 := hp_prime.two_le
        have hp_ne2 : p ≠ 2 := by omega
        have hp_ne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
        have hp_ne6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp_prime (by decide)
        omega
      have h_rest := correction_factor_ge7_subset_bound_div3 h_qpn h_div_3 S1
        (Finset.erase_subset 3 N.primeFactors) h_ge7
      have h_one_le : (1 : ℚ) ≤ (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) := by norm_num
      calc ∏ p ∈ S1,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
          = 1 * ∏ p ∈ S1,
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by ring
        _ < ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
              ((100038 / 100000 : ℚ) * (21600 / 21599)) :=
            mul_lt_mul' h_one_le h_rest (le_of_lt hS1_pos) (by positivity)
  rw [h_split3]
  have h_mul :
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
        (∏ p ∈ S1,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))) <
      ((3 : ℚ) ^ 5 / ((3 : ℚ) ^ 5 - 1)) *
        (((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
          ((100038 / 100000 : ℚ) * (21600 / 21599))) :=
    mul_lt_mul' h3_le hS1_bound (le_of_lt hS1_pos) (by positivity)
  have h_arith :
      ((3 : ℚ) ^ 5 / ((3 : ℚ) ^ 5 - 1)) *
        (((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
          ((100038 / 100000 : ℚ) * (21600 / 21599))) < 100458 / 100000 := by
    norm_num
  exact lt_trans h_mul h_arith


end UALBF.QPN.AbundancyBound
