import Quasiperfect.AbundancyBound.SubPartitionDiv33

/-!
# Layer 2 Sub-Partition Euler Ceilings (`coprime 105`, `coprime 3 div 19`)
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-- Sub-partition Euler ceiling for `gcd(N, 105) = 1` at `T = 61`: `N / φ(N) < 200080 / 100000`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_coprime_105_t61 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h105 : N.gcd 105 = 1) :
    (N : ℚ) / (N.totient : ℚ) < 200080 / 100000 := by
  have h_ge11 := UALBF.QPN.PrasadSunitha.qpn_coprime_105_primes_ge_11 h_qpn h105
  have h_sub := correction_factor_subset_bound_gen h_qpn N.primeFactors (Finset.Subset.refl _)
    11 (60 + 1) (by decide) (by decide) h_ge11 false (100035017 / 100000000) (by norm_num)
    (fun _p hp => qpn_head_exp_floor_coprime3 h_qpn hp) head_product_bound_coprime3_ge11_61
  have h_eq :
      (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (21600 / 21599 : ℚ) := by norm_num
  rw [h_eq] at h_sub
  have h_corr :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000397 / (10 : ℚ) ^ 6 := lt_trans h_sub (by norm_num)
  have h_decomp := totient_ratio_decomp (abundancy_qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (1000397 / (10 : ℚ) ^ 6) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < 200080 / 100000 := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 1000397) (d := 10 ^ 6)
          (e := 200080) (f := 100000)
          (by decide) (by decide) (by decide) (by decide)

/-- Sub-partition Euler ceiling for `gcd(N, 105) = 1` at `T = 251`:
    `N / φ(N) < EULER_CEILING_COPRIME_105_NUM / EULER_CEILING_COPRIME_105_DEN (= 200074 / 100000)`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h105 : N.gcd 105 = 1) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_COPRIME_105_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN : ℚ)) := by
  have h_ge11 := UALBF.QPN.PrasadSunitha.qpn_coprime_105_primes_ge_11 h_qpn h105
  have h_sub := correction_factor_subset_bound_gen h_qpn N.primeFactors (Finset.Subset.refl _)
    11 251 (by decide) (by decide) h_ge11 false (100036385 / 100000000) (by norm_num)
    (fun _p hp => qpn_head_exp_floor_coprime3 h_qpn hp) head_product_bound_coprime3_11_251
  have h_eq :
      (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (363096 / 363095 : ℚ) := by norm_num
  rw [h_eq] at h_sub
  have h_corr :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000367 / (10 : ℚ) ^ 6 := lt_trans h_sub (by norm_num)
  have h_decomp := totient_ratio_decomp (abundancy_qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (1000367 / (10 : ℚ) ^ 6) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_COPRIME_105_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 1000367) (d := 10 ^ 6)
          (e := UALBF.Manifest.EULER_CEILING_COPRIME_105_NUM)
          (f := UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Shared correction-factor helper for `3 ∤ N ∧ 19 ∣ N`: peels optional `p = 5` (`v_5 ≥ 6`)
    and optional `p = 7` (`v_7 ≥ 4` via `val_7_ge_4_of_div_19`), leaving `p ≥ 11`. -/
lemma correction_factor_bound_coprime_3_div_19_gen {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) (h19 : 19 ∣ N)
    (T : ℕ) (hT : T ≥ 60 + 1) (headBound : ℚ) (h_hb : 0 ≤ headBound)
    (h_head_cap :
      ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 11 T),
        headFactor false p < headBound) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
      (((7 : ℚ) ^ 5 / ((7 : ℚ) ^ 5 - 1)) *
        (headBound *
          ((6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2) /
            (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1)))) := by
  have hnot3 : ∀ p ∈ N.primeFactors, p ≠ 3 := by
    intro p hp hpeq
    subst hpeq
    have h3_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 (dvd_refl 3)
    rw [h_coprime_3] at h3_gcd
    omega
  have h_peel7 : ∀ (S : Finset ℕ), S ⊆ N.primeFactors → (∀ p ∈ S, p ≠ 5) →
      ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      ((7 : ℚ) ^ 5 / ((7 : ℚ) ^ 5 - 1)) *
        (headBound *
          ((6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2) /
            (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1))) := by
    intro S hS_sub hS_ne5
    by_cases h7_mem : 7 ∈ S
    · have h7_pf : 7 ∈ N.primeFactors := hS_sub h7_mem
      have h7_dvd : 7 ∣ N := (Nat.mem_primeFactors.mp h7_pf).2.1
      have h_split7 :
          ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
          ((7 ^ (N.factorization 7 + 1) : ℚ) / (7 ^ (N.factorization 7 + 1) - 1)) *
          ∏ p ∈ S.erase 7,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        (Finset.mul_prod_erase S _ h7_mem).symm
      have h7_le :
          ((7 ^ (N.factorization 7 + 1) : ℚ) / (7 ^ (N.factorization 7 + 1) - 1)) ≤
            (7 : ℚ) ^ 5 / ((7 : ℚ) ^ 5 - 1) :=
        correction_factor_le_pow_factor (by decide) (val_7_ge_4_of_div_19 h_qpn h7_dvd h19)
      have h_sub7 : S.erase 7 ⊆ N.primeFactors := Finset.Subset.trans (Finset.erase_subset 7 S) hS_sub
      have h_ge11 : ∀ p ∈ S.erase 7, p ≥ 11 := fun p hp =>
        prime_ge11_of_not_3_5_7 h_qpn (h_sub7 hp)
          (hnot3 p (h_sub7 hp)) (hS_ne5 p (Finset.mem_erase.mp hp).2) (Finset.mem_erase.mp hp).1
      have h_rest := correction_factor_subset_bound_gen h_qpn (S.erase 7) h_sub7
        11 T (by decide) hT h_ge11 false headBound h_hb
        (fun _p hp => qpn_head_exp_floor_coprime3 h_qpn (h_sub7 hp)) h_head_cap
      have h_rest_pos :
          (0 : ℚ) < ∏ p ∈ S.erase 7,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        Finset.prod_pos (fun p hp => correction_factor_pos (Nat.mem_primeFactors.mp (h_sub7 hp)).1)
      rw [h_split7]
      exact mul_lt_mul' h7_le h_rest (le_of_lt h_rest_pos) (by positivity)
    · have h_ge11 : ∀ p ∈ S, p ≥ 11 := fun p hp =>
        prime_ge11_of_not_3_5_7 h_qpn (hS_sub hp)
          (hnot3 p (hS_sub hp)) (hS_ne5 p hp) (by rintro rfl; exact h7_mem hp)
      have h_rest := correction_factor_subset_bound_gen h_qpn S hS_sub
        11 T (by decide) hT h_ge11 false headBound h_hb
        (fun _p hp => qpn_head_exp_floor_coprime3 h_qpn (hS_sub hp)) h_head_cap
      have hS_pos :
          (0 : ℚ) < ∏ p ∈ S,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        Finset.prod_pos (fun p hp => correction_factor_pos (Nat.mem_primeFactors.mp (hS_sub hp)).1)
      have h_one_le : (1 : ℚ) ≤ (7 : ℚ) ^ 5 / ((7 : ℚ) ^ 5 - 1) := by norm_num
      calc ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
          = 1 * ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by ring
        _ < _ := mul_lt_mul' h_one_le h_rest (le_of_lt hS_pos) (by positivity)
  by_cases h5_mem : 5 ∈ N.primeFactors
  · have h_split5 :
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
    have h_rest := h_peel7 (N.primeFactors.erase 5) (Finset.erase_subset 5 N.primeFactors)
      (fun _p hp => (Finset.mem_erase.mp hp).1)
    have h_rest_pos :
        (0 : ℚ) < ∏ p ∈ N.primeFactors.erase 5,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
      Finset.prod_pos (fun p hp =>
        correction_factor_pos (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1)
    rw [h_split5]
    exact mul_lt_mul' h5_le h_rest (le_of_lt h_rest_pos) (by positivity)
  · have h_rest := h_peel7 N.primeFactors (Finset.Subset.refl _) (fun p hp h5 => h5_mem (h5 ▸ hp))
    have h_one_le : (1 : ℚ) ≤ (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) := by norm_num
    calc ∏ p ∈ N.primeFactors,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
        = 1 * ∏ p ∈ N.primeFactors,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by ring
      _ < _ := mul_lt_mul' h_one_le h_rest (le_of_lt full_correction_factor_pos) (by positivity)

/-- Sub-partition Euler ceiling for `3 ∤ N ∧ 19 ∣ N` at `T = 61`: `N / φ(N) < 200094 / 100000`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_coprime_3_div_19_t61 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) (h19 : 19 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) < 200094 / 100000 := by
  have h_sub := correction_factor_bound_coprime_3_div_19_gen h_qpn h_coprime_3 h19
    (60 + 1) (by decide) (100035017 / 100000000) (by norm_num) head_product_bound_coprime3_ge11_61
  have h_eq :
      (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (21600 / 21599 : ℚ) := by norm_num
  rw [h_eq] at h_sub
  have h_corr :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000469 / (10 : ℚ) ^ 6 := lt_trans h_sub (by norm_num)
  have h_decomp := totient_ratio_decomp (abundancy_qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (1000469 / (10 : ℚ) ^ 6) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < 200094 / 100000 := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 1000469) (d := 10 ^ 6)
          (e := 200094) (f := 100000)
          (by decide) (by decide) (by decide) (by decide)

/-- Sub-partition Euler ceiling for `3 ∤ N ∧ 19 ∣ N` at `T = 251`:
    `N / φ(N) < EULER_CEILING_COPRIME_3_DIV_19_NUM / EULER_CEILING_COPRIME_3_DIV_19_DEN (= 200088 / 100000)`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_coprime_3_div_19 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) (h19 : 19 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN : ℚ)) := by
  have h_sub := correction_factor_bound_coprime_3_div_19_gen h_qpn h_coprime_3 h19
    251 (by decide) (100036385 / 100000000) (by norm_num) head_product_bound_coprime3_11_251
  have h_eq :
      (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (363096 / 363095 : ℚ) := by norm_num
  rw [h_eq] at h_sub
  have h_corr :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      10004390 / (10 : ℚ) ^ 7 := lt_trans h_sub (by norm_num)
  have h_decomp := totient_ratio_decomp (abundancy_qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (10004390 / (10 : ℚ) ^ 7) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 10004390) (d := 10 ^ 7)
          (e := UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM)
          (f := UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Monotonicity of partial Euler products: for any subset `S ⊆ N.primeFactors`
    of `N > 1`, `∏ p ∈ S, p / (p - 1) ≤ N / φ(N)`. -/
@[ualbf_core_theorem]
theorem prefix_euler_prod_le_totient_ratio {N : ℕ} (hN : N > 1)
    {S : Finset ℕ} (hS : S ⊆ N.primeFactors) :
    (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ≤ (N : ℚ) / (N.totient : ℚ) := by
  have hT_pos : (0 : ℚ) < (N.totient : ℚ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hT_ne_zero : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
  have h_full : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_id := Nat.totient_mul_prod_primeFactors N
    have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
        (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_ge : 1 ≤ p := by have := (Nat.mem_primeFactors.mp hp).1.two_le; omega
      rw [Nat.cast_sub hp_ge, Nat.cast_one]
    have h_cast_id : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
        (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
    rw [Nat.cast_mul, Nat.cast_prod] at h_cast_id
    rw [Nat.cast_mul, h_cast_pred] at h_cast_id
    have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      linarith
    rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne_zero h_prod_pred_ne]
    linarith [h_cast_id]
  rw [h_full, ← Finset.prod_sdiff hS]
  have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ p ∈ N.primeFactors \ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h1 : (1 : ℚ) = ∏ _p ∈ N.primeFactors \ S, (1 : ℚ) := (Finset.prod_const_one).symm
    rw [h1]
    apply Finset.prod_le_prod
    · intro _ _; norm_num
    · intro p hp
      have hp_pf := (Finset.mem_sdiff.mp hp).1
      have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp_pf).1.two_le
      rw [le_div_iff₀ (by linarith)]
      linarith
  have hS_pos : (0 : ℚ) < ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp (hS hp)).1.two_le
    exact div_pos (by linarith) (by linarith)
  calc ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))
      = 1 * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by ring
    _ ≤ (∏ p ∈ N.primeFactors \ S, ((p : ℚ) / ((p : ℚ) - 1))) *
        ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_right h_sdiff_ge1 (le_of_lt hS_pos)


end UALBF.QPN.AbundancyBound
