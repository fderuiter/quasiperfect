import Quasiperfect.AbundancyBound.TotientWindows

/-!
# Layer 2 Sub-Partition Euler Ceilings (`33 ∣ N`)
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-! ### Layer 2 Sub-Partition Euler Ceilings (`33 ∣ N`, `gcd(N, 105) = 1`, `3 ∤ N ∧ 19 ∣ N`) -/

/-- Helper: unconditional abundancy upper bound `abundancy_index N < 2 + 1 / 2000000`. -/
lemma qpn_abundancy_lt_two_plus_inv_million {N : ℕ} (h_qpn : IsQuasiperfect N) :
    abundancy_index N < (4000001 : ℚ) / 2000000 := by
  have hN_gt1 := abundancy_qpn_gt_one h_qpn
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have h_N_ge : (2000000 : ℚ) < (N : ℚ) := by
    exact_mod_cast qpn_gt_two_million h_qpn
  rw [qpn_abundancy_target h_qpn]
  have h_inv : 1 / (N : ℚ) < 1 / (2000000 : ℚ) := by
    rw [div_lt_div_iff₀ hN_pos (by norm_num)]
    linarith
  linarith

/-- Helper: primes in `N.primeFactors` excluding `{3, 5}` satisfy `p ≥ 7`. -/
lemma prime_ge7_of_not_3_not_5 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp_pf : p ∈ N.primeFactors) (hp3 : p ≠ 3) (hp5 : p ≠ 5) : p ≥ 7 := by
  have hp_prime := (Nat.mem_primeFactors.mp hp_pf).1
  have hp_odd := qpn_prime_odd h_qpn hp_pf
  have hp2 := hp_prime.two_le
  have hp_ne2 : p ≠ 2 := by omega
  have hp_ne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
  have hp_ne6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp_prime (by decide)
  omega

/-- Helper: primes in `N.primeFactors` excluding `{3, 5, 7}` satisfy `p ≥ 11`. -/
lemma prime_ge11_of_not_3_5_7 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp_pf : p ∈ N.primeFactors) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp7 : p ≠ 7) : p ≥ 11 := by
  have hp_prime := (Nat.mem_primeFactors.mp hp_pf).1
  have hp_ge7 := prime_ge7_of_not_3_not_5 h_qpn hp_pf hp3 hp5
  have hp_ne8 : p ≠ 8 := by intro h; subst h; exact absurd hp_prime (by decide)
  have hp_ne9 : p ≠ 9 := by intro h; subst h; exact absurd hp_prime (by decide)
  have hp_ne10 : p ≠ 10 := by intro h; subst h; exact absurd hp_prime (by decide)
  omega

/-- Correction factor bound for `33 ∣ N` at `T = 61`:
    uses `val_3_ge_6_of_div_33` (`v_3(N) ≥ 6`) and `val_5_ge_6` when `5 ∣ N`. -/
lemma correction_factor_bound_div_33_t61 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h33 : 33 ∣ N) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    1000898 / (10 : ℚ) ^ 6 := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 33) h33
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, Nat.ne_of_gt h_qpn.1⟩
  have h_split3 :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
      ∏ p ∈ N.primeFactors.erase 3,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors _ h3_mem).symm
  have h3_le :
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) ≤
        (3 : ℚ) ^ 7 / ((3 : ℚ) ^ 7 - 1) :=
    correction_factor_le_pow_factor (by decide) (val_3_ge_6_of_div_33 h_qpn h33)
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
      have h_sub : S1.erase 5 ⊆ N.primeFactors :=
        Finset.Subset.trans (Finset.erase_subset 5 S1) (Finset.erase_subset 3 N.primeFactors)
      have h_ge7 : ∀ p ∈ S1.erase 5, p ≥ 7 := fun p hp =>
        prime_ge7_of_not_3_not_5 h_qpn (h_sub hp)
          (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Finset.mem_erase.mp hp).1
      have h_rest := correction_factor_ge7_subset_bound_div3 h_qpn h3 (S1.erase 5) h_sub h_ge7
      have h_rest_pos :
          (0 : ℚ) < ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
        apply Finset.prod_pos
        intro p hp
        exact correction_factor_pos (Nat.mem_primeFactors.mp (h_sub hp)).1
      rw [h_split5]
      exact mul_lt_mul' h5_le h_rest (le_of_lt h_rest_pos) (by positivity)
    · have h_ge7 : ∀ p ∈ S1, p ≥ 7 := fun p hp =>
        prime_ge7_of_not_3_not_5 h_qpn (Finset.mem_erase.mp hp).2
          (Finset.mem_erase.mp hp).1 (by rintro rfl; exact h5_mem hp)
      have h_rest := correction_factor_ge7_subset_bound_div3 h_qpn h3 S1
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
  have h_mul := mul_lt_mul' h3_le hS1_bound (le_of_lt hS1_pos) (by positivity)
  exact lt_trans h_mul (by norm_num)

/-- Sub-partition Euler ceiling for `33 ∣ N` at `T = 61`: `N / φ(N) < 20018 / 10000`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_div_33_t61 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h33 : 33 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) < 20018 / 10000 := by
  have h_decomp := totient_ratio_decomp (abundancy_qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  have h_corr := correction_factor_bound_div_33_t61 h_qpn h33
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (1000898 / (10 : ℚ) ^ 6) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < 20018 / 10000 := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 1000898) (d := 10 ^ 6)
          (e := 20018) (f := 10000)
          (by decide) (by decide) (by decide) (by decide)

/-- Correction factor bound for `33 ∣ N` at `T = 251`:
    uses `val_3_ge_6_of_div_33` (`v_3(N) ≥ 6`), and splits on `5 ∣ N`:
    when `5 ∣ N`, `val_11_ge_6_of_div_5` upgrades `v_11(N) ≥ 6`, yielding `C < 1000850 / 10^6`. -/
lemma correction_factor_bound_div_33 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h33 : 33 ∣ N) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    1000850 / (10 : ℚ) ^ 6 := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 33) h33
  have h11 : 11 ∣ N := dvd_trans (by decide : 11 ∣ 33) h33
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, Nat.ne_of_gt h_qpn.1⟩
  have h_split3 :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
      ∏ p ∈ N.primeFactors.erase 3,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors _ h3_mem).symm
  have h3_le :
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) ≤
        (3 : ℚ) ^ 7 / ((3 : ℚ) ^ 7 - 1) :=
    correction_factor_le_pow_factor (by decide) (val_3_ge_6_of_div_33 h_qpn h33)
  set S1 := N.primeFactors.erase 3
  have hS1_pos :
      (0 : ℚ) < ∏ p ∈ S1,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    exact correction_factor_pos (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1
  have h_t251_eq :
      (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (363096 / 363095 : ℚ) := by norm_num
  have hS1_bound :
      ∏ p ∈ S1,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000392 / (10 : ℚ) ^ 6 := by
    by_cases h5_mem : 5 ∈ S1
    · have h5_pf : 5 ∈ N.primeFactors := (Finset.mem_erase.mp h5_mem).2
      have h5 : 5 ∣ N := (Nat.mem_primeFactors.mp h5_pf).2.1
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
      have h11_mem : 11 ∈ S1.erase 5 := by
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨by decide, by decide, Nat.mem_primeFactors.mpr ⟨by decide, h11, Nat.ne_of_gt h_qpn.1⟩⟩
      have h_split11 :
          ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
          ((11 ^ (N.factorization 11 + 1) : ℚ) / (11 ^ (N.factorization 11 + 1) - 1)) *
          ∏ p ∈ (S1.erase 5).erase 11,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        (Finset.mul_prod_erase (S1.erase 5) _ h11_mem).symm
      have h11_le :
          ((11 ^ (N.factorization 11 + 1) : ℚ) / (11 ^ (N.factorization 11 + 1) - 1)) ≤
            (11 : ℚ) ^ 7 / ((11 : ℚ) ^ 7 - 1) :=
        correction_factor_le_pow_factor (by decide) (val_11_ge_6_of_div_5 h_qpn h5 h11)
      set S2 := (S1.erase 5).erase 11
      have hS2_sub : S2 ⊆ N.primeFactors :=
        Finset.Subset.trans (Finset.erase_subset 11 _)
          (Finset.Subset.trans (Finset.erase_subset 5 _) (Finset.erase_subset 3 _))
      have hS2_ge7 : ∀ p ∈ S2, p ≥ 7 := fun p hp =>
        prime_ge7_of_not_3_not_5 h_qpn (hS2_sub hp)
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      -- Bound S2 by splitting at T = 251; since 11 ∉ S2, head ⊆ fullSet.erase 11.
      have h_head_no11 :
          ∏ p ∈ S2.filter (fun p => p ≤ 251),
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
          (10003824 / (10 : ℚ) ^ 7) / headFactor true 11 := by
        have h_prime : ∀ p ∈ S2, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hS2_sub hp)).1
        have h_le_hf :
            ∏ p ∈ S2.filter (fun p => p ≤ 251),
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
            ∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p := by
          apply Finset.prod_le_prod
          · intro p hp; exact le_of_lt (correction_factor_pos (h_prime p (Finset.mem_filter.mp hp).1))
          · intro p hp
            have hpS := (Finset.mem_filter.mp hp).1
            exact correction_factor_le_pow_factor (h_prime p hpS)
              (qpn_head_exp_floor_div3 h_qpn h3 (hS2_sub hpS))
        set fullSet := Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 251)
        have h11_full : 11 ∈ fullSet := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨by decide, by decide⟩
        have h_sub_no11 : S2.filter (fun p => p ≤ 251) ⊆ fullSet.erase 11 := by
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨(Finset.mem_erase.mp hp.1).1, ⟨hS2_ge7 p hp.1, hp.2⟩, h_prime p hp.1⟩
        have h_le_no11 :
            ∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p ≤
            ∏ p ∈ fullSet.erase 11, headFactor true p := by
          have h_eq : ∏ p ∈ fullSet.erase 11, headFactor true p =
              (∏ p ∈ fullSet.erase 11 \ S2.filter (fun p => p ≤ 251), headFactor true p) *
              (∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p) :=
            (Finset.prod_sdiff h_sub_no11).symm
          have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ p ∈ fullSet.erase 11 \ S2.filter (fun p => p ≤ 251),
              headFactor true p := by
            have h1 : (1 : ℚ) = ∏ _p ∈ fullSet.erase 11 \ S2.filter (fun p => p ≤ 251), (1 : ℚ) :=
              (Finset.prod_const_one).symm
            rw [h1]
            apply Finset.prod_le_prod
            · intro _ _; norm_num
            · intro p hp
              exact headFactor_ge_one true
                (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2).2
          have h_pos : (0 : ℚ) < ∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p :=
            Finset.prod_pos (fun p hp => headFactor_pos true (h_prime p (Finset.mem_filter.mp hp).1))
          calc ∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p
              = 1 * ∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h_sdiff_ge1 (le_of_lt h_pos)
            _ = ∏ p ∈ fullSet.erase 11, headFactor true p := h_eq.symm
        have h_full_split :
            ∏ p ∈ fullSet, headFactor true p =
              headFactor true 11 * ∏ p ∈ fullSet.erase 11, headFactor true p :=
          (Finset.mul_prod_erase fullSet _ h11_full).symm
        have h11_hf_pos : (0 : ℚ) < headFactor true 11 := headFactor_pos true (by decide)
        have h_no11_lt :
            ∏ p ∈ fullSet.erase 11, headFactor true p <
              (10003824 / (10 : ℚ) ^ 7) / headFactor true 11 := by
          rw [lt_div_iff₀ h11_hf_pos, mul_comm, ← h_full_split]
          exact head_product_bound_div3_7_251
        exact lt_of_le_of_lt (le_trans h_le_hf h_le_no11) h_no11_lt
      have h_tail_S2 :
          ∏ p ∈ S2.filter (fun p => ¬ p ≤ 251),
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
          363096 / 363095 := by
        have h_prime : ∀ p ∈ S2, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hS2_sub hp)).1
        have h_le_cube :
            ∏ p ∈ S2.filter (fun p => ¬ p ≤ 251),
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
            ∏ p ∈ S2.filter (fun p => ¬ p ≤ 251), ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp; exact le_of_lt (correction_factor_pos (h_prime p (Finset.mem_filter.mp hp).1))
          · intro p hp
            have hpS := (Finset.mem_filter.mp hp).1
            exact correction_factor_le_cube_factor (hS2_ge7 p hpS)
              (qpn_factorization_ge_two h_qpn (hS2_sub hpS))
        have h_tb := tail_correction_bound_generic 251 (by decide)
          (S2.filter (fun p => ¬ p ≤ 251))
          (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
          (fun p hp => h_prime p (Finset.mem_filter.mp hp).1)
        rw [h_t251_eq] at h_tb
        exact le_trans h_le_cube h_tb
      have hS2_split :
          ∏ p ∈ S2, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
          (∏ p ∈ S2.filter (fun p => p ≤ 251),
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))) *
          (∏ p ∈ S2.filter (fun p => ¬ p ≤ 251),
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not S2 (fun p => p ≤ 251)]
      have hS2_tail_pos :
          (0 : ℚ) < ∏ p ∈ S2.filter (fun p => ¬ p ≤ 251),
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        Finset.prod_pos (fun p hp =>
          correction_factor_pos (Nat.mem_primeFactors.mp (hS2_sub (Finset.mem_filter.mp hp).1)).1)
      have hS2_pos :
          (0 : ℚ) < ∏ p ∈ S2,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        Finset.prod_pos (fun p hp => correction_factor_pos (Nat.mem_primeFactors.mp (hS2_sub hp)).1)
      have hS2_bound :
          ∏ p ∈ S2, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
            ((10003824 / (10 : ℚ) ^ 7) / headFactor true 11) * (363096 / 363095) := by
        rw [hS2_split]
        exact mul_lt_mul h_head_no11 h_tail_S2 hS2_tail_pos
          (div_nonneg (by norm_num) (le_of_lt (headFactor_pos true (by decide))))
      have h_rest5_pos :
          (0 : ℚ) < ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        Finset.prod_pos (fun p hp =>
          correction_factor_pos (Nat.mem_primeFactors.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1)
      have h_rest5_bound :
          ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
          ((11 : ℚ) ^ 7 / ((11 : ℚ) ^ 7 - 1)) *
            (((10003824 / (10 : ℚ) ^ 7) / headFactor true 11) * (363096 / 363095)) := by
        rw [h_split11]
        exact mul_lt_mul' h11_le hS2_bound (le_of_lt hS2_pos) (by positivity)
      rw [h_split5]
      have h_mul5 := mul_lt_mul' h5_le h_rest5_bound (le_of_lt h_rest5_pos) (by positivity)
      exact lt_trans h_mul5 (by norm_num [headFactor, headExpFloor])
    · have h_ge7 : ∀ p ∈ S1, p ≥ 7 := fun p hp =>
        prime_ge7_of_not_3_not_5 h_qpn (Finset.mem_erase.mp hp).2
          (Finset.mem_erase.mp hp).1 (by rintro rfl; exact h5_mem hp)
      have h_rest := correction_factor_subset_bound_gen h_qpn S1
        (Finset.erase_subset 3 N.primeFactors) 7 251 (by decide) (by decide) h_ge7 true
        (10003824 / (10 : ℚ) ^ 7) (by norm_num)
        (fun _p hp => qpn_head_exp_floor_div3 h_qpn h3 (Finset.mem_erase.mp hp).2)
        head_product_bound_div3_7_251
      rw [h_t251_eq] at h_rest
      exact lt_trans h_rest (by norm_num)
  rw [h_split3]
  have h_mul := mul_lt_mul' h3_le hS1_bound (le_of_lt hS1_pos) (by positivity)
  exact lt_trans h_mul (by norm_num)

/-- Sub-partition Euler ceiling for `33 ∣ N` at `T = 251`:
    `N / φ(N) < EULER_CEILING_DIV_33_NUM / EULER_CEILING_DIV_33_DEN (= 200171 / 100000)`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_div_33 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h33 : 33 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_DIV_33_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_33_DEN : ℚ)) := by
  have h_decomp := totient_ratio_decomp (abundancy_qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  have h_corr := correction_factor_bound_div_33 h_qpn h33
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (1000850 / (10 : ℚ) ^ 6) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_DIV_33_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_33_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 1000850) (d := 10 ^ 6)
          (e := UALBF.Manifest.EULER_CEILING_DIV_33_NUM)
          (f := UALBF.Manifest.EULER_CEILING_DIV_33_DEN)
          (by decide) (by decide) (by decide) (by decide)


end UALBF.QPN.AbundancyBound
