import Quasiperfect.AbundancyBound.HeadMod9

/-!
# Mod-9 Exempt-Prime Head-Product Theorems (`7 ≤ p ≤ 251`)
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-- **Mod-9 (`N % 9 ∈ {1, 7}`) 1-exempt-prime head-product ceiling (`7 ≤ p ≤ 251`, base floors)**:
    wires `qpn_mod_nine_one_or_seven_unique_prime` into the `7 ≤ p ≤ 251` correction-factor
    product. Whenever `7 ∈ S → 4 ≤ v_7(N)` (covering `p₀ ≠ 7`, `7 ∤ N`, and `19 ∣ N` via
    `val_7_ge_4_of_div_19`), the head-product excess drops from `3,288.83 ppm` to at most
    `415.50 ppm` (`< 100041550 / 100000000`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem head_product_bound_mod_nine_one_or_seven_ge7_251 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7)
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251)
    (h7 : 7 ∈ S → 4 ≤ N.factorization 7) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      100041550 / 100000000 := by
  obtain ⟨p₀, _, _, _, hother, _⟩ :=
    UALBF.QPN.ValuationConservation.qpn_mod_nine_one_or_seven_unique_prime h_qpn hmod
  have hS_primes : S ⊆ primes_7_251_list.toFinset := by
    intro p hp
    apply primes_7_251_sub
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr (hS_range p hp), (Nat.mem_primeFactors.mp (hS_sub hp)).1⟩
  have h1 :
      ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
        (954305 / 954273 : ℚ) * ∏ p ∈ S, headFactor true p := by
    apply prod_le_one_exempt (p₀ := p₀) (by norm_num)
    · intro p hp
      exact le_of_lt (correction_factor_pos (Nat.mem_primeFactors.mp (hS_sub hp)).1)
    · intro p hp
      exact le_of_lt (headFactor_pos true (Nat.mem_primeFactors.mp (hS_sub hp)).1)
    · intro p hp hne
      exact correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp)).1
        (qpn_head_exp_floor_true_of_mod3 h_qpn (hS_sub hp) (fun h31 => hother p (hS_sub hp) hne h31))
    · intro hp₀S
      by_cases hp7 : p₀ = 7
      · subst hp7
        have hle := correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp₀S)).1
          (qpn_head_exp_floor_true_of_mod3 h_qpn (hS_sub hp₀S) (fun _ => h7 hp₀S))
        have hpos := le_of_lt (headFactor_pos true (Nat.mem_primeFactors.mp (hS_sub hp₀S)).1)
        calc ((7 ^ (N.factorization 7 + 1) : ℚ) / (7 ^ (N.factorization 7 + 1) - 1))
            ≤ headFactor true 7 := hle
          _ = 1 * headFactor true 7 := (one_mul _).symm
          _ ≤ (954305 / 954273 : ℚ) * headFactor true 7 :=
              mul_le_mul_of_nonneg_right (by norm_num) hpos
      · have hle_false := correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp₀S)).1
          (qpn_head_exp_floor_coprime3 h_qpn (hS_sub hp₀S))
        exact le_trans hle_false
          (headFactor_exempt_ratio_le_31 (List.mem_toFinset.mp (hS_primes hp₀S)) hp7)
  have h2 : ∏ p ∈ S, headFactor true p ≤ ∏ p ∈ primes_7_251_list.toFinset, headFactor true p :=
    headProd_mono_subset (headExpFloor true) hS_primes (by decide)
  have h3 := head_product_bound_div3_7_251_tight
  calc ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      ≤ (954305 / 954273 : ℚ) * ∏ p ∈ S, headFactor true p := h1
    _ ≤ (954305 / 954273 : ℚ) * ∏ p ∈ primes_7_251_list.toFinset, headFactor true p :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ < (954305 / 954273 : ℚ) * (1000381952 / 1000000000) :=
        mul_lt_mul_of_pos_left h3 (by norm_num)
    _ < 100041550 / 100000000 := by norm_num

/-- Parameterized mod-9 (`N % 9 ∈ {1, 7}`) 1-exempt-prime head-product ceiling
    (`7 ≤ p ≤ 251`, certified floors), instantiated unconditionally in
    `QuasiperfectCerts/PrasadSunithaCert.lean`. -/
theorem head_product_bound_mod_nine_one_or_seven_cert_ge7_251_of_floor
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable
      UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7)
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251)
    (h7 : 7 ∈ S → 4 ≤ N.factorization 7) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000315871 / 1000000000 := by
  obtain ⟨p₀, _, _, _, hother, _⟩ :=
    UALBF.QPN.ValuationConservation.qpn_mod_nine_one_or_seven_unique_prime h_qpn hmod
  have hS_primes : S ⊆ primes_7_251_list.toFinset := by
    intro p hp
    apply primes_7_251_sub
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr (hS_range p hp), (Nat.mem_primeFactors.mp (hS_sub hp)).1⟩
  have hcert_le : ∀ p ∈ N.primeFactors,
      headCertFloorAux p UALBF.QPN.ValuationOrder.improvedPrimeFloorTable ≤ N.factorization p := by
    intro p hp
    exact headCertFloorAux_le_factorization h_qpn hp
      UALBF.QPN.ValuationOrder.improvedPrimeFloorTable
      (fun e he hmem =>
        UALBF.QPN.ValuationOrderCert.checkFloorTable_sound
          UALBF.QPN.ValuationOrder.improvedPrimeFloorTable h_floor e he h_qpn hmem)
  have h1 :
      ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
        (954305 / 954273 : ℚ) * ∏ p ∈ S, headFactorCert true p := by
    apply prod_le_one_exempt (p₀ := p₀) (by norm_num)
    · intro p hp
      exact le_of_lt (correction_factor_pos (Nat.mem_primeFactors.mp (hS_sub hp)).1)
    · intro p hp
      have hp2 := (Nat.mem_primeFactors.mp (hS_sub hp)).1.two_le
      exact le_trans zero_le_one (headFactor_ge_one_of_exp (headExpFloorCert true) hp2)
    · intro p hp hne
      have hfloor : headExpFloorCert true p ≤ N.factorization p :=
        Nat.max_le.mpr
          ⟨qpn_head_exp_floor_true_of_mod3 h_qpn (hS_sub hp)
              (fun h31 => hother p (hS_sub hp) hne h31),
           hcert_le p (hS_sub hp)⟩
      exact correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp)).1 hfloor
    · intro hp₀S
      by_cases hp7 : p₀ = 7
      · subst hp7
        have hfloor : headExpFloorCert true 7 ≤ N.factorization 7 :=
          Nat.max_le.mpr
            ⟨qpn_head_exp_floor_true_of_mod3 h_qpn (hS_sub hp₀S) (fun _ => h7 hp₀S),
             hcert_le 7 (hS_sub hp₀S)⟩
        have hle := correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp₀S)).1 hfloor
        have hpos : (0 : ℚ) ≤ headFactorCert true 7 :=
          le_trans zero_le_one
            (headFactor_ge_one_of_exp (headExpFloorCert true) (by decide))
        calc ((7 ^ (N.factorization 7 + 1) : ℚ) / (7 ^ (N.factorization 7 + 1) - 1))
            ≤ headFactorCert true 7 := hle
          _ = 1 * headFactorCert true 7 := (one_mul _).symm
          _ ≤ (954305 / 954273 : ℚ) * headFactorCert true 7 :=
              mul_le_mul_of_nonneg_right (by norm_num) hpos
      · have hfloor_false : headExpFloorCert false p₀ ≤ N.factorization p₀ :=
          Nat.max_le.mpr
            ⟨qpn_head_exp_floor_coprime3 h_qpn (hS_sub hp₀S),
             hcert_le p₀ (hS_sub hp₀S)⟩
        have hle_false :=
          correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp₀S)).1 hfloor_false
        exact le_trans hle_false
          (headFactorCert_exempt_ratio_le_31 (List.mem_toFinset.mp (hS_primes hp₀S)) hp7)
  have h2 :
      ∏ p ∈ S, headFactorCert true p ≤ ∏ p ∈ primes_7_251_list.toFinset, headFactorCert true p :=
    headProd_mono_subset (headExpFloorCert true) hS_primes (by decide)
  have h3 := head_product_bound_div3_cert_7_251
  calc ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      ≤ (954305 / 954273 : ℚ) * ∏ p ∈ S, headFactorCert true p := h1
    _ ≤ (954305 / 954273 : ℚ) * ∏ p ∈ primes_7_251_list.toFinset, headFactorCert true p :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ < (954305 / 954273 : ℚ) * (10002823281 / 10000000000) :=
        mul_lt_mul_of_pos_left h3 (by norm_num)
    _ < 1000315871 / 1000000000 := by norm_num

/-- Parameterized corollary for `N % 9 ∈ {1, 7}` and `7 ∤ N`. -/
theorem head_product_bound_mod_nine_not_div_7_ge7_251_of_floor
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable
      UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7) (h7 : ¬ (7 ∣ N))
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000315871 / 1000000000 :=
  head_product_bound_mod_nine_one_or_seven_cert_ge7_251_of_floor h_floor h_qpn hmod S hS_sub hS_range
    (fun h7S => False.elim (h7 (Nat.dvd_of_mem_primeFactors (hS_sub h7S))))

/-- Parameterized corollary for `N % 9 ∈ {1, 7}` and `19 ∣ N`. -/
theorem head_product_bound_mod_nine_div_19_ge7_251_of_floor
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable
      UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7) (h19 : 19 ∣ N)
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000315871 / 1000000000 :=
  head_product_bound_mod_nine_one_or_seven_cert_ge7_251_of_floor h_floor h_qpn hmod S hS_sub hS_range
    (fun h7S => val_7_ge_4_of_div_19 h_qpn (Nat.dvd_of_mem_primeFactors (hS_sub h7S)) h19)

end UALBF.QPN.AbundancyBound
