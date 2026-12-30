import Quasiperfect.AnalyticalLowerBound.Part05

/-!
# Analytical Lower Bound — Part 6
-/

namespace UALBF.QPN.AnalyticalLowerBound

set_option exponentiation.threshold 2048
set_option maxRecDepth 2048

open UALBF
open NumberTheory.EulerProduct
open NumberTheory.ProductMinimization
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.AbundancyBound
open Finset

section WithFloorTable
set_option linter.unusedSectionVars false
variable [FloorTableValid]

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n` and `n ∉ W` satisfies `4 ≤ minPrimeExp true n`. -/
def checkExpGeFourBelow (p_min : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n then
      decide (4 ≤ minPrimeExp true n)
    else true) && checkExpGeFourBelow p_min W n

lemma checkExpGeFourBelow_sound (p_min : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkExpGeFourBelow p_min W bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ∉ W → 4 ≤ minPrimeExp true p
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW => by
    unfold checkExpGeFourBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkExpGeFourBelow_sound p_min W n hcheck.2 p hlt hcand hpmin hnotW
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW] at h1
      exact h1

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n`, `n ∉ excl`, and `4 ≤ minPrimeExp true n` satisfies
    `M ≤ minPrimePower true n`. -/
def checkExpGeFourPowerBelow (p_min M : ℕ) (excl : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !excl.contains n &&
        decide (4 ≤ minPrimeExp true n) then
      decide (M ≤ minPrimePower true n)
    else true) && checkExpGeFourPowerBelow p_min M excl n

lemma checkExpGeFourPowerBelow_sound (p_min M : ℕ) (excl : List ℕ) :
    ∀ bound : ℕ, checkExpGeFourPowerBelow p_min M excl bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ∉ excl →
        4 ≤ minPrimeExp true p → M ≤ minPrimePower true p
  | 0, _, p, hp, _, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotExcl, hexp => by
    unfold checkExpGeFourPowerBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkExpGeFourPowerBelow_sound p_min M excl n hcheck.2 p hlt hcand hpmin hnotExcl hexp
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotExcl, hexp] at h1
      exact h1

lemma ceil_1aii_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([41, 3, 5, 23]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([41, 3, 5, 23]).prod := by
  decide

lemma ceil_1aii_71_89_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([89, 3, 5, 23, 71]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([89, 3, 5, 23, 71]).prod := by
  decide

lemma ceil_1aii_89_73_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([73, 3, 5, 23, 89]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([73, 3, 5, 23, 89]).prod := by
  decide

def W_1aii_v3_12_list : List ℕ := [71, 89, 167, 239]

lemma W_1aii_v3_12_card : W_1aii_v3_12_list.toFinset.card = 4 := by decide

lemma W_1aii_v3_12_le :
    ∀ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p ≤ 57121 := by decide

lemma small_1aii_v3_12 :
    checkSmallBelowExcl true 42 57121 W_1aii_v3_12_list [] 240 = true := by decide

lemma prod_1aii_v3_12 :
    147812744788690594983242327015625 ≤
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p := by decide

lemma prod_1aii_v5_16 :
    147812744788690594983242327015625 ≤
      (5 ^ 16) * minPrimePower true 3 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_v3_12_list.toFinset, minPrimePower true p := by decide

def W_1aii_om8_list : List ℕ := [71, 89, 167, 239, 311]

lemma W_1aii_om8_card : W_1aii_om8_list.toFinset.card = 5 := by decide

lemma W_1aii_om8_le :
    ∀ p ∈ W_1aii_om8_list.toFinset, minPrimePower true p ≤ 96721 := by decide

lemma small_1aii_om8 :
    checkSmallBelowExcl true 42 96721 W_1aii_om8_list [] 312 = true := by decide

lemma prod_1aii_om8 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_om8_list.toFinset, minPrimePower true p := by decide

def W_1aii_no71_no89_list : List ℕ := [167, 239, 311, 353]

lemma W_1aii_no71_no89_card : W_1aii_no71_no89_list.toFinset.card = 4 := by decide

lemma W_1aii_no71_no89_le :
    ∀ p ∈ W_1aii_no71_no89_list.toFinset, minPrimePower true p ≤ 124609 := by decide

lemma small_1aii_no71_no89 :
    checkSmallBelowExcl true 42 124609 W_1aii_no71_no89_list [71, 89] 354 = true := by decide

lemma prod_1aii_no71_no89 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        ∏ p ∈ W_1aii_no71_no89_list.toFinset, minPrimePower true p := by decide

def W_1aii_71_no167_list : List ℕ := [239, 311, 353]

lemma W_1aii_71_no167_card : W_1aii_71_no167_list.toFinset.card = 3 := by decide

lemma W_1aii_71_no167_le :
    ∀ p ∈ W_1aii_71_no167_list.toFinset, minPrimePower true p ≤ 124609 := by decide

lemma small_1aii_71_no167 :
    checkSmallBelowExcl true 90 124609 W_1aii_71_no167_list [167] 354 = true := by decide

lemma prod_1aii_71_no167 :
    1120715823281223115632126515625 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 23 *
        minPrimePower true 71 *
        ∏ p ∈ W_1aii_71_no167_list.toFinset, minPrimePower true p := by decide

def checkExpGeFourSharpBelow (p_min : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCandSharp n && decide (p_min ≤ n) && !W.contains n then
      decide (4 ≤ minPrimeExp true n)
    else true) && checkExpGeFourSharpBelow p_min W n

lemma checkExpGeFourSharpBelow_sound (p_min : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkExpGeFourSharpBelow p_min W bound = true →
      ∀ p < bound, primeCandSharp p = true → p_min ≤ p → p ∉ W → 4 ≤ minPrimeExp true p
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW => by
    unfold checkExpGeFourSharpBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkExpGeFourSharpBelow_sound p_min W n hcheck.2 p hlt hcand hpmin hnotW
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW] at h1
      exact h1

lemma exp_ge_four_1aii_249_499 :
    checkExpGeFourSharpBelow 249 [311, 353, 383, 449, 479] 499 = true := by decide

lemma exp_ge_four_1aii_74_239 :
    checkExpGeFourBelow 74 [89, 167] 239 = true := by decide

lemma exp_ge_four_1aii_168_311 :
    checkExpGeFourBelow 168 [239] 311 = true := by decide

lemma small_1aii_89_ge167 :
    checkSmallBelowExcl true 74 27889 [] [89] 167 = true := by decide

/-- Tight `v_3(N) = 4` upper Euler ceiling for Subcase 1a-ii (`3, 5, 23 ∣ N`, `ω(N) = 7`,
    all remaining primes `≥ 42`): `∏ p ∈ S, p / (p - 1) ≤ 512262 / 500000`. -/
lemma euler_S_1aii_v3_4_omega7 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h23_mem : 23 ∈ N.primeFactors) (hv3 : N.factorization 3 = 4)
    (h_omega7 : N.primeFactors.card = 7)
    (hS_prime : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase 23, p.Prime ∧ 42 ≤ p ∧ p ∉ ([] : List ℕ)) :
    ∏ p ∈ ((N.primeFactors.erase 3).erase 5).erase 23, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      (512262 : ℚ) / 500000 := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_tot_eq := totient_ratio_eq_euler_prod h_qpn
  have h_abund_le := abundancy_le_baseline h_qpn (by omega)
  set S1 := N.primeFactors.erase 3
  set S2 := S1.erase 5
  set S := S2.erase 23
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h23_S2 : 23 ∈ S2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩
  have hS_card : S.card = 4 := by
    rw [Finset.card_erase_of_mem h23_S2, Finset.card_erase_of_mem h5_S1,
      Finset.card_erase_of_mem h3_mem, h_omega7]
  let corr : ℕ → ℚ := fun p =>
    (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)
  have h_corr_split :
      ∏ p ∈ N.primeFactors, corr p = corr 3 * (corr 5 * (corr 23 * ∏ p ∈ S, corr p)) := by
    rw [Finset.mul_prod_erase S2 corr h23_S2, Finset.mul_prod_erase S1 corr h5_S1,
      Finset.mul_prod_erase N.primeFactors corr h3_mem]
  have h_corr3_val : corr 3 = (243 : ℚ) / 242 := by
    simp only [corr, hv3]; norm_num
  have h_corr5_le : corr 5 ≤ (78125 : ℚ) / 78124 := by
    have hv5 : 6 ≤ N.factorization 5 := val_ge_6_of_mod8_5 h_qpn h5_mem (by decide)
    have hpow : 78125 ≤ 5 ^ (N.factorization 5 + 1) := by
      calc 78125 = 5 ^ 7 := by decide
        _ ≤ 5 ^ (N.factorization 5 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := frac_div_pred_antitone (a := 78125) (b := 5 ^ (N.factorization 5 + 1)) (by decide) hpow
    have hle' : corr 5 ≤ (78125 : ℚ) / ((78125 : ℚ) - 1) := by
      simpa [corr, Nat.cast_pow, Nat.cast_ofNat] using hle
    linarith
  have h_corr23_le : corr 23 ≤ (6436343 : ℚ) / 6436342 := by
    have hv23 : 4 ≤ N.factorization 23 :=
      minPrimeExp_le_factorization h_qpn true (fun _ => h3) h23_mem
    have hpow : 6436343 ≤ 23 ^ (N.factorization 23 + 1) := by
      calc 6436343 = 23 ^ 5 := by decide
        _ ≤ 23 ^ (N.factorization 23 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := frac_div_pred_antitone (a := 6436343) (b := 23 ^ (N.factorization 23 + 1)) (by decide) hpow
    have hle' : corr 23 ≤ (6436343 : ℚ) / ((6436343 : ℚ) - 1) := by
      simpa [corr, Nat.cast_pow, Nat.cast_ofNat] using hle
    linarith
  set W4 := W_1aii_v3_12_list.toFinset
  have hW4_card : W4.card = 4 := by decide
  let c3 : ℕ → ℚ := fun p => ((p ^ 3 : ℕ) : ℚ) / (((p ^ 3 : ℕ) : ℚ) - 1)
  have h_corr_le_c3 : ∀ p ∈ S, corr p ≤ c3 p := by
    intro p hp
    have hp_pf : p ∈ N.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2
    have ⟨hp_pr, _, _⟩ := hS_prime p hp
    have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_pf
    have hpow : p ^ 3 ≤ p ^ (N.factorization p + 1) :=
      Nat.pow_le_pow_right hp_pr.one_le (by omega)
    have hp3_ge2 : 2 ≤ p ^ 3 := by
      calc 2 ≤ 2 ^ 3 := by decide
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp_pr.two_le 3
    have hle := frac_div_pred_antitone hp3_ge2 hpow
    simpa [corr, c3, Nat.cast_pow] using hle
  have h_corr_out_le : ∀ p ∈ S \ W4, corr p ≤ c3 239 := by
    intro p hp
    have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
    have hp_pf : p ∈ N.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hpS).2).2).2
    have ⟨hp_pr, h42, _⟩ := hS_prime p hpS
    have hmin_le : minPrimePower true p * p ≤ p ^ (N.factorization p + 1) := by
      have hexp := minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf
      unfold minPrimePower
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right hp_pr.one_le (Nat.add_le_add_right hexp 1)
    have h239_le : 239 ^ 3 ≤ p ^ (N.factorization p + 1) := by
      by_cases hlt : p < 240
      · have hnotL : p ∉ W_corr_v3_4_list := by
          intro hm
          have hmem : p ∈ W_1aii_v3_12_list := by
            simp only [W_corr_v3_4_list, W_1aii_v3_12_list, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with rfl | hrest
            · omega
            · exact hrest
          exact hpnotW (List.mem_toFinset.mpr hmem)
        have hchk := checkCorrBelow_sound W_corr_v3_4_list 240 corr_below_240 p hlt
          (primeCandSharp_of_prime hp_pr (by omega)) (by omega) (by omega) hnotL
        exact le_trans hchk hmin_le
      · have hge240 : 240 ≤ p := Nat.le_of_not_lt hlt
        have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_pf
        calc 239 ^ 3 ≤ 240 ^ 3 := by decide
          _ ≤ p ^ 3 := Nat.pow_le_pow_left hge240 3
          _ ≤ p ^ (N.factorization p + 1) := Nat.pow_le_pow_right hp_pr.one_le (by omega)
    have hle := frac_div_pred_antitone (a := 239 ^ 3) (b := p ^ (N.factorization p + 1))
      (by decide) h239_le
    simpa [corr, c3, Nat.cast_pow] using hle
  have h_corr_nn : ∀ p ∈ S, (0 : ℚ) ≤ corr p := by
    intro p hp
    have ⟨hp_pr, _, _⟩ := hS_prime p hp
    have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
    have hpow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
      calc (1 : ℚ) < (p : ℚ) := by linarith
        _ = (p : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℚ) ^ (N.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    exact div_nonneg (by linarith) (by linarith)
  have h_c3_nn : ∀ p ∈ W4, (0 : ℚ) ≤ c3 p := by
    intro p hp
    have hge : ∀ x ∈ W_1aii_v3_12_list.toFinset, 2 ≤ x ^ 3 := by decide
    have h2 : (2 : ℚ) ≤ ((p ^ 3 : ℕ) : ℚ) := by exact_mod_cast hge p hp
    exact div_nonneg (by linarith) (by linarith)
  have hcard_eq_diff : (S \ W4).card = (W4 \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S W4
    have h2 := Finset.card_inter_add_card_sdiff W4 S
    rw [Finset.inter_comm] at h2
    omega
  have h_prod_S_le_W4 : ∏ p ∈ S, corr p ≤ ∏ p ∈ W4, c3 p := by
    rw [← Finset.prod_inter_mul_prod_diff S W4 corr,
      ← Finset.prod_inter_mul_prod_diff W4 S c3, Finset.inter_comm W4 S]
    have h_inter_le : ∏ p ∈ S ∩ W4, corr p ≤ ∏ p ∈ S ∩ W4, c3 p := by
      apply Finset.prod_le_prod
      · intro p hp; exact h_corr_nn p (Finset.mem_inter.mp hp).1
      · intro p hp; exact h_corr_le_c3 p (Finset.mem_inter.mp hp).1
    have h_diff_le : ∏ p ∈ S \ W4, corr p ≤ ∏ p ∈ W4 \ S, c3 p := by
      calc ∏ p ∈ S \ W4, corr p
          ≤ ∏ _p ∈ S \ W4, c3 239 := by
            apply Finset.prod_le_prod
            · intro p hp; exact h_corr_nn p (Finset.mem_sdiff.mp hp).1
            · intro p hp; exact h_corr_out_le p hp
        _ = (c3 239) ^ (S \ W4).card := Finset.prod_const _
        _ = (c3 239) ^ (W4 \ S).card := by rw [hcard_eq_diff]
        _ = ∏ _p ∈ W4 \ S, c3 239 := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ W4 \ S, c3 p := by
            apply Finset.prod_le_prod
            · intro _ _; exact h_c3_nn 239 (by decide)
            · intro p hp
              have hpW : p ∈ W_1aii_v3_12_list.toFinset := (Finset.mem_sdiff.mp hp).1
              have hbounds : ∀ x ∈ W_1aii_v3_12_list.toFinset, 2 ≤ x ^ 3 ∧ x ^ 3 ≤ 239 ^ 3 := by
                decide
              exact frac_div_pred_antitone (hbounds p hpW).1 (hbounds p hpW).2
    have h_inter_nn : (0 : ℚ) ≤ ∏ p ∈ S ∩ W4, c3 p :=
      Finset.prod_nonneg (fun p hp => h_c3_nn p (Finset.mem_inter.mp hp).2)
    have h_diff_nn : (0 : ℚ) ≤ ∏ p ∈ S \ W4, corr p :=
      Finset.prod_nonneg (fun p hp => h_corr_nn p (Finset.mem_sdiff.mp hp).1)
    exact mul_le_mul h_inter_le h_diff_le h_diff_nn h_inter_nn
  have h_W4_val :
      ∏ p ∈ W4, c3 p = c3 71 * (c3 89 * (c3 167 * c3 239)) := by
    have h_nodup : W_1aii_v3_12_list.Nodup := by decide
    rw [List.prod_toFinset c3 h_nodup]
    simp [W_1aii_v3_12_list]
  have h_corrS_nn : (0 : ℚ) ≤ ∏ p ∈ S, corr p := Finset.prod_nonneg h_corr_nn
  have h_corr23_nn : (0 : ℚ) ≤ corr 23 := by
    have hpow_gt1 : (1 : ℚ) < (23 : ℚ) ^ (N.factorization 23 + 1) := by
      calc (1 : ℚ) < (23 : ℚ) := by norm_num
        _ = (23 : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (23 : ℚ) ^ (N.factorization 23 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [corr]; push_cast; exact div_nonneg (by linarith) (by linarith)
  have h_corr5_nn : (0 : ℚ) ≤ corr 5 := by
    have hpow_gt1 : (1 : ℚ) < (5 : ℚ) ^ (N.factorization 5 + 1) := by
      calc (1 : ℚ) < (5 : ℚ) := by norm_num
        _ = (5 : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (5 : ℚ) ^ (N.factorization 5 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [corr]; push_cast; exact div_nonneg (by linarith) (by linarith)
  have h_corr_all_le :
      ∏ p ∈ N.primeFactors, corr p ≤
        ((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * (((6436343 : ℚ) / 6436342) * ∏ p ∈ W4, c3 p)) := by
    rw [h_corr_split, h_corr3_val]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul h_corr5_le
      (mul_le_mul h_corr23_le h_prod_S_le_W4 h_corrS_nn (by norm_num))
      (mul_nonneg h_corr23_nn h_corrS_nn) (by norm_num)
  have h_euler_N :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((23 : ℚ) / 22) *
          ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have ha := Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h23_S2
    have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
    have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
    rw [← ha] at hb
    rw [← hb] at hc
    dsimp only at hc
    simp only [Nat.cast_ofNat] at hc
    rw [← hc]
    ring
  have h_prod_le :
      ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((23 : ℚ) / 22) *
        ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
        (((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * (((6436343 : ℚ) / 6436342) * ∏ p ∈ W4, c3 p))) := by
    calc ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((23 : ℚ) / 22) *
            ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))
        = ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := h_euler_N.symm
      _ = (N : ℚ) / (N.totient : ℚ) := h_tot_eq.symm
      _ = abundancy_index N * ∏ p ∈ N.primeFactors, corr p := h_decomp
      _ ≤ _ := by
          have h_corr_nn_all : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors, corr p := by
            rw [h_corr_split, h_corr3_val]
            exact mul_nonneg (by norm_num) (mul_nonneg h_corr5_nn (mul_nonneg h_corr23_nn h_corrS_nn))
          exact mul_le_mul h_abund_le h_corr_all_le h_corr_nn_all (by norm_num)
  rw [h_W4_val] at h_prod_le
  have h_num :
      ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
        (((243 : ℚ) / 242) *
          (((78125 : ℚ) / 78124) * (((6436343 : ℚ) / 6436342) *
            (c3 71 * (c3 89 * (c3 167 * c3 239)))))) ≤
      ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((23 : ℚ) / 22) * ((512262 : ℚ) / 500000) := by
    simp only [c3]
    norm_num
  linarith

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
