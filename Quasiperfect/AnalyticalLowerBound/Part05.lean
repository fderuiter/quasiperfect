import Quasiperfect.AnalyticalLowerBound.Part04

/-!
# Analytical Lower Bound — Part 5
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

/-- Tight `v_3(N) = 4` upper Euler ceiling for Subcase 1a-i (`3, 5, 17 ∣ N`, all remaining primes
    `≥ 114`): `∏ p ∈ S, p / (p - 1) ≤ 504152 / 500000`. -/
lemma euler_S_1ai_v3_4 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h17_mem : 17 ∈ N.primeFactors) (hv3 : N.factorization 3 = 4)
    (h_omega7 : 7 ≤ N.primeFactors.card)
    (hS_prime : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase 17, p.Prime ∧ 114 ≤ p ∧ p ∉ ([] : List ℕ)) :
    ∏ p ∈ ((N.primeFactors.erase 3).erase 5).erase 17, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      (504152 : ℚ) / 500000 := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_tot_eq := totient_ratio_eq_euler_prod h_qpn
  have h_abund_le := abundancy_le_baseline h_qpn h_omega7
  set S1 := N.primeFactors.erase 3
  set S2 := S1.erase 5
  set S := S2.erase 17
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h17_S2 : 17 ∈ S2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
  let corr : ℕ → ℚ := fun p =>
    (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)
  have h_corr_split :
      ∏ p ∈ N.primeFactors, corr p = corr 3 * (corr 5 * (corr 17 * ∏ p ∈ S, corr p)) := by
    rw [Finset.mul_prod_erase S2 corr h17_S2, Finset.mul_prod_erase S1 corr h5_S1,
      Finset.mul_prod_erase N.primeFactors corr h3_mem]
  have h_corr3_val : corr 3 = (243 : ℚ) / 242 := by
    simp only [corr, hv3]; norm_num
  have h_corr5_le : corr 5 ≤ (78125 : ℚ) / 78124 := by
    have hv5 : 6 ≤ N.factorization 5 := val_ge_6_of_mod8_5 h_qpn h5_mem (by decide)
    have hpow : 78125 ≤ 5 ^ (N.factorization 5 + 1) :=
      le_trans (by decide : 78125 ≤ 5 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega))
    have hle : corr 5 ≤ (78125 : ℚ) / ((78125 : ℚ) - 1) := by
      simpa [corr, Nat.cast_pow, Nat.cast_ofNat] using
        frac_div_pred_antitone (a := 78125) (b := 5 ^ (N.factorization 5 + 1)) (by decide) hpow
    linarith
  have h_corr17_le : corr 17 ≤ (4913 : ℚ) / 4912 := by
    have hv17 : 2 ≤ N.factorization 17 := qpn_factorization_ge_two h_qpn h17_mem
    have hpow : 4913 ≤ 17 ^ (N.factorization 17 + 1) :=
      le_trans (by decide : 4913 ≤ 17 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
    have hle : corr 17 ≤ (4913 : ℚ) / ((4913 : ℚ) - 1) := by
      simpa [corr, Nat.cast_pow, Nat.cast_ofNat] using
        frac_div_pred_antitone (a := 4913) (b := 17 ^ (N.factorization 17 + 1)) (by decide) hpow
    linarith
  have h_corr_nn : ∀ p ∈ S, (0 : ℚ) ≤ corr p := by
    intro p hp
    have ⟨hp_pr, _, _⟩ := hS_prime p hp
    have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
    have hpow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
      calc (1 : ℚ) < (p : ℚ) := by linarith
        _ = (p : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (p : ℚ) ^ (N.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    exact div_nonneg (by linarith) (by linarith)
  have h_corrS_le : ∏ p ∈ S, corr p ≤ (69984 : ℚ) / 69983 := by
    have h_le_c3 : ∏ p ∈ S, corr p ≤ ∏ p ∈ S, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) := by
      apply Finset.prod_le_prod h_corr_nn
      intro p hp
      have hp_pf : p ∈ N.primeFactors :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2
      have ⟨_, h114, _⟩ := hS_prime p hp
      have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_pf
      exact correction_factor_le_cube_factor (by omega) hv_ge2
    have h_tail :=
      NumberTheory.RationalBounds.tail_correction_bound_generic 109 (by decide) S
        (fun p hp => by have := (hS_prime p hp).2.1; omega)
        (fun p hp => (hS_prime p hp).1)
    have h_tail_val :
        (6 * (6 * (((109 - 1) / 6 : ℕ) : ℚ)) ^ 2) /
          (6 * (6 * (((109 - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) = (69984 : ℚ) / 69983 := by
      norm_num
    linarith
  have h_corrS_nn : (0 : ℚ) ≤ ∏ p ∈ S, corr p := Finset.prod_nonneg h_corr_nn
  have h_corr17_nn : (0 : ℚ) ≤ corr 17 := by
    have h1 : (1 : ℚ) < (17 : ℚ) ^ (N.factorization 17 + 1) :=
      lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ N.factorization 17 + 1))
    dsimp only [corr]; push_cast; exact div_nonneg (by linarith) (by linarith)
  have h_corr5_nn : (0 : ℚ) ≤ corr 5 := by
    have h1 : (1 : ℚ) < (5 : ℚ) ^ (N.factorization 5 + 1) :=
      lt_of_lt_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ N.factorization 5 + 1))
    dsimp only [corr]; push_cast; exact div_nonneg (by linarith) (by linarith)
  have h_corr_all_le :
      ∏ p ∈ N.primeFactors, corr p ≤
        ((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * (((4913 : ℚ) / 4912) * ((69984 : ℚ) / 69983))) := by
    rw [h_corr_split, h_corr3_val]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul h_corr5_le
      (mul_le_mul h_corr17_le h_corrS_le h_corrS_nn (by norm_num))
      (mul_nonneg h_corr17_nn h_corrS_nn) (by norm_num)
  have h_euler_N :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((17 : ℚ) / 16) *
          ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have ha := Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S2
    have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
    have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
    rw [← ha] at hb
    rw [← hb] at hc
    dsimp only at hc
    simp only [Nat.cast_ofNat] at hc
    rw [← hc]
    ring
  have h_prod_le :
      ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((17 : ℚ) / 16) *
        ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
        (((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * (((4913 : ℚ) / 4912) * ((69984 : ℚ) / 69983)))) := by
    calc ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((17 : ℚ) / 16) *
            ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))
        = ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := h_euler_N.symm
      _ = (N : ℚ) / (N.totient : ℚ) := h_tot_eq.symm
      _ = abundancy_index N * ∏ p ∈ N.primeFactors, corr p := h_decomp
      _ ≤ _ := by
          have h_corr_nn_all : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors, corr p := by
            rw [h_corr_split, h_corr3_val]
            exact mul_nonneg (by norm_num) (mul_nonneg h_corr5_nn (mul_nonneg h_corr17_nn h_corrS_nn))
          exact mul_le_mul h_abund_le h_corr_all_le h_corr_nn_all (by norm_num)
  linarith

end WithFloorTable

set_option maxHeartbeats 600000 in
/-- Subcase 1a-i: every quasiperfect number divisible by `3`, `5`, and `17` with
    `25515 ≤ τ(N)` and `24 ≤ Ω(N)` satisfies `6407037016764874446602445636196628 ≤ N`
    (`> 6.4070 × 10^33`). Parameterized on `OmegaBoundsHyp` and `improvedPrimeFloorTable`. -/
theorem qpn_lower_bound_div_3_5_17_of_cert (h_bounds : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N) (h17 : 17 ∣ N)
    (h_tau : 25515 ≤ N.divisors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k)) :
    6407037016764874446602445636196628 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h17_mem : 17 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hN_ne⟩
  have h_omega : 7 ≤ N.primeFactors.card := by
    have h := qpn_hagis1982_omega_bound_of_cert h_bounds h_qpn
    simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h
    exact h
  have hT_sub : ([3, 5, 17] : List ℕ).toFinset ⊆ N.primeFactors := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact h3_mem
    · exact h5_mem
    · exact h17_mem
  have h_gt113 :=
    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 17]) (q_max := 113)
      (by decide) (by decide) (by decide) (by decide) hT_sub ceil_1ai_nat
  set S1 := N.primeFactors.erase 3
  set S2 := S1.erase 5
  set S := S2.erase 17
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h17_S2 : 17 ∈ S2 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
  have hS_card : W_1ai_list.toFinset.card ≤ S.card := by
    rw [W_1ai_card, Finset.card_erase_of_mem h17_S2, Finset.card_erase_of_mem h5_S1,
      Finset.card_erase_of_mem h3_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 114 ≤ p ∧ p ∉ ([] : List ℕ) := by
    intro p hp
    have h1 := Finset.mem_erase.mp hp
    have h2 := Finset.mem_erase.mp h1.2
    have h3' := Finset.mem_erase.mp h2.2
    have hnotT : p ∉ ([3, 5, 17] : List ℕ).toFinset := by simp [h1.1, h2.1, h3'.1]
    have hgt := h_gt113 p h3'.2 hnotT
    exact ⟨(Nat.mem_primeFactors.mp h3'.2).1, by omega, by simp⟩
  have h_v3_12_branch : 12 ≤ N.factorization 3 → 6407037016764874446602445636196628 ≤ N := by
    intro hv3_ge12
    have h_euler_S : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (160736 : ℚ) / 159375 := by
      have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
      have ha := Finset.mul_prod_erase S2 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S2
      have hb := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
      have hc := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
      rw [← ha] at hb; rw [← hb] at hc; dsimp only at hc; rw [← hc] at h_lt
      simp only [Nat.cast_ofNat] at h_lt; linarith
    have h_prod_le :
        ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 17) *
          ∏ p ∈ S, minPrimePower true p ≤ N := by
      calc ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 17) *
              ∏ p ∈ S, minPrimePower true p
          = (3 ^ 12) * (minPrimePower true 5 * (minPrimePower true 17 *
              ∏ p ∈ S, minPrimePower true p)) := by ring
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
            rw [Finset.mul_prod_erase S2 (minPrimePower true) h17_S2,
              Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
    exact upper_euler_bound_of_fixed (P₀ := 602) h_prod_le (by decide) (by decide)
      (by decide) (by decide) (by decide) W_1ai_nodup hS_card hS_prime h_euler_S
      W_1ai_winner_le small_1ai_upper cutoff_1ai_upper bound_1ai_v3_12_nat
  have h_v5_16_branch :
      N.factorization 3 = 4 → 16 ≤ N.factorization 5 → 6407037016764874446602445636196628 ≤ N := by
    intro hv3_4 hv5_ge16
    have h_euler_S := euler_S_1ai_v3_4 h_qpn h3 h3_mem h5_mem h17_mem hv3_4 h_omega hS_prime
    have h_prod_le :
        ((5 ^ 16) * minPrimePower true 3 * minPrimePower true 17) *
          ∏ p ∈ S, minPrimePower true p ≤ N := by
      have h3_e5 : 3 ∈ N.primeFactors.erase 5 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
      have h17_e53 : 17 ∈ (N.primeFactors.erase 5).erase 3 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
      have hS_eq : ((N.primeFactors.erase 5).erase 3).erase 17 = S := by
        ext p; simp [S, S2, S1]; tauto
      calc ((5 ^ 16) * minPrimePower true 3 * minPrimePower true 17) *
              ∏ p ∈ S, minPrimePower true p
          = (5 ^ 16) * (minPrimePower true 3 * (minPrimePower true 17 *
              ∏ p ∈ ((N.primeFactors.erase 5).erase 3).erase 17, minPrimePower true p)) := by
            rw [hS_eq]; ring
        _ = (5 ^ 16) * ∏ p ∈ N.primeFactors.erase 5, minPrimePower true p := by
            rw [Finset.mul_prod_erase ((N.primeFactors.erase 5).erase 3) (minPrimePower true) h17_e53,
              Finset.mul_prod_erase (N.primeFactors.erase 5) (minPrimePower true) h3_e5]
        _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h5_mem hv5_ge16
    exact upper_euler_bound_of_fixed (P₀ := 602) h_prod_le (by decide) (by decide)
      (by decide) (by decide) (by decide) W_1ai_nodup hS_card hS_prime h_euler_S
      W_1ai_winner_le small_1ai_upper cutoff_1ai_upper bound_1ai_v5_16_nat
  have h_split_q : ∀ q ∈ S, ∀ k : ℕ,
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * q ^ k *
        ∏ p ∈ S.erase q, minPrimePower true p =
      q ^ k * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p := by
    intro q hq_S k
    have h3_eq : 3 ∈ N.primeFactors.erase q := Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S).2).2).1.symm, h3_mem⟩
    have h5_eq : 5 ∈ (N.primeFactors.erase q).erase 3 := Finset.mem_erase.mpr
      ⟨by decide, Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hq_S).2).1.symm, h5_mem⟩⟩
    have h17_eq : 17 ∈ ((N.primeFactors.erase q).erase 3).erase 5 := Finset.mem_erase.mpr
      ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hq_S).1.symm, h17_mem⟩⟩⟩
    have hSq_eq : (((N.primeFactors.erase q).erase 3).erase 5).erase 17 = S.erase q := by
      ext p; simp [S, S2, S1]; tauto
    rw [← hSq_eq]
    calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * q ^ k *
            ∏ p ∈ (((N.primeFactors.erase q).erase 3).erase 5).erase 17, minPrimePower true p
        = q ^ k * (minPrimePower true 3 * (minPrimePower true 5 * (minPrimePower true 17 *
            ∏ p ∈ (((N.primeFactors.erase q).erase 3).erase 5).erase 17, minPrimePower true p))) := by
          ring
      _ = q ^ k * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p := by
          rw [Finset.mul_prod_erase (((N.primeFactors.erase q).erase 3).erase 5)
              (minPrimePower true) h17_eq,
            Finset.mul_prod_erase ((N.primeFactors.erase q).erase 3) (minPrimePower true) h5_eq,
            Finset.mul_prod_erase (N.primeFactors.erase q) (minPrimePower true) h3_eq]
  have h_om7_tau : S.card = 4 → 5 * 3 ^ (4 - 1) < ∏ p ∈ S, (N.factorization p + 1) →
      6407037016764874446602445636196628 ≤ N := by
    intro hS_card4 h_tau_S
    rcases exists_two_exp_ge_four_or_one_ge_six_of_prod_gt h_qpn (by decide) hS_card4 h_tau_S with
      ⟨q, hq_S, hq_ge6⟩ | ⟨q1, hq1_S, q2, hq2_S, hq12_ne, hq1_ge4, hq2_ge4⟩
    · have hq_pf : q ∈ N.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_S))
      have hq_114 : 114 ≤ q := (hS_prime q hq_S).2.1
      have hcard : W_1ai_3_list.toFinset.card ≤ (S.erase q).card := by
        rw [W_1ai_3_card, Finset.card_erase_of_mem hq_S, hS_card4]
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
          hcard (fun p hp => hS_prime p (Finset.mem_of_mem_erase hp)) W_1ai_3_le small_1ai_3
      calc 6407037016764874446602445636196628
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * 114 ^ 6 *
              ∏ p ∈ W_1ai_3_list.toFinset, minPrimePower true p := prod_1ai_exp6
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * q ^ 6 *
              ∏ p ∈ S.erase q, minPrimePower true p :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_114 6)) h_sub
        _ = q ^ 6 * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p := h_split_q q hq_S 6
        _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 hq_pf hq_ge6
    · have hq1_pf : q1 ∈ N.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq1_S))
      have hq2_pf : q2 ∈ N.primeFactors :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq2_S))
      have hq2_Sq1 : q2 ∈ S.erase q1 := Finset.mem_erase.mpr ⟨hq12_ne.symm, hq2_S⟩
      set Sq12 := (S.erase q1).erase q2
      have hcard : W_1ai_2_list.toFinset.card ≤ Sq12.card := by
        rw [W_1ai_2_card, Finset.card_erase_of_mem hq2_Sq1, Finset.card_erase_of_mem hq1_S, hS_card4]
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
          hcard (fun p hp => hS_prime p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
          W_1ai_2_le small_1ai_2
      have h_prod_le :
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * (q1 ^ 4 * q2 ^ 4) *
            ∏ p ∈ Sq12, minPrimePower true p ≤ N := by
        have h_fac : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
          (Nat.prod_factorization_pow_eq_self hN_ne).symm
        have h_split_all :
            3 ^ N.factorization 3 * (5 ^ N.factorization 5 * (17 ^ N.factorization 17 *
              (q1 ^ N.factorization q1 * (q2 ^ N.factorization q2 *
                ∏ p ∈ Sq12, p ^ N.factorization p)))) = N := by
          rw [Finset.mul_prod_erase (S.erase q1) (fun p => p ^ N.factorization p) hq2_Sq1,
            Finset.mul_prod_erase S (fun p => p ^ N.factorization p) hq1_S,
            Finset.mul_prod_erase S2 (fun p => p ^ N.factorization p) h17_S2,
            Finset.mul_prod_erase S1 (fun p => p ^ N.factorization p) h5_S1,
            Finset.mul_prod_erase N.primeFactors (fun p => p ^ N.factorization p) h3_mem, ← h_fac]
        have hrem_le : ∏ p ∈ Sq12, minPrimePower true p ≤ ∏ p ∈ Sq12, p ^ N.factorization p := by
          apply Finset.prod_le_prod'
          intro p hp
          have hp_pf : p ∈ N.primeFactors :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))))
          exact Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp_pf).1.pos
            (minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf)
        calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * (q1 ^ 4 * q2 ^ 4) *
                ∏ p ∈ Sq12, minPrimePower true p
            = minPrimePower true 3 * (minPrimePower true 5 * (minPrimePower true 17 *
                (q1 ^ 4 * (q2 ^ 4 * ∏ p ∈ Sq12, minPrimePower true p)))) := by
              simp only [mul_assoc]
          _ ≤ 3 ^ N.factorization 3 * (5 ^ N.factorization 5 * (17 ^ N.factorization 17 *
                (q1 ^ N.factorization q1 * (q2 ^ N.factorization q2 *
                  ∏ p ∈ Sq12, p ^ N.factorization p)))) :=
              Nat.mul_le_mul
                (Nat.pow_le_pow_right (by decide) (minPrimeExp_le_factorization h_qpn true (fun _ => h3) h3_mem))
                (Nat.mul_le_mul
                  (Nat.pow_le_pow_right (by decide) (minPrimeExp_le_factorization h_qpn true (fun _ => h3) h5_mem))
                  (Nat.mul_le_mul
                    (Nat.pow_le_pow_right (by decide) (minPrimeExp_le_factorization h_qpn true (fun _ => h3) h17_mem))
                    (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq1_pf).1.pos hq1_ge4)
                      (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hq2_pf).1.pos hq2_ge4) hrem_le))))
          _ = N := h_split_all
      calc 6407037016764874446602445636196628
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * (114 ^ 4 * 114 ^ 4) *
              ∏ p ∈ W_1ai_2_list.toFinset, minPrimePower true p := prod_1ai_two_exp4
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * (q1 ^ 4 * q2 ^ 4) *
              ∏ p ∈ Sq12, minPrimePower true p :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _
              (Nat.mul_le_mul (Nat.pow_le_pow_left (hS_prime q1 hq1_S).2.1 4)
                (Nat.pow_le_pow_left (hS_prime q2 hq2_S).2.1 4))) h_sub
        _ ≤ N := h_prod_le
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · by_cases hv5_6 : N.factorization 5 = 6
    · by_cases hv17_6 : 6 ≤ N.factorization 17
      · have h_euler_S := euler_S_1ai_v3_4 h_qpn h3 h3_mem h5_mem h17_mem hv3_4 h_omega hS_prime
        have h_prod_le :
            ((17 ^ 6) * minPrimePower true 3 * minPrimePower true 5) *
              ∏ p ∈ S, minPrimePower true p ≤ N := by
          have h3_e17 : 3 ∈ N.primeFactors.erase 17 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
          have h5_e173 : 5 ∈ (N.primeFactors.erase 17).erase 3 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h5_mem⟩⟩
          have hS_eq : ((N.primeFactors.erase 17).erase 3).erase 5 = S := by
            ext p; simp only [S, S2, S1, Finset.mem_erase]; tauto
          calc ((17 ^ 6) * minPrimePower true 3 * minPrimePower true 5) *
                  ∏ p ∈ S, minPrimePower true p
              = (17 ^ 6) * (minPrimePower true 3 * (minPrimePower true 5 *
                  ∏ p ∈ ((N.primeFactors.erase 17).erase 3).erase 5, minPrimePower true p)) := by
                rw [hS_eq]; simp only [mul_assoc]
            _ = (17 ^ 6) * ∏ p ∈ N.primeFactors.erase 17, minPrimePower true p := by
                rw [Finset.mul_prod_erase ((N.primeFactors.erase 17).erase 3) (minPrimePower true) h5_e173,
                  Finset.mul_prod_erase (N.primeFactors.erase 17) (minPrimePower true) h3_e17]
            _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h17_mem hv17_6
        exact upper_euler_bound_of_fixed (P₀ := 602) h_prod_le (by decide) (by decide)
          (by decide) (by decide) (by decide) W_1ai_nodup hS_card hS_prime h_euler_S
          W_1ai_winner_le small_1ai_upper cutoff_1ai_upper bound_1ai_v17_6_nat
      · have hv17_ge2 := qpn_factorization_ge_two h_qpn h17_mem
        obtain ⟨k17, hk17⟩ := qpn_factorization_even h_qpn 17
        have hv17_cases : N.factorization 17 = 2 ∨ N.factorization 17 = 4 := by omega
        by_cases hom8 : 8 ≤ N.primeFactors.card
        · rcases hv17_cases with hv17_2 | hv17_4
          · by_cases hom9 : 9 ≤ N.primeFactors.card
            · have hS_card6 : 6 ≤ S.card := by
                rw [Finset.card_erase_of_mem h17_S2, Finset.card_erase_of_mem h5_S1,
                  Finset.card_erase_of_mem h3_mem]; omega
              obtain ⟨q, hq_S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
              have hq_pf : q ∈ N.primeFactors :=
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_S))
              have hcard : W_1ai_om8_list.toFinset.card ≤ (S.erase q).card := by
                rw [W_1ai_om8_card, Finset.card_erase_of_mem hq_S]; omega
              have hS_prime' : ∀ p ∈ S.erase q, p.Prime ∧ 114 ≤ p ∧ p ∉ ([377] : List ℕ) := fun p hp =>
                let ⟨hpr, h114, _⟩ := hS_prime p (Finset.mem_of_mem_erase hp)
                ⟨hpr, h114, by simp only [List.mem_singleton]; rintro rfl; exact absurd hpr (by decide)⟩
              have h_sub := prod_minPrimePower_ge_of_cutoff_excl (P₀ := 384) (by decide) (by decide)
                (by decide) hcard hS_prime' W_1ai_om8_le small_1ai_om8
              calc 6407037016764874446602445636196628
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * 114 ^ 2 *
                      ∏ p ∈ W_1ai_om8_list.toFinset, minPrimePower true p := prod_1ai_om9
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * q ^ 2 *
                      ∏ p ∈ S.erase q, minPrimePower true p :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hS_prime q hq_S).2.1 2)) h_sub
                _ = q ^ 2 * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p := h_split_q q hq_S 2
                _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 hq_pf (qpn_factorization_ge_two h_qpn hq_pf)
            · have hS_card5 : S.card = 5 := by
                rw [Finset.card_erase_of_mem h17_S2, Finset.card_erase_of_mem h5_S1,
                  Finset.card_erase_of_mem h3_mem]; omega
              have h_sum_gt : 2 * 5 < ∑ p ∈ S, N.factorization p := by
                have h_sum_eq :
                    N.factorization.sum (fun _ k => k) =
                      N.factorization 3 + (N.factorization 5 + (N.factorization 17 +
                        ∑ p ∈ S, N.factorization p)) := by
                  rw [Finsupp.sum, Nat.support_factorization,
                    ← Finset.add_sum_erase N.primeFactors N.factorization h3_mem,
                    ← Finset.add_sum_erase S1 N.factorization h5_S1,
                    ← Finset.add_sum_erase S2 N.factorization h17_S2]
                omega
              obtain ⟨q, hq_S, hq_ge4⟩ :=
                exists_exp_ge_four_of_sum_gt_two_mul h_qpn hS_card5 h_sum_gt
              have hq_pf : q ∈ N.primeFactors :=
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq_S))
              have hcard : W_1ai_4_list.toFinset.card ≤ (S.erase q).card := by
                rw [W_1ai_4_card, Finset.card_erase_of_mem hq_S, hS_card5]
              have h_sub := prod_minPrimePower_ge_of_cutoff_excl (P₀ := 354) (by decide) (by decide)
                (by decide) hcard (fun p hp => hS_prime p (Finset.mem_of_mem_erase hp))
                W_1ai_4_le small_1ai_4
              calc 6407037016764874446602445636196628
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * 114 ^ 4 *
                      ∏ p ∈ W_1ai_4_list.toFinset, minPrimePower true p := prod_1ai_om8_bump
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * q ^ 4 *
                      ∏ p ∈ S.erase q, minPrimePower true p :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hS_prime q hq_S).2.1 4)) h_sub
                _ = q ^ 4 * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p := h_split_q q hq_S 4
                _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 hq_pf hq_ge4
          · have hcard : W_1ai_om8_list.toFinset.card ≤ S.card := by
              rw [W_1ai_om8_card, Finset.card_erase_of_mem h17_S2, Finset.card_erase_of_mem h5_S1,
                Finset.card_erase_of_mem h3_mem]; omega
            have hS_prime' : ∀ p ∈ S, p.Prime ∧ 114 ≤ p ∧ p ∉ ([377] : List ℕ) := fun p hp =>
              let ⟨hpr, h114, _⟩ := hS_prime p hp
              ⟨hpr, h114, by simp only [List.mem_singleton]; rintro rfl; exact absurd hpr (by decide)⟩
            have h_sub := prod_minPrimePower_ge_of_cutoff_excl (P₀ := 384) (by decide) (by decide)
              (by decide) hcard hS_prime' W_1ai_om8_le small_1ai_om8
            have h3_e17 : 3 ∈ N.primeFactors.erase 17 := Finset.mem_erase.mpr ⟨by decide, h3_mem⟩
            have h5_e173 : 5 ∈ (N.primeFactors.erase 17).erase 3 :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h5_mem⟩⟩
            have hS_eq : ((N.primeFactors.erase 17).erase 3).erase 5 = S := by
              ext p; simp only [S, S2, S1, Finset.mem_erase]; tauto
            calc 6407037016764874446602445636196628
                ≤ (17 ^ 4) * minPrimePower true 3 * minPrimePower true 5 *
                    ∏ p ∈ W_1ai_om8_list.toFinset, minPrimePower true p := prod_1ai_v17_4_om8
              _ ≤ (17 ^ 4) * minPrimePower true 3 * minPrimePower true 5 *
                    ∏ p ∈ S, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
              _ = (17 ^ 4) * ∏ p ∈ N.primeFactors.erase 17, minPrimePower true p := by
                  rw [← hS_eq]; simp only [mul_assoc]
                  rw [Finset.mul_prod_erase ((N.primeFactors.erase 17).erase 3) (minPrimePower true) h5_e173,
                    Finset.mul_prod_erase (N.primeFactors.erase 17) (minPrimePower true) h3_e17]
              _ ≤ N := prod_minPrimePower_le_with_prime h_qpn h3 h17_mem (by omega)
        · have hS_card4 : S.card = 4 := by
            rw [Finset.card_erase_of_mem h17_S2, Finset.card_erase_of_mem h5_S1,
              Finset.card_erase_of_mem h3_mem]; omega
          have h_tau_S : 5 * 3 ^ (4 - 1) < ∏ p ∈ S, (N.factorization p + 1) := by
            have h_tau_eq := card_divisors_eq_prod_primeFactors hN_ne
            have h_split_tau :
                (N.factorization 3 + 1) * ((N.factorization 5 + 1) * ((N.factorization 17 + 1) *
                  ∏ p ∈ S, (N.factorization p + 1))) =
                ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
              rw [Finset.mul_prod_erase S2 (fun p => N.factorization p + 1) h17_S2,
                Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
                Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem]
            rw [h_tau_eq, ← h_split_tau, hv3_4, hv5_6] at h_tau
            rcases hv17_cases with h17v | h17v <;> rw [h17v] at h_tau <;> omega
          exact h_om7_tau hS_card4 h_tau_S
    · exact h_v5_16_branch hv3_4 (val_5_ne_6_imp_ge_16 h_qpn h5_mem hv5_6)
  · exact h_v3_12_branch hv3_ge12

/-! #### Subcase 1a-ii: `3 ∣ N`, `5 ∣ N`, `17 ∤ N`, `23 ∣ N` (`N ≥ 1120715823281223115632126515625`) -/

section WithFloorTable
set_option linter.unusedSectionVars false
variable [FloorTableValid]

def W_1aii_list : List ℕ := [89, 167, 239, 311]

lemma W_1aii_nodup : W_1aii_list.Nodup := by decide

lemma W_1aii_card : W_1aii_list.toFinset.card = 4 := by decide

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
