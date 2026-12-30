import Quasiperfect.AnalyticalLowerBound.Part02

/-!
# Analytical Lower Bound — Part 3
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

/-- Tight `v_3(N) = 4` upper Euler ceiling for `3 ∣ N, 5 ∣ N, ω(N) = 7` when every remaining
    prime factor `p ∈ (N.primeFactors.erase 3).erase 5` satisfies `19 ≤ p` and `p ≠ 23`:
    `∏ p ∈ N.primeFactors.erase 3, p / (p - 1) ≤ 669443 / 500000` (`= 1.338886`, matching the
    exact `1.3388855645` ceiling from `totient_ratio_decomp`, `σ(3^4)/3^4 = 121/81`, `v_5(N) ≥ 6`,
    and `improvedPrimeFloorTable` floors for primes `≥ 41`). -/
lemma abundancy_v3_eq_4_euler_upper {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv3 : N.factorization 3 = 4) (h_omega : N.primeFactors.card = 7)
    (hS_prime : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (669443 : ℚ) / 500000 := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_tot_eq : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have hT_pos : (0 : ℚ) < (N.totient : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
    have hT_ne : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
    have h_id := Nat.totient_mul_prod_primeFactors N
    have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
        ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_ge : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
      rw [Nat.cast_sub hp_ge, Nat.cast_one]
    have h_id_q : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
        (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
      have h_cast : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
          (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
      rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at h_cast
      exact h_cast
    have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      linarith
    rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne h_prod_pred_ne]
    linarith [h_id_q]
  have h_abund_le : abundancy_index N ≤ (2 : ℚ) + 1 / (23520996524025 : ℚ) := by
    have hN_ge : (23520996524025 : ℚ) ≤ (N : ℚ) := by
      have h_odd : Odd N := (qpn_is_odd_square h_qpn).1
      have h_ge3 : ∀ p ∈ N.primeFactors, 3 ≤ p := fun p hp => by
        have ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
        have h2 : p ≠ 2 := fun h => by
          subst h; rcases h_odd with ⟨m, hm⟩; rcases hp_dvd with ⟨q, hq⟩; omega
        have := hp_prime.two_le; omega
      have hN_nat : 23520996524025 ≤ N :=
        le_trans (by decide : 23520996524025 ≤ ([3, 5, 7, 11, 13, 17, 19].map (· ^ 2)).prod)
          (qpn_prod_sq_ge_of_prime_chain h_qpn [3, 5, 7, 11, 13, 17, 19]
            (by decide) (by simpa using (by omega : 7 ≤ N.primeFactors.card)) h_ge3)
      exact_mod_cast hN_nat
    have h_inv_le : (1 : ℚ) / (N : ℚ) ≤ 1 / (23520996524025 : ℚ) :=
      one_div_le_one_div_of_le (by norm_num) hN_ge
    rw [qpn_abundancy_target h_qpn]
    linarith
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hS_card : S.card = 5 := by
    rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega]
  let corr : ℕ → ℚ := fun p =>
    (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)
  have h_corr_split :
      ∏ p ∈ N.primeFactors, corr p = corr 3 * (corr 5 * ∏ p ∈ S, corr p) := by
    rw [Finset.mul_prod_erase S1 corr h5_S1, Finset.mul_prod_erase N.primeFactors corr h3_mem]
  have h_corr3_val : corr 3 = (243 : ℚ) / 242 := by
    simp only [corr, hv3]
    norm_num
  have h_corr5_le : corr 5 ≤ (78125 : ℚ) / 78124 := by
    have hv5 : 6 ≤ N.factorization 5 := val_ge_6_of_mod8_5 h_qpn h5_mem (by decide)
    have hpow : 78125 ≤ 5 ^ (N.factorization 5 + 1) := by
      calc 78125 = 5 ^ 7 := by decide
        _ ≤ 5 ^ (N.factorization 5 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := frac_div_pred_antitone (a := 78125) (b := 5 ^ (N.factorization 5 + 1))
      (by decide) hpow
    have hle' : corr 5 ≤ (78125 : ℚ) / ((78125 : ℚ) - 1) := by
      simpa [corr, Nat.cast_pow, Nat.cast_ofNat] using hle
    linarith
  -- Bound ∏ p ∈ S, corr p by the 5-prime winner set W5 = [41, 71, 89, 167, 239]
  set W5 := W_corr_v3_4_list.toFinset
  have hW5_card : W5.card = 5 := by decide
  let c3 : ℕ → ℚ := fun p => ((p ^ 3 : ℕ) : ℚ) / (((p ^ 3 : ℕ) : ℚ) - 1)
  have h_corr_le_c3 : ∀ p ∈ S, corr p ≤ c3 p := by
    intro p hp
    have hp_pf : p ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
    have ⟨hp_pr, _, _⟩ := hS_prime p hp
    have hv_ge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp_pf
    have hpow : p ^ 3 ≤ p ^ (N.factorization p + 1) :=
      Nat.pow_le_pow_right hp_pr.one_le (by omega)
    have hp3_ge2 : 2 ≤ p ^ 3 := by
      have hp2 := hp_pr.two_le
      calc 2 ≤ 2 ^ 3 := by decide
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hp2 3
    have hle := frac_div_pred_antitone hp3_ge2 hpow
    simpa [corr, c3, Nat.cast_pow] using hle
  have h_corr_out_le : ∀ p ∈ S \ W5, corr p ≤ c3 239 := by
    intro p hp
    have ⟨hpS, hpnotW⟩ := Finset.mem_sdiff.mp hp
    have hp_pf : p ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hpS).2).2
    have ⟨hp_pr, h19, hne23⟩ := hS_prime p hpS
    have hmin_le : minPrimePower true p * p ≤ p ^ (N.factorization p + 1) := by
      have hexp := minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf
      unfold minPrimePower
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right hp_pr.one_le (Nat.add_le_add_right hexp 1)
    have h239_le : 239 ^ 3 ≤ p ^ (N.factorization p + 1) := by
      by_cases hlt : p < 240
      · have hnotL : p ∉ W_corr_v3_4_list := fun h => hpnotW (List.mem_toFinset.mpr h)
        have hchk := checkCorrBelow_sound W_corr_v3_4_list 240 corr_below_240 p hlt
          (primeCandSharp_of_prime hp_pr (by omega)) h19 hne23 hnotL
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
  have h_c3_nn : ∀ p ∈ W5, (0 : ℚ) ≤ c3 p := by
    intro p hp
    have hge : ∀ x ∈ W_corr_v3_4_list.toFinset, 2 ≤ x ^ 3 := by decide
    have h2 : (2 : ℚ) ≤ ((p ^ 3 : ℕ) : ℚ) := by exact_mod_cast hge p hp
    exact div_nonneg (by linarith) (by linarith)
  have hcard_eq_diff : (S \ W5).card = (W5 \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff S W5
    have h2 := Finset.card_inter_add_card_sdiff W5 S
    rw [Finset.inter_comm] at h2
    omega
  have h_prod_S_le_W5 : ∏ p ∈ S, corr p ≤ ∏ p ∈ W5, c3 p := by
    rw [← Finset.prod_inter_mul_prod_diff S W5 corr,
      ← Finset.prod_inter_mul_prod_diff W5 S c3, Finset.inter_comm W5 S]
    have h_inter_le : ∏ p ∈ S ∩ W5, corr p ≤ ∏ p ∈ S ∩ W5, c3 p := by
      apply Finset.prod_le_prod
      · intro p hp; exact h_corr_nn p (Finset.mem_inter.mp hp).1
      · intro p hp; exact h_corr_le_c3 p (Finset.mem_inter.mp hp).1
    have h_diff_le : ∏ p ∈ S \ W5, corr p ≤ ∏ p ∈ W5 \ S, c3 p := by
      calc ∏ p ∈ S \ W5, corr p
          ≤ ∏ _p ∈ S \ W5, c3 239 := by
            apply Finset.prod_le_prod
            · intro p hp; exact h_corr_nn p (Finset.mem_sdiff.mp hp).1
            · intro p hp; exact h_corr_out_le p hp
        _ = (c3 239) ^ (S \ W5).card := Finset.prod_const _
        _ = (c3 239) ^ (W5 \ S).card := by rw [hcard_eq_diff]
        _ = ∏ _p ∈ W5 \ S, c3 239 := (Finset.prod_const _).symm
        _ ≤ ∏ p ∈ W5 \ S, c3 p := by
            apply Finset.prod_le_prod
            · intro _ _; exact h_c3_nn 239 (by decide)
            · intro p hp
              have hpW : p ∈ W_corr_v3_4_list.toFinset := (Finset.mem_sdiff.mp hp).1
              have hbounds : ∀ x ∈ W_corr_v3_4_list.toFinset, 2 ≤ x ^ 3 ∧ x ^ 3 ≤ 239 ^ 3 := by
                decide
              exact frac_div_pred_antitone (hbounds p hpW).1 (hbounds p hpW).2
    have h_inter_nn : (0 : ℚ) ≤ ∏ p ∈ S ∩ W5, c3 p :=
      Finset.prod_nonneg (fun p hp => h_c3_nn p (Finset.mem_inter.mp hp).2)
    have h_diff_nn : (0 : ℚ) ≤ ∏ p ∈ S \ W5, corr p :=
      Finset.prod_nonneg (fun p hp => h_corr_nn p (Finset.mem_sdiff.mp hp).1)
    exact mul_le_mul h_inter_le h_diff_le h_diff_nn h_inter_nn
  have h_W5_val :
      ∏ p ∈ W5, c3 p =
        c3 41 * (c3 71 * (c3 89 * (c3 167 * c3 239))) := by
    have h_nodup : W_corr_v3_4_list.Nodup := by decide
    rw [List.prod_toFinset c3 h_nodup]
    simp [W_corr_v3_4_list]
  have h_corrS_nn : (0 : ℚ) ≤ ∏ p ∈ S, corr p := Finset.prod_nonneg h_corr_nn
  have h_corr5_nn : (0 : ℚ) ≤ corr 5 := by
    have hpow_gt1 : (1 : ℚ) < (5 : ℚ) ^ (N.factorization 5 + 1) := by
      calc (1 : ℚ) < (5 : ℚ) := by norm_num
        _ = (5 : ℚ) ^ 1 := (pow_one _).symm
        _ ≤ (5 : ℚ) ^ (N.factorization 5 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    dsimp only [corr]
    push_cast
    exact div_nonneg (by linarith) (by linarith)
  have h_corr_all_le :
      ∏ p ∈ N.primeFactors, corr p ≤
        ((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * ∏ p ∈ W5, c3 p) := by
    rw [h_corr_split, h_corr3_val]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul h_corr5_le h_prod_S_le_W5 h_corrS_nn (by norm_num)
  have h_euler_split :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / ((3 : ℚ) - 1)) *
          ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem).symm
  have h_prod_le :
      ((3 : ℚ) / ((3 : ℚ) - 1)) *
        ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
        (((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * ∏ p ∈ W5, c3 p)) := by
    calc ((3 : ℚ) / ((3 : ℚ) - 1)) *
            ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1))
        = ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := h_euler_split.symm
      _ = (N : ℚ) / (N.totient : ℚ) := h_tot_eq.symm
      _ = abundancy_index N * ∏ p ∈ N.primeFactors, corr p := h_decomp
      _ ≤ ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
            (((243 : ℚ) / 242) * (((78125 : ℚ) / 78124) * ∏ p ∈ W5, c3 p)) := by
          have h_corr_nn_all : (0 : ℚ) ≤ ∏ p ∈ N.primeFactors, corr p := by
            rw [h_corr_split, h_corr3_val]
            exact mul_nonneg (by norm_num) (mul_nonneg h_corr5_nn h_corrS_nn)
          exact mul_le_mul h_abund_le h_corr_all_le h_corr_nn_all (by norm_num)
  rw [h_W5_val] at h_prod_le
  have h_num :
      ((2 : ℚ) + 1 / (23520996524025 : ℚ)) *
        (((243 : ℚ) / 242) *
          (((78125 : ℚ) / 78124) * (c3 41 * (c3 71 * (c3 89 * (c3 167 * c3 239)))))) ≤
      ((3 : ℚ) / ((3 : ℚ) - 1)) * ((669443 : ℚ) / 500000) := by
    simp only [c3]
    norm_num
  linarith

omit [FloorTableValid] in

/-- Helper converting a `List`-product inequality into a `Finset`-product inequality
    for duplicate-free lists. -/
lemma prod_toFinset_eq_list_map {α : Type*} [CommMonoid α] {W : List ℕ}
    (h_nodup : W.Nodup) (f : ℕ → α) :
    ∏ p ∈ W.toFinset, f p = (W.map f).prod := by
  rw [List.prod_toFinset f h_nodup]

omit [FloorTableValid] in

/-- Helper certifying `2 < ∏ p ∈ U.toFinset, p / (p - 1)` from a pure-kernel `Nat` check. -/
lemma euler_prod_gt_two_of_nat {U : List ℕ} (h_nodup : U.Nodup)
    (h_ge2 : ∀ p ∈ U, 2 ≤ p)
    (h_nat : 2 * (U.map (fun p => p - 1)).prod < U.prod) :
    (2 : ℚ) < ∏ p ∈ U.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hden_pos : (0 : ℚ) < ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h_ge2 p (List.mem_toFinset.mp hp)
    linarith
  have hcast_den :
      (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) = ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    rw [← prod_toFinset_eq_list_map h_nodup (fun p : ℕ => p - 1), Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := h_ge2 p (List.mem_toFinset.mp hp); omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hcast_num : (U.prod : ℚ) = ∏ p ∈ U.toFinset, (p : ℚ) := by
    have hmap : (U.map id).prod = U.prod := by simp
    rw [← hmap, ← prod_toFinset_eq_list_map h_nodup id, Nat.cast_prod]
    rfl
  rw [Finset.prod_div_distrib, lt_div_iff₀ hden_pos]
  have hq : (2 : ℚ) * (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) < ((U.prod : ℕ) : ℚ) := by
    exact_mod_cast h_nat
  simpa [hcast_den, hcast_num] using hq

/-- Helper certifying `(num : ℚ) / den ≤ ∏ p ∈ U.toFinset, p / (p - 1)` from a `Nat` check. -/
lemma euler_prod_toFinset_ge_of_nat {U : List ℕ} (h_nodup : U.Nodup)
    (h_ge2 : ∀ p ∈ U, 2 ≤ p) {num den : ℕ} (hden : 0 < den)
    (h_nat : num * (U.map (fun p => p - 1)).prod ≤ den * U.prod) :
    ((num : ℚ) / (den : ℚ)) ≤ ∏ p ∈ U.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hden_pos : (0 : ℚ) < ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h_ge2 p (List.mem_toFinset.mp hp)
    linarith
  have hcast_den :
      (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) = ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    rw [← prod_toFinset_eq_list_map h_nodup (fun p : ℕ => p - 1), Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := h_ge2 p (List.mem_toFinset.mp hp); omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hcast_num : (U.prod : ℚ) = ∏ p ∈ U.toFinset, (p : ℚ) := by
    have hmap : (U.map id).prod = U.prod := by simp
    rw [← hmap, ← prod_toFinset_eq_list_map h_nodup id, Nat.cast_prod]
    rfl
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  rw [Finset.prod_div_distrib, div_le_div_iff₀ hden_q hden_pos]
  have hq : (num : ℚ) * (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) ≤
      (den : ℚ) * ((U.prod : ℕ) : ℚ) := by
    exact_mod_cast h_nat
  simpa [hcast_den, hcast_num, mul_comm] using hq

/-- Helper certifying `∏ p ∈ U.toFinset, p / (p - 1) < 2` from a pure-kernel `Nat` check. -/
lemma euler_prod_toFinset_lt_two_of_nat {U : List ℕ} (h_nodup : U.Nodup)
    (h_ge2 : ∀ p ∈ U, 2 ≤ p)
    (h_nat : U.prod < 2 * (U.map (fun p => p - 1)).prod) :
    ∏ p ∈ U.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < (2 : ℚ) := by
  have hden_pos : (0 : ℚ) < ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h_ge2 p (List.mem_toFinset.mp hp)
    linarith
  have hcast_den :
      (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) = ∏ p ∈ U.toFinset, ((p : ℚ) - 1) := by
    rw [← prod_toFinset_eq_list_map h_nodup (fun p : ℕ => p - 1), Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp1 : 1 ≤ p := by have := h_ge2 p (List.mem_toFinset.mp hp); omega
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hcast_num : (U.prod : ℚ) = ∏ p ∈ U.toFinset, (p : ℚ) := by
    have hmap : (U.map id).prod = U.prod := by simp
    rw [← hmap, ← prod_toFinset_eq_list_map h_nodup id, Nat.cast_prod]
    rfl
  rw [Finset.prod_div_distrib, div_lt_iff₀ hden_pos]
  have hq : ((U.prod : ℕ) : ℚ) < (2 : ℚ) * (((U.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) := by
    exact_mod_cast h_nat
  simpa [hcast_den, hcast_num] using hq

/-! ### Reusable Layer 2 Euler-Ceiling Exclusion Lemmas (`3 ∣ N`) -/

/-- No quasiperfect number `N` with `3 ∣ N` can contain a finite prime-factor prefix
    `T ⊆ N.primeFactors` whose Euler product meets or exceeds the proven Layer 2 Euler ceiling
    `EULER_CEILING_DIV_3_NUM / EULER_CEILING_DIV_3_DEN` (`20092 / 10000`). -/
lemma not_subset_primeFactors_of_euler_ceiling_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) {T : Finset ℕ} (hT_sub : T ⊆ N.primeFactors)
    (h_ceil :
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤
        ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1))) :
    False := by
  have hN_gt1 : N > 1 := by
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3
    omega
  have h_le := prefix_euler_prod_le_totient_ratio hN_gt1 hT_sub
  have h_lt := qpn_totient_bound_div_3 h_qpn h3
  linarith

/-- If a prime-factor prefix `T ⊆ N.primeFactors` together with a candidate `p` violates
    the `3 ∣ N` Euler ceiling, then `p ∉ N.primeFactors`. -/
lemma not_mem_primeFactors_of_euler_ceiling_div_3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) {T : Finset ℕ} (hT_sub : T ⊆ N.primeFactors)
    (h_ceil :
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤
        ∏ q ∈ insert p T, ((q : ℚ) / ((q : ℚ) - 1))) :
    p ∉ N.primeFactors := by
  intro hp
  exact not_subset_primeFactors_of_euler_ceiling_div_3 h_qpn h3
    (Finset.insert_subset_iff.mpr ⟨hp, hT_sub⟩) h_ceil

/-- Monotone Euler-ceiling exclusion: if a duplicate-free prefix `T` (`T.toFinset ⊆ N.primeFactors`)
    extended by `q_max ∉ T` already meets or exceeds the `3 ∣ N` Euler ceiling, then every
    additional prime factor `p ∈ N.primeFactors` outside `T` must satisfy `q_max < p`. -/
lemma prime_gt_of_euler_ceiling_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    {T : List ℕ} {q_max : ℕ}
    (hT_nodup : T.Nodup) (hT_ge2 : ∀ r ∈ T, 2 ≤ r)
    (hq_ge2 : 2 ≤ q_max) (hq_not : q_max ∉ T)
    (hT_sub : T.toFinset ⊆ N.primeFactors)
    (h_nat :
      UALBF.Manifest.EULER_CEILING_DIV_3_NUM * ((q_max :: T).map (fun r => r - 1)).prod ≤
        UALBF.Manifest.EULER_CEILING_DIV_3_DEN * (q_max :: T).prod) :
    ∀ p ∈ N.primeFactors, p ∉ T.toFinset → q_max < p := by
  intro p hp hpT
  by_contra hle
  have hp_le : p ≤ q_max := Nat.le_of_not_lt hle
  have hp_ge2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
  have hfac_le :
      ((q_max : ℚ) / ((q_max : ℚ) - 1)) ≤ ((p : ℚ) / ((p : ℚ) - 1)) :=
    euler_factor_le_of_le hp_ge2 hp_le
  have hT_nonneg : (0 : ℚ) ≤ ∏ r ∈ T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro r hr
    have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hT_ge2 r (List.mem_toFinset.mp hr)
    exact div_nonneg (by linarith) (by linarith)
  have hq_not_fin : q_max ∉ T.toFinset := fun h => hq_not (List.mem_toFinset.mp h)
  have h_nodup_cons : (q_max :: T).Nodup := List.nodup_cons.mpr ⟨hq_not, hT_nodup⟩
  have h_ge2_cons : ∀ r ∈ q_max :: T, 2 ≤ r := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hmem
    · exact hq_ge2
    · exact hT_ge2 r hmem
  have h_ceil_qmax :
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤
        ∏ r ∈ (q_max :: T).toFinset, ((r : ℚ) / ((r : ℚ) - 1)) :=
    euler_prod_toFinset_ge_of_nat h_nodup_cons h_ge2_cons (by decide) h_nat
  have h_qmax_split :
      ∏ r ∈ (q_max :: T).toFinset, ((r : ℚ) / ((r : ℚ) - 1)) =
        ((q_max : ℚ) / ((q_max : ℚ) - 1)) * ∏ r ∈ T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) := by
    rw [List.toFinset_cons, Finset.prod_insert hq_not_fin]
  have h_p_split :
      ∏ r ∈ insert p T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) =
        ((p : ℚ) / ((p : ℚ) - 1)) * ∏ r ∈ T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) :=
    Finset.prod_insert hpT
  have h_ceil_p :
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) ≤
        ∏ r ∈ insert p T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) := by
    calc ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
            (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ))
        ≤ ∏ r ∈ (q_max :: T).toFinset, ((r : ℚ) / ((r : ℚ) - 1)) := h_ceil_qmax
      _ = ((q_max : ℚ) / ((q_max : ℚ) - 1)) * ∏ r ∈ T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) :=
          h_qmax_split
      _ ≤ ((p : ℚ) / ((p : ℚ) - 1)) * ∏ r ∈ T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right hfac_le hT_nonneg
      _ = ∏ r ∈ insert p T.toFinset, ((r : ℚ) / ((r : ℚ) - 1)) := h_p_split.symm
  exact not_mem_primeFactors_of_euler_ceiling_div_3 h_qpn h3 hT_sub h_ceil_p hp

/-- Exact Euler-product upper bound for any quasiperfect number `N` with `3 ∣ N`:
    `∏ p ∈ N.primeFactors, p / (p - 1) < EULER_CEILING_DIV_3_NUM / EULER_CEILING_DIV_3_DEN = 5023 / 2500`. -/
lemma euler_prod_lt_ceil_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) < (5023 : ℚ) / 2500 := by
  have hT_pos : (0 : ℚ) < (N.totient : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
  have hT_ne : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
  have h_id := Nat.totient_mul_prod_primeFactors N
  have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro p hp
    have hp_ge : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
    rw [Nat.cast_sub hp_ge, Nat.cast_one]
  have h_id_q : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
      (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
    have h_cast : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
        (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
    rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at h_cast
    exact h_cast
  have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    linarith
  have h_tot_eq : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne h_prod_pred_ne]
    linarith [h_id_q]
  have h_lt := qpn_totient_bound_div_3 h_qpn h3
  rw [h_tot_eq] at h_lt
  have hden : (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by decide)
  have h_eq : (UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
      (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) = (5023 : ℚ) / 2500 := by
    rw [div_eq_div_iff hden (by norm_num)]
    have h_nat : UALBF.Manifest.EULER_CEILING_DIV_3_NUM * 2500 =
        5023 * UALBF.Manifest.EULER_CEILING_DIV_3_DEN := by decide
    have h_cast := congrArg (fun n : ℕ => (n : ℚ)) h_nat
    push_cast at h_cast
    exact h_cast
  rwa [h_eq] at h_lt

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
