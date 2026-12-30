import Quasiperfect.AnalyticalLowerBound.Part01

/-!
# Analytical Lower Bound — Part 2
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

lemma checkLagrangianBelowExcl_sound (div3 : Bool) (p_min a M : ℕ) (W excl : List ℕ) :
    ∀ bound : ℕ, checkLagrangianBelowExcl div3 p_min a M W excl bound = true →
      ∀ p < bound, primeCandSharp p = true → p_min ≤ p → p ∉ W → p ∉ excl →
        M * p ^ a ≤ minPrimePower div3 p * (p - 1) ^ a
  | 0, _, p, hp, _, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW, hnotExcl => by
    unfold checkLagrangianBelowExcl at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkLagrangianBelowExcl_sound div3 p_min a M W excl n hcheck.2 p hlt hcand hpmin
        hnotW hnotExcl
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW, hnotExcl] at h1
      exact h1

/-- Cutoff lemma for the lower-Euler Lagrangian weight with an explicit list `excl` of
    primes known to be absent from `S`. -/
lemma lagrangian_ge_of_cutoff_excl {WList excl : List ℕ} {div3 : Bool}
    {p_min a M P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hP₀_ge2 : 2 ≤ P₀)
    (h_cut : M * P₀ ^ a ≤ P₀ ^ 2 * (P₀ - 1) ^ a)
    (h_small : checkLagrangianBelowExcl div3 p_min a M WList excl P₀ = true)
    {p : ℕ} (hp_prime : p.Prime) (hp_min : p_min ≤ p)
    (hp_not_excl : p ∉ excl) (hpW : p ∉ WList.toFinset) :
    (M : ℚ) ≤ (minPrimePower div3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
  have hp5 : 5 ≤ p := le_trans hp_min5 hp_min
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    exact lagrangian_ge_of_nat hp_prime.two_le
      (checkLagrangianBelowExcl_sound div3 p_min a M WList excl P₀ h_small p hlt
        (primeCandSharp_of_prime hp_prime hp5) hp_min hp_not_list hp_not_excl)
  · have hge : P₀ ≤ p := Nat.le_of_not_lt hlt
    have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a
    have hsq_le : ((p ^ 2 : ℕ) : ℚ) ≤ (minPrimePower div3 p : ℚ) := by
      exact_mod_cast sq_le_minPrimePower div3 hp_prime.one_le
    calc (M : ℚ)
        ≤ ((P₀ ^ 2 : ℕ) : ℚ) * (((P₀ : ℚ) - 1) / (P₀ : ℚ)) ^ a :=
          lagrangian_ge_of_nat hP₀_ge2 h_cut
      _ ≤ ((p ^ 2 : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
          sq_mul_pred_div_pow_mono a hP₀_ge2 hge
      _ ≤ (minPrimePower div3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
          mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg

/-- Pure-kernel reflective checker verifying that every sharp candidate prime `n < bound`
    with `p_min ≤ n`, `n ∉ W`, and `n ∉ excl` satisfies the cross-multiplied dual upper-Euler
    Lagrangian threshold `M * (n - 1) ^ a ≤ minPrimePower div3 n * n ^ a`. -/
def checkUpperLagrangianBelow (div3 : Bool) (p_min a M : ℕ) (W excl : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCandSharp n && decide (p_min ≤ n) && !W.contains n && !excl.contains n then
      decide (M * (n - 1) ^ a ≤ minPrimePower div3 n * n ^ a)
    else true) && checkUpperLagrangianBelow div3 p_min a M W excl n

lemma checkUpperLagrangianBelow_sound (div3 : Bool) (p_min a M : ℕ) (W excl : List ℕ) :
    ∀ bound : ℕ, checkUpperLagrangianBelow div3 p_min a M W excl bound = true →
      ∀ p < bound, primeCandSharp p = true → p_min ≤ p → p ∉ W → p ∉ excl →
        M * (p - 1) ^ a ≤ minPrimePower div3 p * p ^ a
  | 0, _, p, hp, _, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW, hnotExcl => by
    unfold checkUpperLagrangianBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkUpperLagrangianBelow_sound div3 p_min a M W excl n hcheck.2 p hlt hcand hpmin
        hnotW hnotExcl
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW, hnotExcl] at h1
      exact h1

/-- Pure-kernel reflective checker verifying that every `p ∈ W` satisfies `2 ≤ p`
    and `minPrimePower div3 p * p ^ a ≤ M * (p - 1) ^ a`. -/
def checkUpperWinnerLe (div3 : Bool) (a M : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    decide (2 ≤ p) && decide (minPrimePower div3 p * p ^ a ≤ M * (p - 1) ^ a) &&
      checkUpperWinnerLe div3 a M rest

lemma checkUpperWinnerLe_sound (div3 : Bool) (a M : ℕ) :
    ∀ W : List ℕ, checkUpperWinnerLe div3 a M W = true →
      ∀ p ∈ W, 2 ≤ p ∧ minPrimePower div3 p * p ^ a ≤ M * (p - 1) ^ a
  | [], _, p, hp => by simp at hp
  | q :: rest, hcheck, p, hp => by
    unfold checkUpperWinnerLe at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hcheck.1.1, hcheck.1.2⟩
    · exact checkUpperWinnerLe_sound div3 a M rest hcheck.2 p hmem

/-- Cutoff lemma for the dual upper-Euler rational Lagrangian weight:
    if `a / 2 + 2 ≤ P₀`, `M * (P₀ - 1) ^ a ≤ P₀ ^ 2 * P₀ ^ a`, and
    `checkUpperLagrangianBelow div3 p_min a M WList excl P₀ = true`, then every prime
    `p ≥ p_min` with `p ∉ excl` and `p ∉ WList.toFinset` satisfies
    `(M : ℚ) ≤ minPrimePower div3 p * (p / (p - 1)) ^ a`. -/
lemma upper_lagrangian_ge_of_cutoff {WList excl : List ℕ} {div3 : Bool}
    {p_min a M P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hP₀_mono : a / 2 + 2 ≤ P₀)
    (h_cut : M * (P₀ - 1) ^ a ≤ P₀ ^ 2 * P₀ ^ a)
    (h_small : checkUpperLagrangianBelow div3 p_min a M WList excl P₀ = true)
    {p : ℕ} (hp_prime : p.Prime) (hp_min : p_min ≤ p)
    (hp_not_excl : p ∉ excl) (hpW : p ∉ WList.toFinset) :
    (M : ℚ) ≤ (minPrimePower div3 p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
  have hp5 : 5 ≤ p := le_trans hp_min5 hp_min
  have hP₀_ge2 : 2 ≤ P₀ := by omega
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    exact upper_lagrangian_ge_of_nat hp_prime.two_le
      (checkUpperLagrangianBelow_sound div3 p_min a M WList excl P₀ h_small p hlt
        (primeCandSharp_of_prime hp_prime hp5) hp_min hp_not_list hp_not_excl)
  · have hge : P₀ ≤ p := Nat.le_of_not_lt hlt
    have hfrac_nonneg : (0 : ℚ) ≤ ((p : ℚ) / ((p : ℚ) - 1)) ^ a := by
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a
    have hsq_le : ((p ^ 2 : ℕ) : ℚ) ≤ (minPrimePower div3 p : ℚ) := by
      exact_mod_cast sq_le_minPrimePower div3 hp_prime.one_le
    calc (M : ℚ)
        ≤ ((P₀ ^ 2 : ℕ) : ℚ) * ((P₀ : ℚ) / ((P₀ : ℚ) - 1)) ^ a :=
          upper_lagrangian_ge_of_nat hP₀_ge2 h_cut
      _ ≤ ((p ^ 2 : ℕ) : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a :=
          sq_mul_div_pred_pow_mono a hP₀_mono hge
      _ ≤ (minPrimePower div3 p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a :=
          mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg

/-- Reusable wrapper applying dual upper-Euler Lagrangian minimization to deduce `B ≤ N`
    from a prefix weight `c`, a residual prime set `S`, and an upper Euler bound
    `∏ p ∈ S, p / (p - 1) ≤ U_num / U_den`. -/
lemma upper_euler_bound_of_fixed {N c B U_num U_den p_min a M P₀ : ℕ}
    {S : Finset ℕ} {WList excl : List ℕ}
    (h_prod_le : c * ∏ p ∈ S, minPrimePower true p ≤ N)
    (hU_num : 0 < U_num) (hU_den : 0 < U_den)
    (hp_min5 : 5 ≤ p_min) (hM : 1 ≤ M) (hP₀_mono : a / 2 + 2 ≤ P₀)
    (hW_nodup : WList.Nodup)
    (hS_card : WList.toFinset.card ≤ S.card)
    (hS_prime : ∀ p ∈ S, p.Prime ∧ p_min ≤ p ∧ p ∉ excl)
    (h_euler_S : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (U_num : ℚ) / (U_den : ℚ))
    (hW_le : checkUpperWinnerLe true a M WList = true)
    (h_small : checkUpperLagrangianBelow true p_min a M WList excl P₀ = true)
    (h_cut : M * (P₀ - 1) ^ a ≤ P₀ ^ 2 * P₀ ^ a)
    (h_nat :
      B * U_num ^ a * (WList.map (fun p => (p - 1) ^ a)).prod ≤
        c * U_den ^ a * (WList.map (fun p => minPrimePower true p * p ^ a)).prod) :
    B ≤ N := by
  have hW_props :
      ∀ p ∈ WList.toFinset,
        2 ≤ p ∧ (minPrimePower true p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a ≤ (M : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkUpperWinnerLe_sound true a M WList hW_le p (List.mem_toFinset.mp hp)
    exact ⟨hp2, upper_lagrangian_le_of_nat hp2 hle⟩
  have hU_pos : (0 : ℚ) < (U_num : ℚ) / (U_den : ℚ) :=
    div_pos (by exact_mod_cast hU_num) (by exact_mod_cast hU_den)
  have hM_q : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have h_lag :
      (1 / ((U_num : ℚ) / (U_den : ℚ))) ^ a *
        ∏ p ∈ WList.toFinset,
          ((minPrimePower true p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a) ≤
      ∏ p ∈ S, (minPrimePower true p : ℚ) :=
    prod_weight_ge_of_euler_upper_and_card hU_pos hM_q hS_card
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler_S
      (fun p hp => (hW_props p hp).2)
      (fun p hpS hpW =>
        upper_lagrangian_ge_of_cutoff hp_min5 hP₀_mono h_cut h_small
          (hS_prime p hpS).1 (hS_prime p hpS).2.1 (hS_prime p hpS).2.2 hpW)
  have h_nat_finset :
      B * U_num ^ a * (∏ p ∈ WList.toFinset, (p - 1) ^ a) ≤
        c * U_den ^ a * (∏ p ∈ WList.toFinset, minPrimePower true p * p ^ a) := by
    rw [List.prod_toFinset _ hW_nodup, List.prod_toFinset _ hW_nodup]
    exact h_nat
  have h_q_lb :
      (B : ℚ) ≤
        (c : ℚ) * ((1 / ((U_num : ℚ) / (U_den : ℚ))) ^ a *
          ∏ p ∈ WList.toFinset,
            ((minPrimePower true p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a)) :=
    nat_le_upper_lagrangian_prod hU_num hU_den (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_q_le_N : (B : ℚ) ≤ (N : ℚ) := by
    calc (B : ℚ)
        ≤ (c : ℚ) * ((1 / ((U_num : ℚ) / (U_den : ℚ))) ^ a *
            ∏ p ∈ WList.toFinset,
              ((minPrimePower true p : ℚ) * ((p : ℚ) / ((p : ℚ) - 1)) ^ a)) := h_q_lb
      _ ≤ (c : ℚ) * ∏ p ∈ S, (minPrimePower true p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (Nat.cast_nonneg _)
      _ = ((c * ∏ p ∈ S, minPrimePower true p : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ ≤ (N : ℚ) := by exact_mod_cast h_prod_le
  exact_mod_cast h_q_le_N

/-- Reusable wrapper applying lower-Euler Lagrangian minimization with prime exclusions
    to deduce `B ≤ N` from a prefix weight `c`, a residual prime set `S`, and a lower Euler
    bound `T_num / T_den ≤ ∏ p ∈ S, p / (p - 1)`. -/
lemma lower_euler_bound_of_fixed {N c B T_num T_den p_min a M P₀ : ℕ}
    {S : Finset ℕ} {WList excl : List ℕ}
    (h_prod_le : c * ∏ p ∈ S, minPrimePower true p ≤ N)
    (hT_den : 0 < T_den)
    (hp_min5 : 5 ≤ p_min) (hM : 1 ≤ M) (hP₀_ge2 : 2 ≤ P₀)
    (hW_nodup : WList.Nodup)
    (hS_card : WList.toFinset.card ≤ S.card)
    (hS_prime : ∀ p ∈ S, p.Prime ∧ p_min ≤ p ∧ p ∉ excl)
    (h_euler_S : (T_num : ℚ) / (T_den : ℚ) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)))
    (hW_le : checkWinnerLe true a M WList = true)
    (h_small : checkLagrangianBelowExcl true p_min a M WList excl P₀ = true)
    (h_cut : M * P₀ ^ a ≤ P₀ ^ 2 * (P₀ - 1) ^ a)
    (h_nat :
      B * T_den ^ a * (WList.map (fun p => p ^ a)).prod ≤
        c * T_num ^ a * (WList.map (fun p => minPrimePower true p * (p - 1) ^ a)).prod) :
    B ≤ N := by
  have hW_props :
      ∀ p ∈ WList.toFinset,
        2 ≤ p ∧ (minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a ≤ (M : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLe_sound true a M WList hW_le p (List.mem_toFinset.mp hp)
    exact ⟨hp2, lagrangian_le_of_nat hp2 hle⟩
  have hT_nonneg : (0 : ℚ) ≤ (T_num : ℚ) / (T_den : ℚ) :=
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hM_q : (1 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM
  have h_lag :
      ((T_num : ℚ) / (T_den : ℚ)) ^ a *
        ∏ p ∈ WList.toFinset,
          ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) ≤
      ∏ p ∈ S, (minPrimePower true p : ℚ) :=
    prod_weight_ge_of_euler_and_card hT_nonneg hM_q hS_card
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler_S
      (fun p hp => (hW_props p hp).2)
      (fun p hpS hpW =>
        lagrangian_ge_of_cutoff_excl hp_min5 hP₀_ge2 h_cut h_small
          (hS_prime p hpS).1 (hS_prime p hpS).2.1 (hS_prime p hpS).2.2 hpW)
  have h_nat_finset :
      B * T_den ^ a * (∏ p ∈ WList.toFinset, p ^ a) ≤
        c * T_num ^ a * (∏ p ∈ WList.toFinset, minPrimePower true p * (p - 1) ^ a) := by
    rw [List.prod_toFinset _ hW_nodup, List.prod_toFinset _ hW_nodup]
    exact h_nat
  have h_q_lb :
      (B : ℚ) ≤
        (c : ℚ) * (((T_num : ℚ) / (T_den : ℚ)) ^ a *
          ∏ p ∈ WList.toFinset,
            ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) :=
    nat_le_lagrangian_prod hT_den (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_q_le_N : (B : ℚ) ≤ (N : ℚ) := by
    calc (B : ℚ)
        ≤ (c : ℚ) * (((T_num : ℚ) / (T_den : ℚ)) ^ a *
            ∏ p ∈ WList.toFinset,
              ((minPrimePower true p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a)) := h_q_lb
      _ ≤ (c : ℚ) * ∏ p ∈ S, (minPrimePower true p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (Nat.cast_nonneg _)
      _ = ((c * ∏ p ∈ S, minPrimePower true p : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ ≤ (N : ℚ) := by exact_mod_cast h_prod_le
  exact_mod_cast h_q_le_N

/-- When `v_3(N) = 4`, the exact `p = 3` abundancy factor is `σ(3^4) / 3^4 = 121 / 81`,
    yielding the tightened residual Euler lower bound
    `2 < (121 / 81) * ∏ p ∈ N.primeFactors.erase 3, p / (p - 1)`. -/
lemma abundancy_v3_eq_4_euler_lower {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3_mem : 3 ∈ N.primeFactors) (hv3 : N.factorization 3 = 4) :
    (2 : ℚ) < ((121 : ℚ) / 81) *
      ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hN_gt1 : N > 1 := by
    have h3_dvd : 3 ∣ N := (Nat.mem_primeFactors.mp h3_mem).2.1
    have h3_le : 3 ≤ N := Nat.le_of_dvd h_qpn.1 h3_dvd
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
  have h_corr_split :
      ∏ p ∈ N.primeFactors,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
        ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
          ∏ p ∈ N.primeFactors.erase 3,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors
      (fun p => (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      h3_mem).symm
  have h_corr_rem_ge1 :
      (1 : ℚ) ≤ ∏ p ∈ N.primeFactors.erase 3,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    have h_one : (1 : ℚ) = ∏ _p ∈ N.primeFactors.erase 3, (1 : ℚ) := Finset.prod_const_one.symm
    rw [h_one]
    apply Finset.prod_le_prod
    · intro _ _; norm_num
    · intro p hp
      have hp_prime := (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase hp)).1
      have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
        calc (1 : ℚ) < (p : ℚ) := by linarith
          _ = (p : ℚ) ^ 1 := (pow_one _).symm
          _ ≤ (p : ℚ) ^ (N.factorization p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      rw [le_div_iff₀ (by linarith)]
      linarith
  have h_euler_split :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / ((3 : ℚ) - 1)) *
          ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem).symm
  have h_abund_gt2 : (2 : ℚ) < abundancy_index N := by
    have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
    have h_inv_pos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hN_pos
    rw [qpn_abundancy_target h_qpn]
    linarith
  have h_corr3_val :
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) = 243 / 242 := by
    rw [hv3]
    norm_num
  have h_ineq :
      (2 : ℚ) * (243 / 242) <
        ((3 : ℚ) / ((3 : ℚ) - 1)) *
          ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) := by
    calc (2 : ℚ) * (243 / 242)
        < abundancy_index N * (243 / 242) := by linarith
      _ = (abundancy_index N * (243 / 242)) * 1 := (mul_one _).symm
      _ ≤ (abundancy_index N * (243 / 242)) *
            ∏ p ∈ N.primeFactors.erase 3,
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
          apply mul_le_mul_of_nonneg_left h_corr_rem_ge1
          linarith
      _ = abundancy_index N *
            ∏ p ∈ N.primeFactors,
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
          rw [h_corr_split, h_corr3_val]; ring
      _ = (N : ℚ) / (N.totient : ℚ) := h_decomp.symm
      _ = ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := h_tot_eq
      _ = ((3 : ℚ) / ((3 : ℚ) - 1)) *
            ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) := h_euler_split
  linarith

/-- Pure-kernel reflective checker verifying that every sharp candidate prime `n < bound`
    with `19 ≤ n`, `n ≠ 23`, and `n ∉ W` satisfies `239 ^ 3 ≤ minPrimePower true n * n`. -/
def checkCorrBelow (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCandSharp n && decide (19 ≤ n) && (n != 23) && !W.contains n then
      decide (239 ^ 3 ≤ minPrimePower true n * n)
    else true) && checkCorrBelow W n

lemma checkCorrBelow_sound (W : List ℕ) :
    ∀ bound : ℕ, checkCorrBelow W bound = true →
      ∀ p < bound, primeCandSharp p = true → 19 ≤ p → p ≠ 23 → p ∉ W →
        239 ^ 3 ≤ minPrimePower true p * p
  | 0, _, p, hp, _, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, h19, hne23, hnotW => by
    unfold checkCorrBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkCorrBelow_sound W n hcheck.2 p hlt hcand h19 hne23 hnotW
    · have h1 := hcheck.1
      simp [hcand, h19, hne23, hnotW] at h1
      exact h1

def W_corr_v3_4_list : List ℕ := [41, 71, 89, 167, 239]

lemma corr_below_240 : checkCorrBelow W_corr_v3_4_list 240 = true := by decide

/-- Helper: `x / (x - 1)` is antitone on `1 < x`, stated for naturals `2 ≤ a ≤ b`. -/
lemma frac_div_pred_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ((b : ℚ) / ((b : ℚ) - 1)) ≤ ((a : ℚ) / ((a : ℚ) - 1)) :=
  euler_factor_le_of_le ha hab

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
