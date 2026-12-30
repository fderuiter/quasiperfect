import Quasiperfect.AnalyticalLowerBound.Part25

/-!
# Analytical Lower Bound — Part 26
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

lemma exempt_not_in_W_of_cutoff {WList : List ℕ} {p_min a M D_num D_den skip P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hP₀_ge2 : 2 ≤ P₀)
    (hD_den : 0 < D_den)
    (hD_ge1 : D_den ≤ D_num)
    (h_cut : M * P₀ ^ a ≤ P₀ ^ 2 * (P₀ - 1) ^ a)
    (h_drop : checkDropBelow p_min a M D_num D_den skip WList P₀ = true)
    {p w_act : ℕ} (hp_prime : p.Prime) (hp_min : p_min ≤ p) (hp_skip : p ≠ skip)
    (hpW : p ∉ WList.toFinset) (h_act : minPrimePower false p ≤ w_act) :
    (M : ℚ) ≤
      ((D_num : ℚ) / (D_den : ℚ)) *
        ((w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) := by
  have hD_den_pos : (0 : ℚ) < (D_den : ℚ) := by exact_mod_cast hD_den
  have hD_ge1_q : (1 : ℚ) ≤ (D_num : ℚ) / (D_den : ℚ) := by
    rw [one_le_div hD_den_pos]
    exact_mod_cast hD_ge1
  have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
    exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    have h_nat :=
      (checkDropBelow_sound p_min a M D_num D_den skip WList P₀ h_drop p hlt
        (primeCand_of_prime hp_prime (le_trans hp_min5 hp_min)) hp_min hp_skip).2 hp_not_list
    have h_nat' : D_den * M * p ^ a ≤ D_num * w_act * (p - 1) ^ a := by
      calc D_den * M * p ^ a
          ≤ D_num * minPrimePower false p * (p - 1) ^ a := h_nat
        _ ≤ D_num * w_act * (p - 1) ^ a :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D_num h_act)
    have hlag := lagrangian_ge_of_nat (w := D_num * w_act) (M := D_den * M) hp_prime.two_le h_nat'
    push_cast at hlag
    rw [div_mul_eq_mul_div, le_div_iff₀ hD_den_pos]
    linarith
  · have hge : P₀ ≤ p := Nat.le_of_not_lt hlt
    have hsq_le : ((p ^ 2 : ℕ) : ℚ) ≤ (w_act : ℚ) := by
      exact_mod_cast le_trans (sq_le_minPrimePower false hp_prime.one_le) h_act
    have hM_le : (M : ℚ) ≤ (w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
      calc (M : ℚ)
          ≤ ((P₀ ^ 2 : ℕ) : ℚ) * (((P₀ : ℚ) - 1) / (P₀ : ℚ)) ^ a :=
            lagrangian_ge_of_nat hP₀_ge2 h_cut
        _ ≤ ((p ^ 2 : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
            sq_mul_pred_div_pow_mono a hP₀_ge2 hge
        _ ≤ (w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
            mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg
    have hpos_rhs : (0 : ℚ) ≤ (w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
      mul_nonneg (Nat.cast_nonneg _) hfrac_nonneg
    calc (M : ℚ)
        ≤ 1 * ((w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) := by simpa only [one_mul] using hM_le
      _ ≤ ((D_num : ℚ) / (D_den : ℚ)) * ((w_act : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a) :=
          mul_le_mul_of_nonneg_right hD_ge1_q hpos_rhs

/-! ### Branch 3a: `gcd(N, 15) = 1` and `N % 9 ∈ {1, 7}` (`10^130.11`, `+11.13` dec) -/

def W_cop15_mod9_list : List ℕ :=
  [7, 11, 13, 17, 19, 23, 31, 41, (42 + 1), 47, (60 + 1), 67, 71, 73, 79, 83, 89, 167]

lemma W_cop15_mod9_nodup : W_cop15_mod9_list.Nodup := by decide

lemma W_cop15_mod9_lt : ∀ p ∈ W_cop15_mod9_list, p < 168 := by decide

lemma W_cop15_mod9_winner_le : checkWinnerLeMod3 1710 1 W_cop15_mod9_list = true := by
  decide

lemma small_cop15_mod9_lag :
    checkLagrangianBelowMod3 7 1710 1 W_cop15_mod9_list 168 = true := by decide

lemma cutoff_cop15_mod9_lag : 1 * 168 ^ 1710 ≤ 168 ^ 2 * (168 - 1) ^ 1710 := by decide

lemma drop_cop15_mod9 :
    checkDropBelow 7 1710 1 5329 1 0 W_cop15_mod9_list 168 = true := by decide

lemma bound_cop15_mod9_nat :
    12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 *
      5329 * 1 ^ 1710 * (W_cop15_mod9_list.map (fun p => p ^ 1710)).prod ≤
    1 * 1 * 2 ^ 1710 *
      (W_cop15_mod9_list.map (fun p => minPrimePowerMod3 p * (p - 1) ^ 1710)).prod := by
  decide

/-- **Mod-9 (`N % 9 ∈ {1, 7}`) analytical lower bound for `gcd(N, 15) = 1`**:
    `N ≥ 1.28378 × 10^130` (`10^130.11`), parameterized on `improvedPrimeFloorTable`. -/
theorem qpn_lower_bound_coprime_15_mod_nine_one_or_seven_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_cop15 : N.gcd 15 = 1)
    (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h_ge7 := qpn_coprime_15_primes_ge_7 h_qpn h_cop15
  have hS_prime : ∀ p ∈ N.primeFactors, p.Prime ∧ 7 ≤ p := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, h_ge7 p hp⟩
  obtain ⟨p₀, hp₀_pf, _, _, hother, _⟩ :=
    UALBF.QPN.ValuationConservation.qpn_mod_nine_one_or_seven_unique_prime h_qpn hmod
  set E : Finset ℕ := {p₀}
  have hE_sub : E ⊆ N.primeFactors := Finset.singleton_subset_iff.mpr hp₀_pf
  have hE_card : E.card ≤ 1 := by simp [E]
  have h_euler : ((2 : ℚ) / (1 : ℚ)) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    simpa using le_of_lt (qpn_two_lt_euler_prod h_qpn)
  have hW_props :
      ∀ p ∈ W_cop15_mod9_list.toFinset,
        2 ≤ p ∧ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710 ≤ (1 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLeMod3_sound 1710 1 W_cop15_mod9_list W_cop15_mod9_winner_le
      p (List.mem_toFinset.mp hp)
    exact ⟨hp2, by simpa using lagrangian_le_of_nat hp2 hle⟩
  let w_act : ℕ → ℕ := fun p => p ^ N.factorization p
  let d : ℕ → ℚ := fun _ => (5329 : ℚ) / (1 : ℚ)
  have hD_cap : ∏ p ∈ E, d p ≤ (5329 : ℚ) / (1 : ℚ) :=
    prod_le_of_card_le_one (by norm_num) hE_card (fun _ _ => by norm_num [d])
      (fun _ _ => le_refl _)
  have h_lag :
      ((2 : ℚ) / (1 : ℚ)) ^ 1710 *
        ∏ p ∈ W_cop15_mod9_list.toFinset,
          ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710) ≤
      ((5329 : ℚ) / (1 : ℚ)) * ∏ p ∈ N.primeFactors, (w_act p : ℚ) :=
    prod_weight_ge_of_euler_exempt hE_sub (by norm_num)
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler
      (fun p hp => (hW_props p hp).2)
      (fun _ _ => by norm_num [d])
      hD_cap
      (fun p hpS _ hpE => by
        have hne : p ≠ p₀ := fun h => hpE (by simp [E, h])
        exact minPrimePowerMod3_le_pow h_qpn hpS (fun h31 => hother p hpS hne h31))
      (fun p hpS hpW _ => by
        have hp_list := List.mem_toFinset.mp hpW
        have h_nat := (checkDropBelow_sound 7 1710 1 5329 1 0 W_cop15_mod9_list 168
          drop_cop15_mod9 p (W_cop15_mod9_lt p hp_list)
          (primeCand_of_prime (hS_prime p hpS).1 (by have := (hS_prime p hpS).2; omega))
          (hS_prime p hpS).2 (by have := (hS_prime p hpS).2; omega)).1 hp_list
        exact exempt_in_W_of_nat (by decide) h_nat (minPrimePower_false_le_pow h_qpn hpS))
      (fun p hpS hpW hpE => by
        have hne : p ≠ p₀ := fun h => hpE (by simp [E, h])
        have h_hi_le : (minPrimePowerMod3 p : ℚ) ≤ (w_act p : ℚ) := by
          exact_mod_cast minPrimePowerMod3_le_pow h_qpn hpS (fun h31 => hother p hpS hne h31)
        have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ 1710 := by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS_prime p hpS).1.two_le
          exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 1710
        have hcut : (1 : ℚ) ≤ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710 := by
          simpa using lagrangian_ge_of_cutoff_mod3 (by decide) (by decide) cutoff_cop15_mod9_lag
            small_cop15_mod9_lag (hS_prime p hpS).1 (hS_prime p hpS).2 hpW
        exact le_trans hcut (mul_le_mul_of_nonneg_right h_hi_le hfrac_nonneg))
      (fun p hpS hpW _ => by
        exact exempt_not_in_W_of_cutoff (w_act := w_act p) (by decide) (by decide) (by decide)
          (by decide) cutoff_cop15_mod9_lag drop_cop15_mod9 (hS_prime p hpS).1 (hS_prime p hpS).2
          (by have := (hS_prime p hpS).2; omega) hpW (minPrimePower_false_le_pow h_qpn hpS))
  have h_nat_finset :
      12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 *
        5329 * 1 ^ 1710 * (∏ p ∈ W_cop15_mod9_list.toFinset, p ^ 1710) ≤
      1 * 1 * 2 ^ 1710 *
        (∏ p ∈ W_cop15_mod9_list.toFinset, minPrimePowerMod3 p * (p - 1) ^ 1710) := by
    rw [prod_toFinset_eq_list_map W_cop15_mod9_nodup, prod_toFinset_eq_list_map W_cop15_mod9_nodup]
    exact bound_cop15_mod9_nat
  have h_q_lb := nat_le_lagrangian_prod_exempt (by decide) (by decide)
    (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_prod_eq_N : (∏ p ∈ N.primeFactors, (w_act p : ℚ)) = (N : ℚ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.prod_factorization_pow_eq_self hN_ne
  have h_q_mul :
      (12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 : ℚ) *
        ((5329 : ℚ) / (1 : ℚ)) ≤
      ((5329 : ℚ) / (1 : ℚ)) * (N : ℚ) := by
    calc _ ≤ (1 : ℚ) * (((2 : ℚ) / (1 : ℚ)) ^ 1710 *
              ∏ p ∈ W_cop15_mod9_list.toFinset,
                ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710)) := h_q_lb
      _ = ((2 : ℚ) / (1 : ℚ)) ^ 1710 *
            ∏ p ∈ W_cop15_mod9_list.toFinset,
              ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1710) := one_mul _
      _ ≤ ((5329 : ℚ) / (1 : ℚ)) * ∏ p ∈ N.primeFactors, (w_act p : ℚ) := h_lag
      _ = ((5329 : ℚ) / (1 : ℚ)) * (N : ℚ) := by rw [h_prod_eq_N]
  have h_q_le_N :
      (12837868278930178261939906022747921333840300674574903754744127259453308265000049393329651665758330259329359315905792372004528135881 : ℚ) ≤
        (N : ℚ) := by
    linarith
  exact_mod_cast h_q_le_N

/-! ### Branch 3b: `gcd(N, 15) = 1` and `N % 27 ∈ {4, 22}` (`10^126.69`, `+7.71` dec) -/

def W_cop15_mod27_list : List ℕ :=
  [7, 11, 13, 17, 19, 23, 31, 41, (42 + 1), 47, (60 + 1), 67, 71, 73, 79, 83, 89]

lemma W_cop15_mod27_nodup : W_cop15_mod27_list.Nodup := by decide

lemma W_cop15_mod27_lt : ∀ p ∈ W_cop15_mod27_list, p < 155 := by decide

lemma W_cop15_mod27_winner_le : checkWinnerLeMod3 1550 1 W_cop15_mod27_list = true := by
  decide

lemma small_cop15_mod27_lag :
    checkLagrangianBelowMod3 7 1550 1 W_cop15_mod27_list 155 = true := by decide

lemma cutoff_cop15_mod27_lag : 1 * 155 ^ 1550 ≤ 155 ^ 2 * (155 - 1) ^ 1550 := by decide

lemma drop_cop15_mod27_other :
    checkDropBelow 7 1550 1 5026 5 73 W_cop15_mod27_list 155 = true := by decide

lemma drop_cop15_mod27_73 :
    1 * minPrimePowerMod3 73 ≤ 5329 * minPrimePower false 73 := by decide

lemma bound_cop15_mod27_nat :
    4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 *
      (5329 * 5026) * 1 ^ 1550 * (W_cop15_mod27_list.map (fun p => p ^ 1550)).prod ≤
    1 * 5 * 2 ^ 1550 *
      (W_cop15_mod27_list.map (fun p => minPrimePowerMod3 p * (p - 1) ^ 1550)).prod := by
  decide

/-- **Mod-27 (`N % 27 ∈ {4, 22}`) analytical lower bound for `gcd(N, 15) = 1`**:
    `N ≥ 4.84234 × 10^126` (`10^126.69`), parameterized on `improvedPrimeFloorTable`. -/
theorem qpn_lower_bound_coprime_15_mod_27_four_or_twentytwo_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_cop15 : N.gcd 15 = 1)
    (hmod : N % 27 = 4 ∨ N % 27 = 22) :
    4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h_ge7 := qpn_coprime_15_primes_ge_7 h_qpn h_cop15
  have hS_prime : ∀ p ∈ N.primeFactors, p.Prime ∧ 7 ≤ p := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, h_ge7 p hp⟩
  obtain ⟨hE_card, hother⟩ :=
    UALBF.QPN.ValuationConservation.qpn_mod_27_four_or_twentytwo_at_most_two_primes h_qpn hmod
  set E : Finset ℕ :=
    N.primeFactors.filter (fun p => p % 3 = 1 ∧ N.factorization p % 6 = 2)
  have hE_sub : E ⊆ N.primeFactors := Finset.filter_subset _ _
  have h_euler : ((2 : ℚ) / (1 : ℚ)) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    simpa using le_of_lt (qpn_two_lt_euler_prod h_qpn)
  have hW_props :
      ∀ p ∈ W_cop15_mod27_list.toFinset,
        2 ≤ p ∧ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550 ≤ (1 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLeMod3_sound 1550 1 W_cop15_mod27_list W_cop15_mod27_winner_le
      p (List.mem_toFinset.mp hp)
    exact ⟨hp2, by simpa using lagrangian_le_of_nat hp2 hle⟩
  let w_act : ℕ → ℕ := fun p => p ^ N.factorization p
  let d : ℕ → ℚ := fun p => if p = 73 then (5329 : ℚ) else ((5026 : ℚ) / (5 : ℚ))
  have hd_nonneg : ∀ p ∈ E, 0 ≤ d p := by
    intro p _
    dsimp only [d]
    split_ifs <;> norm_num
  have hD_cap : ∏ p ∈ E, d p ≤ (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) := by
    have h2 : ∏ p ∈ E, d p ≤ (5329 : ℚ) * ((5026 : ℚ) / (5 : ℚ)) :=
      prod_le_of_card_le_two_except (p₁ := 73) (by norm_num) (by norm_num) hE_card hd_nonneg
        (fun p _ => by dsimp only [d]; split_ifs <;> norm_num)
        (fun p _ hne => by dsimp only [d]; rw [if_neg hne])
    have heq : (5329 : ℚ) * ((5026 : ℚ) / (5 : ℚ)) = (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) := by
      push_cast; ring
    exact heq ▸ h2
  have h_not_E_mod3 : ∀ p ∈ N.primeFactors, p ∉ E → p % 3 = 1 → 4 ≤ N.factorization p := by
    intro p hp hpE h31
    have hne6 : N.factorization p % 6 ≠ 2 := by
      intro h6
      exact hpE (Finset.mem_filter.mpr ⟨hp, h31, h6⟩)
    exact hother p hp h31 hne6
  have h_lag :
      ((2 : ℚ) / (1 : ℚ)) ^ 1550 *
        ∏ p ∈ W_cop15_mod27_list.toFinset,
          ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550) ≤
      (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) * ∏ p ∈ N.primeFactors, (w_act p : ℚ) :=
    prod_weight_ge_of_euler_exempt hE_sub (by norm_num)
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler
      (fun p hp => (hW_props p hp).2)
      hd_nonneg
      hD_cap
      (fun p hpS _ hpE =>
        minPrimePowerMod3_le_pow h_qpn hpS (h_not_E_mod3 p hpS hpE))
      (fun p hpS hpW _ => by
        dsimp only [d]
        by_cases h73 : p = 73
        · subst h73
          rw [if_pos rfl]
          have h73_le := exempt_in_W_of_nat (D_num := 5329) (D_den := 1) (w_act := w_act 73)
            (by decide) drop_cop15_mod27_73 (minPrimePower_false_le_pow h_qpn hpS)
          simpa only [Nat.cast_one, div_one] using h73_le
        · rw [if_neg h73]
          have hp_list := List.mem_toFinset.mp hpW
          have h_nat := (checkDropBelow_sound 7 1550 1 5026 5 73 W_cop15_mod27_list 155
            drop_cop15_mod27_other p (W_cop15_mod27_lt p hp_list)
            (primeCand_of_prime (hS_prime p hpS).1 (by have := (hS_prime p hpS).2; omega))
            (hS_prime p hpS).2 h73).1 hp_list
          exact exempt_in_W_of_nat (by decide) h_nat (minPrimePower_false_le_pow h_qpn hpS))
      (fun p hpS hpW hpE => by
        have h_hi_le : (minPrimePowerMod3 p : ℚ) ≤ (w_act p : ℚ) := by
          exact_mod_cast minPrimePowerMod3_le_pow h_qpn hpS (h_not_E_mod3 p hpS hpE)
        have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ 1550 := by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS_prime p hpS).1.two_le
          exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 1550
        have hcut : (1 : ℚ) ≤ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550 := by
          simpa using lagrangian_ge_of_cutoff_mod3 (by decide) (by decide) cutoff_cop15_mod27_lag
            small_cop15_mod27_lag (hS_prime p hpS).1 (hS_prime p hpS).2 hpW
        exact le_trans hcut (mul_le_mul_of_nonneg_right h_hi_le hfrac_nonneg))
      (fun p hpS hpW _ => by
        have hne73 : p ≠ 73 := by
          intro h73
          subst h73
          exact hpW (by decide)
        dsimp only [d]
        rw [if_neg hne73]
        exact exempt_not_in_W_of_cutoff (w_act := w_act p) (by decide) (by decide) (by decide)
          (by decide) cutoff_cop15_mod27_lag drop_cop15_mod27_other (hS_prime p hpS).1
          (hS_prime p hpS).2 hne73 hpW (minPrimePower_false_le_pow h_qpn hpS))
  have h_nat_finset :
      4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 *
        (5329 * 5026) * 1 ^ 1550 * (∏ p ∈ W_cop15_mod27_list.toFinset, p ^ 1550) ≤
      1 * 5 * 2 ^ 1550 *
        (∏ p ∈ W_cop15_mod27_list.toFinset, minPrimePowerMod3 p * (p - 1) ^ 1550) := by
    rw [prod_toFinset_eq_list_map W_cop15_mod27_nodup, prod_toFinset_eq_list_map W_cop15_mod27_nodup]
    exact bound_cop15_mod27_nat
  have h_q_lb := nat_le_lagrangian_prod_exempt (by decide) (by decide)
    (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_prod_eq_N : (∏ p ∈ N.primeFactors, (w_act p : ℚ)) = (N : ℚ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.prod_factorization_pow_eq_self hN_ne
  have h_q_mul :
      (4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 : ℚ) *
        (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) ≤
      (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) * (N : ℚ) := by
    calc _ ≤ (1 : ℚ) * (((2 : ℚ) / (1 : ℚ)) ^ 1550 *
              ∏ p ∈ W_cop15_mod27_list.toFinset,
                ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550)) := h_q_lb
      _ = ((2 : ℚ) / (1 : ℚ)) ^ 1550 *
            ∏ p ∈ W_cop15_mod27_list.toFinset,
              ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1550) := one_mul _
      _ ≤ (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) * ∏ p ∈ N.primeFactors, (w_act p : ℚ) := h_lag
      _ = (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) * (N : ℚ) := by rw [h_prod_eq_N]
  have h_q_le_N :
      (4842347414693297018047183660630601364913593275974751151449639649209880300091165985915249554116557195303697574991340955349857702 : ℚ) ≤
        (N : ℚ) := by
    have hD_pos : (0 : ℚ) < (((5329 * 5026 : ℕ) : ℚ) / (5 : ℚ)) := by norm_num
    nlinarith
  exact_mod_cast h_q_le_N

/-! ### Branch 2a: `3 ∤ N`, `5 ∣ N`, and `N % 9 ∈ {1, 7}` (`10^43.15`, `+1.86` dec) -/

def W_div5_mod9_list : List ℕ := [7, 11, 13, 17, 23, 31, 41, 71]

lemma W_div5_mod9_nodup : W_div5_mod9_list.Nodup := by decide

lemma W_div5_mod9_card : W_div5_mod9_list.toFinset.card = 8 := by decide

lemma W_div5_mod9_lt : ∀ p ∈ W_div5_mod9_list, p < 84 := by decide

lemma W_div5_mod9_winner_le : checkWinnerLeMod3 355 100 W_div5_mod9_list = true := by
  decide

lemma small_div5_mod9_lag :
    checkLagrangianBelowMod3 7 355 100 W_div5_mod9_list 84 = true := by decide

lemma cutoff_div5_mod9_lag : 100 * 84 ^ 355 ≤ 84 ^ 2 * (84 - 1) ^ 355 := by decide

lemma drop_div5_mod9 :
    checkDropBelow 7 355 100 961 1 0 W_div5_mod9_list 84 = true := by decide

lemma bound_div5_mod9_nat :
    14156757337613863735623862681356158344643776 * 961 * 5 ^ 355 *
      (W_div5_mod9_list.map (fun p => p ^ 355)).prod ≤
    minPrimePower false 5 * 1 * 8 ^ 355 *
      (W_div5_mod9_list.map (fun p => minPrimePowerMod3 p * (p - 1) ^ 355)).prod := by
  decide

end UALBF.QPN.AnalyticalLowerBound
