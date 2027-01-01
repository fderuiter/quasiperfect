import Quasiperfect.AnalyticalLowerBound.Part24

/-!
# Analytical Lower Bound — Part 25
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

/-- Abundancy-coupled analytical lower bound for quasiperfect numbers with
    `gcd(N, 3) = 1` and `5 ∣ N`:
    `N ≥ 52793773194670210165164823551526804746745958` (`> 5.2793 × 10^43`),
    coupling `ω(N) ≥ 10`, `UALBF.QPN.LargestPrimeFactor.exists_two_primes_dvd_ge_67_101`
    (`67 ≤ p < q`, `101 ≤ q`), all 70 certified floors in `improvedPrimeFloorTable`,
    and `qpn_two_lt_euler_prod` (`E(N) > 2`) at `a = 368`, `M = 27`. -/
theorem qpn_lower_bound_div_5_coprime_3_of_two_primes
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop3 : N.gcd 3 = 1) (h5 : 5 ∣ N)
    (h_omega : 10 ≤ N.primeFactors.card)
    (h_two : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ∣ N ∧ q ∣ N ∧ 67 ≤ p ∧ 101 ≤ q) :
    52793773194670210165164823551526804746745958 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  obtain ⟨p2, q, hp2_pr, hq_pr, hp2_lt_q, hp2_dvd, hq_dvd, hp2_ge67, hq_ge101⟩ := h_two
  have hp2_mem : p2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp2_pr, hp2_dvd, hN_ne⟩
  have hq_mem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, hN_ne⟩
  set S := N.primeFactors.erase 5
  have hq_S : q ∈ S := Finset.mem_erase.mpr ⟨by omega, hq_mem⟩
  set Sq := S.erase q
  have hp2_Sq : p2 ∈ Sq :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hp2_mem⟩⟩
  set S_rem := Sq.erase p2
  have hS_rem_card : W_div5_sub1_list.toFinset.card ≤ S_rem.card := by
    rw [W_div5_sub1_card, Finset.card_erase_of_mem hp2_Sq, Finset.card_erase_of_mem hq_S,
      Finset.card_erase_of_mem h5_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hmem.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp hmem.2).2.1
    have hp_odd := qpn_prime_odd h_qpn hmem.2
    have hp_ne5 : p ≠ 5 := hmem.1
    have hp_ne3 : p ≠ 3 := by
      intro heq
      rw [heq] at hp_dvd
      have h3_dvd_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd hp_dvd (dvd_refl 3)
      rw [h_cop3] at h3_dvd_gcd
      omega
    have hp_two : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  have h_euler_S :
      ((8 : ℚ) / (5 : ℚ)) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_euler := qpn_two_lt_euler_prod h_qpn
    have h_split :
        ((5 : ℚ) / ((5 : ℚ) - 1)) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
          ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
      Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_mem
    rw [← h_split] at h_euler
    linarith
  let g : ℕ → ℚ := fun p => (minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 368
  have hW_sub1_props : ∀ p ∈ W_div5_sub1_list.toFinset, 2 ≤ p ∧ g p ≤ (27 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ :=
      checkWinnerLe_sound false 368 27 W_div5_sub1_list W_div5_sub1_winner_le p
        (List.mem_toFinset.mp hp)
    exact ⟨hp2, by simpa [g] using lagrangian_le_of_nat hp2 hle⟩
  have h_S_rem_ge : ∏ p ∈ W_div5_sub1_list.toFinset, g p ≤ ∏ p ∈ S_rem, g p := by
    apply prod_ge_of_winner_set_rat (M := (27 : ℚ)) (by norm_num) hS_rem_card
    · intro p hp
      exact lagrangian_weight_nonneg (minPrimePower false) 368 (hW_sub1_props p hp).1
    · intro p hp
      exact (hW_sub1_props p hp).2
    · intro p hpS hpW
      have hp_S : p ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS)
      simpa [g] using lagrangian_ge_of_cutoff (by decide) (by decide) cutoff_div5_sub1_lag
        small_div5_sub1_lag (hS_prime p hp_S).1 (hS_prime p hp_S).2 hpW
  have h_gq_ge : g 103 ≤ g q := by
    by_cases hlt103 : q < 103
    · have hq_cases : q = 101 ∨ q = 102 := by omega
      rcases hq_cases with rfl | rfl
      · exact le_trans (lagrangian_le_of_nat (by decide) q_103_le_293)
          (lagrangian_ge_of_nat (by decide) q_101_ge_293)
      · exact absurd hq_pr (by decide)
    · have hge103 : 103 ≤ q := Nat.le_of_not_lt hlt103
      have h103_eq : minPrimePower false 103 = 103 ^ 2 := by decide
      have hfrac_nonneg : (0 : ℚ) ≤ (((q : ℚ) - 1) / (q : ℚ)) ^ 368 := by
        have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
        exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 368
      have hsq_le : ((q ^ 2 : ℕ) : ℚ) ≤ (minPrimePower false q : ℚ) := by
        exact_mod_cast sq_le_minPrimePower false hq_pr.one_le
      calc g 103
          = ((103 ^ 2 : ℕ) : ℚ) * (((103 : ℚ) - 1) / (103 : ℚ)) ^ 368 := by simp [g, h103_eq]
        _ ≤ ((q ^ 2 : ℕ) : ℚ) * (((q : ℚ) - 1) / (q : ℚ)) ^ 368 :=
            sq_mul_pred_div_pow_mono 368 (by decide) hge103
        _ ≤ g q := mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg
  have h_gp2_ge : g 71 ≤ g p2 := by
    by_cases hlt71 : p2 < 71
    · have h71_le : g 71 ≤ (28 : ℚ) := lagrangian_le_of_nat (by decide) p2_71_le_28
      have hp2_ge : (28 : ℚ) ≤ g p2 :=
        lagrangian_ge_of_nat hp2_pr.two_le
          (checkLagrangianBelow_sound false 67 368 28 [] 71 small_p2_ge_28 p2 hlt71
            (primeCand_of_prime hp2_pr (by omega)) hp2_ge67 (by simp))
      exact le_trans h71_le hp2_ge
    · have hge71 : 71 ≤ p2 := Nat.le_of_not_lt hlt71
      have h71_eq : minPrimePower false 71 = 71 ^ 2 := by decide
      have hfrac_nonneg : (0 : ℚ) ≤ (((p2 : ℚ) - 1) / (p2 : ℚ)) ^ 368 := by
        have hp2_2 : (2 : ℚ) ≤ (p2 : ℚ) := by exact_mod_cast hp2_pr.two_le
        exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 368
      have hsq_le : ((p2 ^ 2 : ℕ) : ℚ) ≤ (minPrimePower false p2 : ℚ) := by
        exact_mod_cast sq_le_minPrimePower false hp2_pr.one_le
      calc g 71
          = ((71 ^ 2 : ℕ) : ℚ) * (((71 : ℚ) - 1) / (71 : ℚ)) ^ 368 := by simp [g, h71_eq]
        _ ≤ ((p2 ^ 2 : ℕ) : ℚ) * (((p2 : ℚ) - 1) / (p2 : ℚ)) ^ 368 :=
            sq_mul_pred_div_pow_mono 368 (by decide) hge71
        _ ≤ g p2 := mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg
  have h_prod_W_eq :
      g 103 * (g 71 * ∏ p ∈ W_div5_sub1_list.toFinset, g p) =
        ∏ p ∈ W_div5_list.toFinset, g p := by
    have hset : W_div5_list.toFinset = insert 103 (insert 71 W_div5_sub1_list.toFinset) := by decide
    have h103_not : (103 : ℕ) ∉ insert 71 W_div5_sub1_list.toFinset := by decide
    have h71_not : (71 : ℕ) ∉ W_div5_sub1_list.toFinset := by decide
    rw [hset, Finset.prod_insert h103_not, Finset.prod_insert h71_not]
  have h_prod_S_eq : g q * (g p2 * ∏ p ∈ S_rem, g p) = ∏ p ∈ S, g p := by
    rw [Finset.mul_prod_erase Sq g hp2_Sq, Finset.mul_prod_erase S g hq_S]
  have h_g_prod_le : ∏ p ∈ W_div5_list.toFinset, g p ≤ ∏ p ∈ S, g p := by
    rw [← h_prod_W_eq, ← h_prod_S_eq]
    have h_Wsub_nn : (0 : ℚ) ≤ ∏ p ∈ W_div5_sub1_list.toFinset, g p :=
      Finset.prod_nonneg fun p hp =>
        lagrangian_weight_nonneg (minPrimePower false) 368 (hW_sub1_props p hp).1
    have h_g71_nn : (0 : ℚ) ≤ g 71 :=
      lagrangian_weight_nonneg (minPrimePower false) 368 (by decide)
    have h_gp2_nn : (0 : ℚ) ≤ g p2 :=
      lagrangian_weight_nonneg (minPrimePower false) 368 hp2_pr.two_le
    have h_gq_nn : (0 : ℚ) ≤ g q :=
      lagrangian_weight_nonneg (minPrimePower false) 368 hq_pr.two_le
    have h_inner : g 71 * ∏ p ∈ W_div5_sub1_list.toFinset, g p ≤ g p2 * ∏ p ∈ S_rem, g p :=
      mul_le_mul h_gp2_ge h_S_rem_ge h_Wsub_nn h_gp2_nn
    exact mul_le_mul h_gq_ge h_inner (mul_nonneg h_g71_nn h_Wsub_nn) h_gq_nn
  have h_lag :
      ((8 : ℚ) / (5 : ℚ)) ^ 368 * ∏ p ∈ W_div5_list.toFinset, g p ≤
        ∏ p ∈ S, (minPrimePower false p : ℚ) := by
    rw [prod_weight_eq_euler_pow_mul_lagrangian (minPrimePower false) 368
      (fun p hp => (hS_prime p hp).1.two_le)]
    have hpow : ((8 : ℚ) / 5) ^ 368 ≤ (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ 368 :=
      pow_le_pow_left₀ (by norm_num) h_euler_S 368
    have hW_nn : (0 : ℚ) ≤ ∏ p ∈ W_div5_list.toFinset, g p := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : 2 ≤ p := by
        have h : ∀ x ∈ W_div5_list.toFinset, 2 ≤ x := by decide
        exact h p hp
      exact lagrangian_weight_nonneg (minPrimePower false) 368 hp2
    exact mul_le_mul hpow h_g_prod_le hW_nn
      (pow_nonneg (le_trans (by norm_num) h_euler_S) 368)
  have h_nat_finset :
      52793773194670210165164823551526804746745958 * 5 ^ 368 *
        (∏ p ∈ W_div5_list.toFinset, p ^ 368) ≤
      minPrimePower false 5 * 8 ^ 368 *
        (∏ p ∈ W_div5_list.toFinset, minPrimePower false p * (p - 1) ^ 368) := by
    rw [prod_toFinset_eq_list_map W_div5_nodup, prod_toFinset_eq_list_map W_div5_nodup]
    exact bound_div5_nat
  have h_q_lb :
      (52793773194670210165164823551526804746745958 : ℚ) ≤
        (minPrimePower false 5 : ℚ) *
          (((8 : ℚ) / (5 : ℚ)) ^ 368 * ∏ p ∈ W_div5_list.toFinset, g p) :=
    nat_le_lagrangian_prod (by decide)
      (fun p hp => (by decide : ∀ x ∈ W_div5_list.toFinset, 2 ≤ x) p hp) h_nat_finset
  have h_prod_split :
      minPrimePower false 5 * ∏ p ∈ S, minPrimePower false p =
        ∏ p ∈ N.primeFactors, minPrimePower false p :=
    Finset.mul_prod_erase N.primeFactors (minPrimePower false) h5_mem
  have h_q_le_N : (52793773194670210165164823551526804746745958 : ℚ) ≤ (N : ℚ) := by
    calc (52793773194670210165164823551526804746745958 : ℚ)
        ≤ (minPrimePower false 5 : ℚ) *
            (((8 : ℚ) / (5 : ℚ)) ^ 368 * ∏ p ∈ W_div5_list.toFinset, g p) := h_q_lb
      _ ≤ (minPrimePower false 5 : ℚ) * ∏ p ∈ S, (minPrimePower false p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (Nat.cast_nonneg _)
      _ = ((minPrimePower false 5 * ∏ p ∈ S, minPrimePower false p : ℕ) : ℚ) := by
          rw [Nat.cast_mul, Nat.cast_prod]
      _ = ((∏ p ∈ N.primeFactors, minPrimePower false p : ℕ) : ℚ) := by
          rw [h_prod_split]
      _ ≤ (N : ℚ) := by
          exact_mod_cast prod_minPrimePower_le h_qpn false (fun h => by cases h)
  exact_mod_cast h_q_le_N

/-! ### Branch 3: `gcd(N, 15) = 1` (`E(N) > 2`, `N ≥ 9.449 × 10^118`) -/

/-- Nineteen Lagrangian-optimal prime factors `≥ 7` when `gcd(N, 15) = 1` at
    multiplier `a = 1460` and threshold `M = 1`. This set satisfies strict
    Euler-product abundancy `E(W) ≈ 2.0105 > 2`. -/
def W_cop15_list : List ℕ :=
  [7, 11, 13, 17, 19, 23, 31, 41, (42 + 1), 47, 67, 71, 73, 79, 83, 89, 97, 103, 127]

lemma W_cop15_nodup : W_cop15_list.Nodup := by decide

lemma W_cop15_winner_le : checkWinnerLe false 1460 1 W_cop15_list = true := by decide

lemma small_cop15_lag : checkLagrangianBelow false 7 1460 1 W_cop15_list 147 = true := by
  decide

lemma cutoff_cop15_lag : 1 * 147 ^ 1460 ≤ 147 ^ 2 * (147 - 1) ^ 1460 := by decide

lemma bound_cop15_nat :
    94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 *
      1 ^ 1460 * (W_cop15_list.map (fun p => p ^ 1460)).prod ≤
    1 * 2 ^ 1460 *
      (W_cop15_list.map (fun p => minPrimePower false p * (p - 1) ^ 1460)).prod := by
  decide

/-- The Branch 3 winner set `W_cop15_list` satisfies strict Euler-product abundancy
    `E(W) > 2` (`≈ 2.0105 > 2`). -/
theorem W_cop15_euler_gt_two :
    (2 : ℚ) < ∏ p ∈ W_cop15_list.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) :=
  euler_prod_gt_two_of_nat W_cop15_nodup (by decide) (by decide)

/-- Abundancy-coupled analytical lower bound for quasiperfect numbers with `gcd(N, 15) = 1`:
    `N ≥ 9.449 × 10^118`, parameterized on `improvedPrimeFloorTable`. -/
theorem qpn_lower_bound_coprime_15_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop15 : N.gcd 15 = 1) :
    94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have h_ge7 := qpn_coprime_15_primes_ge_7 h_qpn h_cop15
  have hS_prime : ∀ p ∈ N.primeFactors, p.Prime ∧ 7 ≤ p := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, h_ge7 p hp⟩
  have h_euler : ((2 : ℚ) / (1 : ℚ)) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    simpa using le_of_lt (qpn_two_lt_euler_prod h_qpn)
  have hW_props :
      ∀ p ∈ W_cop15_list.toFinset,
        2 ≤ p ∧ (minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1460 ≤ (1 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ :=
      checkWinnerLe_sound false 1460 1 W_cop15_list W_cop15_winner_le p (List.mem_toFinset.mp hp)
    exact ⟨hp2, by simpa using lagrangian_le_of_nat hp2 hle⟩
  have h_lag :
      ((2 : ℚ) / (1 : ℚ)) ^ 1460 *
        ∏ p ∈ W_cop15_list.toFinset,
          ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1460) ≤
      ∏ p ∈ N.primeFactors, (minPrimePower false p : ℚ) :=
    prod_weight_ge_of_euler (by norm_num)
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler
      (fun p hp => (hW_props p hp).2)
      (fun p hpS hpW => by
        simpa using lagrangian_ge_of_cutoff (by decide) (by decide) cutoff_cop15_lag small_cop15_lag
          (hS_prime p hpS).1 (hS_prime p hpS).2 hpW)
  have h_nat_finset :
      94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 *
        1 ^ 1460 * (∏ p ∈ W_cop15_list.toFinset, p ^ 1460) ≤
      1 * 2 ^ 1460 *
        (∏ p ∈ W_cop15_list.toFinset, minPrimePower false p * (p - 1) ^ 1460) := by
    rw [prod_toFinset_eq_list_map W_cop15_nodup, prod_toFinset_eq_list_map W_cop15_nodup]
    exact bound_cop15_nat
  have h_q_lb :
      (94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 : ℚ) ≤
        (1 : ℚ) *
          (((2 : ℚ) / (1 : ℚ)) ^ 1460 *
            ∏ p ∈ W_cop15_list.toFinset,
              ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1460)) :=
    nat_le_lagrangian_prod (by decide) (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_q_le_N :
      (94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 : ℚ) ≤
        (N : ℚ) := by
    calc (94494015070552410639987199339340265527697389318559236957135451346242737496294269945644605654584000563553006922911974497 : ℚ)
        ≤ (1 : ℚ) *
            (((2 : ℚ) / (1 : ℚ)) ^ 1460 *
              ∏ p ∈ W_cop15_list.toFinset,
                ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 1460)) := h_q_lb
      _ ≤ (1 : ℚ) * ∏ p ∈ N.primeFactors, (minPrimePower false p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (by norm_num)
      _ = ((∏ p ∈ N.primeFactors, minPrimePower false p : ℕ) : ℚ) := by
          rw [one_mul, Nat.cast_prod]
      _ ≤ (N : ℚ) := by
          exact_mod_cast prod_minPrimePower_le h_qpn false (fun h => by cases h)
  exact_mod_cast h_q_le_N

/-! ### Combined Coprime-to-3 and Unconditional Bounds -/

/-! ### `k`-Exempt-Prime Reflective Checkers and Mod-9 / Mod-27 Lower Bounds -/

/-- Mod-3-only valuation floor for non-exempt primes under `3 ∤ N` valuation conservation:
    enforces `p ≡ 5 (mod 8) → 6`, `p ≡ 3 (mod 8) → 4`, `p ≡ 1 (mod 3) → 4`, else `2`.
    Intentionally decoupled from `modPrimeExp true`, which additionally enforces the
    `3 ∣ N`-specific `p ≡ 1 (mod 24) → 8` rule. -/
def modPrimeExpMod3 (p : ℕ) : ℕ :=
  if p % 8 = 5 then 6
  else if p % 8 = 3 then 4
  else if p % 3 = 1 then 4
  else 2

def minPrimeExpMod3 (p : ℕ) : ℕ :=
  Nat.max (modPrimeExpMod3 p) (certifiedFloor p)

def minPrimePowerMod3 (p : ℕ) : ℕ :=
  p ^ minPrimeExpMod3 p

lemma modPrimeExpMod3_ge_two (p : ℕ) : 2 ≤ modPrimeExpMod3 p := by
  unfold modPrimeExpMod3
  split_ifs <;> omega

lemma sq_le_minPrimePowerMod3 {p : ℕ} (hp : 1 ≤ p) :
    p ^ 2 ≤ minPrimePowerMod3 p :=
  Nat.pow_le_pow_right hp (le_trans (modPrimeExpMod3_ge_two p) (Nat.le_max_left _ _))

lemma modPrimeExpMod3_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    modPrimeExpMod3 p ≤ N.factorization p := by
  unfold modPrimeExpMod3
  by_cases h5 : p % 8 = 5
  · rw [if_pos h5]
    exact val_ge_6_of_mod8_5 h_qpn hp h5
  · rw [if_neg h5]
    by_cases h3 : p % 8 = 3
    · rw [if_pos h3]
      have hge2 := qpn_factorization_ge_two h_qpn hp
      have hmod4 := qpn_exp_mod8_3 h_qpn hp h3
      omega
    · rw [if_neg h3]
      by_cases hcond : p % 3 = 1
      · rw [if_pos hcond]
        exact hmod3 hcond
      · rw [if_neg hcond]
        exact qpn_factorization_ge_two h_qpn hp

section WithFloorTableMod3
set_option linter.unusedSectionVars false
variable [FloorTableValid]

lemma minPrimeExpMod3_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    minPrimeExpMod3 p ≤ N.factorization p := by
  unfold minPrimeExpMod3
  apply Nat.max_le.mpr
  refine ⟨modPrimeExpMod3_le_factorization h_qpn hp hmod3, ?_⟩
  exact certifiedFloorAux_le_factorization h_qpn hp improvedPrimeFloorTable
    (fun e he hmem => checkFloorTable_sound improvedPrimeFloorTable FloorTableValid.valid e he h_qpn hmem)

lemma minPrimePowerMod3_le_pow {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    minPrimePowerMod3 p ≤ p ^ N.factorization p :=
  Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos
    (minPrimeExpMod3_le_factorization h_qpn hp hmod3)

lemma minPrimePower_false_le_pow {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    minPrimePower false p ≤ p ^ N.factorization p :=
  Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos
    (minPrimeExp_le_factorization h_qpn false (fun h => by cases h) hp)

end WithFloorTableMod3

def checkLagrangianBelowMod3 (p_min a M : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && !W.contains n then
      decide (M * n ^ a ≤ minPrimePowerMod3 n * (n - 1) ^ a)
    else true) && checkLagrangianBelowMod3 p_min a M W n

lemma checkLagrangianBelowMod3_sound (p_min a M : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkLagrangianBelowMod3 p_min a M W bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ∉ W →
        M * p ^ a ≤ minPrimePowerMod3 p * (p - 1) ^ a
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hnotW => by
    unfold checkLagrangianBelowMod3 at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkLagrangianBelowMod3_sound p_min a M W n hcheck.2 p hlt hcand hpmin hnotW
    · have h1 := hcheck.1
      simp [hcand, hpmin, hnotW] at h1
      exact h1

def checkWinnerLeMod3 (a M : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    decide (2 ≤ p) && decide (minPrimePowerMod3 p * (p - 1) ^ a ≤ M * p ^ a) &&
      checkWinnerLeMod3 a M rest

lemma checkWinnerLeMod3_sound (a M : ℕ) :
    ∀ W : List ℕ, checkWinnerLeMod3 a M W = true →
      ∀ p ∈ W, 2 ≤ p ∧ minPrimePowerMod3 p * (p - 1) ^ a ≤ M * p ^ a
  | [], _, p, hp => by simp at hp
  | q :: rest, hcheck, p, hp => by
    unfold checkWinnerLeMod3 at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact ⟨hcheck.1.1, hcheck.1.2⟩
    · exact checkWinnerLeMod3_sound a M rest hcheck.2 p hmem

lemma lagrangian_ge_of_cutoff_mod3 {WList : List ℕ} {p_min a M P₀ : ℕ}
    (hp_min5 : 5 ≤ p_min)
    (hP₀_ge2 : 2 ≤ P₀)
    (h_cut : M * P₀ ^ a ≤ P₀ ^ 2 * (P₀ - 1) ^ a)
    (h_small : checkLagrangianBelowMod3 p_min a M WList P₀ = true)
    {p : ℕ} (hp_prime : p.Prime) (hp_min : p_min ≤ p) (hpW : p ∉ WList.toFinset) :
    (M : ℚ) ≤ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
  have hp5 : 5 ≤ p := le_trans hp_min5 hp_min
  by_cases hlt : p < P₀
  · have hp_not_list : p ∉ WList := fun h => hpW (List.mem_toFinset.mpr h)
    exact lagrangian_ge_of_nat hp_prime.two_le
      (checkLagrangianBelowMod3_sound p_min a M WList P₀ h_small p hlt
        (primeCand_of_prime hp_prime hp5) hp_min hp_not_list)
  · have hge : P₀ ≤ p := Nat.le_of_not_lt hlt
    have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ a := by
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      exact pow_nonneg (div_nonneg (by linarith) (by linarith)) a
    have hsq_le : ((p ^ 2 : ℕ) : ℚ) ≤ (minPrimePowerMod3 p : ℚ) := by
      exact_mod_cast sq_le_minPrimePowerMod3 hp_prime.one_le
    calc (M : ℚ)
        ≤ ((P₀ ^ 2 : ℕ) : ℚ) * (((P₀ : ℚ) - 1) / (P₀ : ℚ)) ^ a :=
          lagrangian_ge_of_nat hP₀_ge2 h_cut
      _ ≤ ((p ^ 2 : ℕ) : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
          sq_mul_pred_div_pow_mono a hP₀_ge2 hge
      _ ≤ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ a :=
          mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg

/-- Pure-kernel reflective checker verifying that every candidate prime `n < bound`
    with `p_min ≤ n` and `n ≠ skip` satisfies the rational drop-ratio bound `D_num / D_den`
    when falling back from `minPrimePowerMod3 n` to `minPrimePower false n`:
    - if `n ∈ W`, `D_den * minPrimePowerMod3 n ≤ D_num * minPrimePower false n`;
    - if `n ∉ W`, `D_den * M * n ^ a ≤ D_num * minPrimePower false n * (n - 1) ^ a`. -/
def checkDropBelow (p_min a M D_num D_den skip : ℕ) (W : List ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if primeCand n && decide (p_min ≤ n) && (n != skip) then
      if W.contains n then
        decide (D_den * minPrimePowerMod3 n ≤ D_num * minPrimePower false n)
      else
        decide (D_den * M * n ^ a ≤ D_num * minPrimePower false n * (n - 1) ^ a)
    else true) && checkDropBelow p_min a M D_num D_den skip W n

lemma checkDropBelow_sound (p_min a M D_num D_den skip : ℕ) (W : List ℕ) :
    ∀ bound : ℕ, checkDropBelow p_min a M D_num D_den skip W bound = true →
      ∀ p < bound, primeCand p = true → p_min ≤ p → p ≠ skip →
        (p ∈ W → D_den * minPrimePowerMod3 p ≤ D_num * minPrimePower false p) ∧
        (p ∉ W → D_den * M * p ^ a ≤ D_num * minPrimePower false p * (p - 1) ^ a)
  | 0, _, p, hp, _, _, _ => by omega
  | n + 1, hcheck, p, hp, hcand, hpmin, hskip => by
    unfold checkDropBelow at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkDropBelow_sound p_min a M D_num D_den skip W n hcheck.2 p hlt hcand hpmin hskip
    · have h1 := hcheck.1
      have hne_bool : (p != skip) = true := bne_iff_ne.mpr hskip
      simp only [hcand, hpmin, decide_true, hne_bool, and_self, ↓reduceIte] at h1
      constructor
      · intro hpW
        have hcont : W.contains p = true := List.contains_iff_mem.mpr hpW
        rw [if_pos hcont] at h1
        exact of_decide_eq_true h1
      · intro hpW
        have hcont : ¬ (W.contains p = true) := fun hc => hpW (List.contains_iff_mem.mp hc)
        rw [if_neg hcont] at h1
        exact of_decide_eq_true h1

lemma exempt_in_W_of_nat {p D_num D_den w_act : ℕ}
    (hD_den : 0 < D_den)
    (h_nat : D_den * minPrimePowerMod3 p ≤ D_num * minPrimePower false p)
    (h_act : minPrimePower false p ≤ w_act) :
    (minPrimePowerMod3 p : ℚ) ≤ ((D_num : ℚ) / (D_den : ℚ)) * (w_act : ℚ) := by
  have hD_den_pos : (0 : ℚ) < (D_den : ℚ) := by exact_mod_cast hD_den
  have h1 : D_den * minPrimePowerMod3 p ≤ D_num * w_act :=
    le_trans h_nat (Nat.mul_le_mul_left D_num h_act)
  have hq : (D_den : ℚ) * (minPrimePowerMod3 p : ℚ) ≤ (D_num : ℚ) * (w_act : ℚ) := by
    exact_mod_cast h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hD_den_pos]
  linarith

end UALBF.QPN.AnalyticalLowerBound
