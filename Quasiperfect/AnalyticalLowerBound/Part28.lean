import Quasiperfect.AnalyticalLowerBound.Part25
import Quasiperfect.CoprimePartitionOmega

/-!
# Analytical Lower Bound — Part 28

Abundancy-coupled Lagrangian analytical lower bounds for higher coprime partitions:
- `gcd(N, 21) = 1`: `N ≥ 1.2446 × 10^86` (coupling `exists_prime_dvd_ge_103` on the `5 ∣ N`
  subbranch and delegating `5 ∤ N` to `qpn_lower_bound_coprime_15_of_cert`).
- `gcd(N, 105) = 1`: `N ≥ 3.7173 × 10^286` (33-prime Lagrangian winner set at `a = 3950`, `M = 1`).
- `gcd(N, 1155) = 1`: `N ≥ 2.6207 × 10^468` (42-prime Lagrangian winner set at `a = 5000`, `M = 16`,
  composing `ω(N) ≥ 42`).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.AnalyticalLowerBound

set_option exponentiation.threshold 8192
set_option maxRecDepth 4096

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

/-! ### Branch 4: `gcd(N, 21) = 1` (`N ≥ 1.2446 × 10^86`) -/

/-- Eleven Lagrangian-optimal primes `≥ 11` for `gcd(N, 21) = 1, 5 ∣ N` at
    multiplier `a = 882` and threshold `M = 1`. -/
def W_cop21_list : List ℕ :=
  [11, 13, 17, 19, 23, 31, 41, (42 + 1), 71, 73, 89]

lemma W_cop21_nodup : W_cop21_list.Nodup := by decide

lemma W_cop21_winner_le : checkWinnerLe false 882 1 W_cop21_list = true := by decide

lemma small_cop21_lag : checkLagrangianBelowExcl false 11 882 1 W_cop21_list [] 97 = true := by
  decide

lemma cutoff_cop21_lag : 1 * 97 ^ 882 ≤ 97 ^ 2 * (97 - 1) ^ 882 := by decide

lemma bound_cop21_nat :
    124465781174622084862514595777846889378523233501260671873267186502301769457712511874987 *
      5 ^ 882 * ((103 :: W_cop21_list).map (fun p => p ^ 882)).prod ≤
    minPrimePower false 5 * 8 ^ 882 *
      ((103 :: W_cop21_list).map (fun p => minPrimePower false p * (p - 1) ^ 882)).prod := by
  decide

/-- Abundancy-coupled analytical lower bound for quasiperfect numbers with `gcd(N, 21) = 1`:
    `N ≥ 1.2446 × 10^86`, coupling `exists_prime_dvd_ge_103` on the `5 ∣ N` subbranch
    and `qpn_lower_bound_coprime_15_of_cert` on the `5 ∤ N` subbranch. -/
theorem qpn_lower_bound_coprime_21_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop21 : N.gcd 21 = 1)
    (h_lpf : ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ 103 ≤ q) :
    124465781174622084862514595777846889378523233501260671873267186502301769457712511874987 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  by_cases h5 : 5 ∣ N
  · have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
    have h5_mem : 5 ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
    obtain ⟨q, hq_pr, hq_dvd, hq_ge103⟩ := h_lpf
    have hq_mem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, hq_dvd, hN_ne⟩
    set S := N.primeFactors.erase 5
    have hq_S : q ∈ S := Finset.mem_erase.mpr ⟨by omega, hq_mem⟩
    set S_rem := S.erase q
    have h_p21 := qpn_coprime_21_primes h_qpn h_cop21
    have hS_prime : ∀ p ∈ S, p.Prime ∧ 11 ≤ p := by
      intro p hp
      have hmem := Finset.mem_erase.mp hp
      have hp_pr := (Nat.mem_primeFactors.mp hmem.2).1
      rcases h_p21 p hmem.2 with rfl | h11
      · exact absurd rfl hmem.1
      · exact ⟨hp_pr, h11⟩
    have h_euler_S :
        ((8 : ℚ) / (5 : ℚ)) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
      have h_euler := qpn_two_lt_euler_prod h_qpn
      have h_split :
          ((5 : ℚ) / ((5 : ℚ) - 1)) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
            ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
        Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_mem
      rw [← h_split] at h_euler
      linarith
    let g : ℕ → ℚ := fun p => (minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 882
    have hW_props : ∀ p ∈ W_cop21_list.toFinset, 2 ≤ p ∧ g p ≤ (1 : ℚ) := by
      intro p hp
      have ⟨hp2, hle⟩ :=
        checkWinnerLe_sound false 882 1 W_cop21_list W_cop21_winner_le p
          (List.mem_toFinset.mp hp)
      exact ⟨hp2, by simpa [g] using lagrangian_le_of_nat hp2 hle⟩
    have h_S_rem_ge : ∏ p ∈ W_cop21_list.toFinset, g p ≤ ∏ p ∈ S_rem, g p := by
      apply prod_ge_of_sub_one_set_rat
      · intro p hp
        exact lagrangian_weight_nonneg (minPrimePower false) 882 (hW_props p hp).1
      · intro p hp
        exact (hW_props p hp).2
      · intro p hpS hpW
        have hp_S : p ∈ S := Finset.mem_of_mem_erase hpS
        simpa [g] using lagrangian_ge_of_cutoff_excl (by decide) (by decide) cutoff_cop21_lag
          small_cop21_lag (hS_prime p hp_S).1 (hS_prime p hp_S).2 (by simp) hpW
    have h_gq_ge : g 103 ≤ g q := by
      have h103_eq : minPrimePower false 103 = 103 ^ 2 := by decide
      have hfrac_nonneg : (0 : ℚ) ≤ (((q : ℚ) - 1) / (q : ℚ)) ^ 882 := by
        have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
        exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 882
      have hsq_le : ((q ^ 2 : ℕ) : ℚ) ≤ (minPrimePower false q : ℚ) := by
        exact_mod_cast sq_le_minPrimePower false hq_pr.one_le
      calc g 103
          = ((103 ^ 2 : ℕ) : ℚ) * (((103 : ℚ) - 1) / (103 : ℚ)) ^ 882 := by simp [g, h103_eq]
        _ ≤ ((q ^ 2 : ℕ) : ℚ) * (((q : ℚ) - 1) / (q : ℚ)) ^ 882 :=
            sq_mul_pred_div_pow_mono 882 (by decide) hq_ge103
        _ ≤ g q := mul_le_mul_of_nonneg_right hsq_le hfrac_nonneg
    have hW103_nodup : (103 :: W_cop21_list).Nodup := by decide
    have h_prod_W_eq :
        g 103 * ∏ p ∈ W_cop21_list.toFinset, g p =
          ∏ p ∈ (103 :: W_cop21_list).toFinset, g p := by
      have h103_not : (103 : ℕ) ∉ W_cop21_list.toFinset := by decide
      rw [List.toFinset_cons, Finset.prod_insert h103_not]
    have h_prod_S_eq : g q * ∏ p ∈ S_rem, g p = ∏ p ∈ S, g p :=
      Finset.mul_prod_erase S g hq_S
    have h_g_prod_le : ∏ p ∈ (103 :: W_cop21_list).toFinset, g p ≤ ∏ p ∈ S, g p := by
      rw [← h_prod_W_eq, ← h_prod_S_eq]
      have h_W_nn : (0 : ℚ) ≤ ∏ p ∈ W_cop21_list.toFinset, g p :=
        Finset.prod_nonneg fun p hp =>
          lagrangian_weight_nonneg (minPrimePower false) 882 (hW_props p hp).1
      have h_gq_nn : (0 : ℚ) ≤ g q :=
        lagrangian_weight_nonneg (minPrimePower false) 882 hq_pr.two_le
      exact mul_le_mul h_gq_ge h_S_rem_ge h_W_nn h_gq_nn
    have h_lag :
        ((8 : ℚ) / (5 : ℚ)) ^ 882 * ∏ p ∈ (103 :: W_cop21_list).toFinset, g p ≤
          ∏ p ∈ S, (minPrimePower false p : ℚ) := by
      rw [prod_weight_eq_euler_pow_mul_lagrangian (minPrimePower false) 882
        (fun p hp => (hS_prime p hp).1.two_le)]
      have hpow : ((8 : ℚ) / 5) ^ 882 ≤ (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ^ 882 :=
        pow_le_pow_left₀ (by norm_num) h_euler_S 882
      have hW_nn : (0 : ℚ) ≤ ∏ p ∈ (103 :: W_cop21_list).toFinset, g p := by
        apply Finset.prod_nonneg
        intro p hp
        have hp2 : 2 ≤ p := (by decide : ∀ x ∈ (103 :: W_cop21_list).toFinset, 2 ≤ x) p hp
        exact lagrangian_weight_nonneg (minPrimePower false) 882 hp2
      exact mul_le_mul hpow h_g_prod_le hW_nn
        (pow_nonneg (le_trans (by norm_num) h_euler_S) 882)
    have h_nat_finset :
        124465781174622084862514595777846889378523233501260671873267186502301769457712511874987 *
          5 ^ 882 * (∏ p ∈ (103 :: W_cop21_list).toFinset, p ^ 882) ≤
        minPrimePower false 5 * 8 ^ 882 *
          (∏ p ∈ (103 :: W_cop21_list).toFinset, minPrimePower false p * (p - 1) ^ 882) := by
      rw [prod_toFinset_eq_list_map hW103_nodup, prod_toFinset_eq_list_map hW103_nodup]
      exact bound_cop21_nat
    have h_q_lb :
        (124465781174622084862514595777846889378523233501260671873267186502301769457712511874987 : ℚ) ≤
          (minPrimePower false 5 : ℚ) *
            (((8 : ℚ) / (5 : ℚ)) ^ 882 * ∏ p ∈ (103 :: W_cop21_list).toFinset, g p) :=
      nat_le_lagrangian_prod (by decide)
        (fun p hp => (by decide : ∀ x ∈ (103 :: W_cop21_list).toFinset, 2 ≤ x) p hp) h_nat_finset
    have h_prod_split :
        minPrimePower false 5 * ∏ p ∈ S, minPrimePower false p =
          ∏ p ∈ N.primeFactors, minPrimePower false p :=
      Finset.mul_prod_erase N.primeFactors (minPrimePower false) h5_mem
    have h_q_le_N :
        (124465781174622084862514595777846889378523233501260671873267186502301769457712511874987 : ℚ) ≤
          (N : ℚ) := by
      calc (124465781174622084862514595777846889378523233501260671873267186502301769457712511874987 : ℚ)
          ≤ (minPrimePower false 5 : ℚ) *
              (((8 : ℚ) / (5 : ℚ)) ^ 882 * ∏ p ∈ (103 :: W_cop21_list).toFinset, g p) := h_q_lb
        _ ≤ (minPrimePower false 5 : ℚ) * ∏ p ∈ S, (minPrimePower false p : ℚ) :=
            mul_le_mul_of_nonneg_left h_lag (Nat.cast_nonneg _)
        _ = ((minPrimePower false 5 * ∏ p ∈ S, minPrimePower false p : ℕ) : ℚ) := by
            rw [Nat.cast_mul, Nat.cast_prod]
        _ = ((∏ p ∈ N.primeFactors, minPrimePower false p : ℕ) : ℚ) := by
            rw [h_prod_split]
        _ ≤ (N : ℚ) := by
            exact_mod_cast prod_minPrimePower_le h_qpn false (fun h => by cases h)
    exact_mod_cast h_q_le_N
  · have h_cop3 : N.Coprime 3 :=
      Nat.eq_one_of_dvd_one (h_cop21 ▸ Nat.gcd_dvd_gcd_of_dvd_right N (by decide : 3 ∣ 21))
    have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
    have h_cop15 : N.gcd 15 = 1 := (h_cop3.mul_right h_cop5).gcd_eq_one
    have h15 := qpn_lower_bound_coprime_15_of_cert h_floor h_qpn h_cop15
    omega

/-! ### Branch 5: `gcd(N, 105) = 1` (`N ≥ 3.7173 × 10^286`) -/

/-- Thirty-three Lagrangian-optimal primes `≥ 11` for `gcd(N, 105) = 1` at
    multiplier `a = 3950` and threshold `M = 1`. -/
def W_cop105_list : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 41, (42 + 1), 47, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   103, 107, 109, 127, 139, 167, 179, 199, 223, 239, 241, 271, 311, 337]

lemma W_cop105_nodup : W_cop105_list.Nodup := by decide

lemma W_cop105_winner_le : checkWinnerLe false 3950 1 W_cop105_list = true := by decide

lemma small_cop105_lag : checkLagrangianBelowExcl false 11 3950 1 W_cop105_list [] 340 = true := by
  decide

lemma cutoff_cop105_lag : 1 * 340 ^ 3950 ≤ 340 ^ 2 * (340 - 1) ^ 3950 := by decide

lemma bound_cop105_nat :
    37173498983221853745007475057532061222152593483194482166650021671531460361742798637298184682955070211629164122086361706232934427771724697909794002197897028023127919570045896330795590612761995619586070734828675520854355396331925113813987978804380865720038464891908038719483902919589116636 *
      1 ^ 3950 * (W_cop105_list.map (fun p => p ^ 3950)).prod ≤
    1 * 2 ^ 3950 *
      (W_cop105_list.map (fun p => minPrimePower false p * (p - 1) ^ 3950)).prod := by
  decide

/-- Abundancy-coupled analytical lower bound for quasiperfect numbers with `gcd(N, 105) = 1`:
    `N ≥ 3.7173 × 10^286`, parameterized on `improvedPrimeFloorTable`. -/
theorem qpn_lower_bound_coprime_105_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop105 : N.gcd 105 = 1) :
    37173498983221853745007475057532061222152593483194482166650021671531460361742798637298184682955070211629164122086361706232934427771724697909794002197897028023127919570045896330795590612761995619586070734828675520854355396331925113813987978804380865720038464891908038719483902919589116636 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have h_ge11 := qpn_coprime_105_primes_ge_11 h_qpn h_cop105
  have hS_prime : ∀ p ∈ N.primeFactors, p.Prime ∧ 11 ≤ p := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, h_ge11 p hp⟩
  have h_euler : ((2 : ℚ) / (1 : ℚ)) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    simpa using le_of_lt (qpn_two_lt_euler_prod h_qpn)
  have hW_props :
      ∀ p ∈ W_cop105_list.toFinset,
        2 ≤ p ∧ (minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 3950 ≤ (1 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ :=
      checkWinnerLe_sound false 3950 1 W_cop105_list W_cop105_winner_le p
        (List.mem_toFinset.mp hp)
    exact ⟨hp2, by simpa using lagrangian_le_of_nat hp2 hle⟩
  have h_lag :
      ((2 : ℚ) / (1 : ℚ)) ^ 3950 *
        ∏ p ∈ W_cop105_list.toFinset,
          ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 3950) ≤
      ∏ p ∈ N.primeFactors, (minPrimePower false p : ℚ) :=
    prod_weight_ge_of_euler (by norm_num)
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler
      (fun p hp => (hW_props p hp).2)
      (fun p hpS hpW => by
        simpa using lagrangian_ge_of_cutoff_excl (by decide) (by decide) cutoff_cop105_lag
          small_cop105_lag (hS_prime p hpS).1 (hS_prime p hpS).2 (by simp) hpW)
  have h_nat_finset :
      37173498983221853745007475057532061222152593483194482166650021671531460361742798637298184682955070211629164122086361706232934427771724697909794002197897028023127919570045896330795590612761995619586070734828675520854355396331925113813987978804380865720038464891908038719483902919589116636 *
        1 ^ 3950 * (∏ p ∈ W_cop105_list.toFinset, p ^ 3950) ≤
      1 * 2 ^ 3950 *
        (∏ p ∈ W_cop105_list.toFinset, minPrimePower false p * (p - 1) ^ 3950) := by
    rw [prod_toFinset_eq_list_map W_cop105_nodup, prod_toFinset_eq_list_map W_cop105_nodup]
    exact bound_cop105_nat
  have h_q_lb :
      (37173498983221853745007475057532061222152593483194482166650021671531460361742798637298184682955070211629164122086361706232934427771724697909794002197897028023127919570045896330795590612761995619586070734828675520854355396331925113813987978804380865720038464891908038719483902919589116636 : ℚ) ≤
        (1 : ℚ) *
          (((2 : ℚ) / (1 : ℚ)) ^ 3950 *
            ∏ p ∈ W_cop105_list.toFinset,
              ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 3950)) :=
    nat_le_lagrangian_prod (by decide) (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_q_le_N :
      (37173498983221853745007475057532061222152593483194482166650021671531460361742798637298184682955070211629164122086361706232934427771724697909794002197897028023127919570045896330795590612761995619586070734828675520854355396331925113813987978804380865720038464891908038719483902919589116636 : ℚ) ≤
        (N : ℚ) := by
    calc (37173498983221853745007475057532061222152593483194482166650021671531460361742798637298184682955070211629164122086361706232934427771724697909794002197897028023127919570045896330795590612761995619586070734828675520854355396331925113813987978804380865720038464891908038719483902919589116636 : ℚ)
        ≤ (1 : ℚ) *
            (((2 : ℚ) / (1 : ℚ)) ^ 3950 *
              ∏ p ∈ W_cop105_list.toFinset,
                ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 3950)) := h_q_lb
      _ ≤ (1 : ℚ) * ∏ p ∈ N.primeFactors, (minPrimePower false p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (by norm_num)
      _ = ((∏ p ∈ N.primeFactors, minPrimePower false p : ℕ) : ℚ) := by
          rw [one_mul, Nat.cast_prod]
      _ ≤ (N : ℚ) := by
          exact_mod_cast prod_minPrimePower_le h_qpn false (fun h => by cases h)
  exact_mod_cast h_q_le_N

/-! ### Branch 6: `gcd(N, 1155) = 1` (`N ≥ 2.6207 × 10^468`) -/

/-- Forty-two Lagrangian-optimal primes `≥ 13` for `gcd(N, 1155) = 1` at
    multiplier `a = 5000` and threshold `M = 16`. -/
def W_cop1155_list : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   103, 107, 109, 127, 139, 149, 151, 167, 179, 199, 223, 227, 239, 241, 271, 311, 337,
   353, 383, 409, 449, 463, 479]

lemma W_cop1155_nodup : W_cop1155_list.Nodup := by decide

lemma W_cop1155_card : W_cop1155_list.toFinset.card = 42 := by decide

lemma W_cop1155_winner_le : checkWinnerLe false 5000 16 W_cop1155_list = true := by decide

lemma small_cop1155_lag : checkLagrangianBelowExcl false 13 5000 16 W_cop1155_list [] 516 = true := by
  decide

lemma cutoff_cop1155_lag : 16 * 516 ^ 5000 ≤ 516 ^ 2 * (516 - 1) ^ 5000 := by decide

lemma bound_cop1155_nat :
    2620752467396403820986199599885612070647495871070023219627841852072620427874924058728250617546284256671457758439690684672865351656142202626528129975990191089397437472714629475835405549579681994460939111450394439076735823172578350625024227612216888577131308592367618093069471399059732873713180998136099785458380702536190789130922499905979949404343697815712754009030277342537030209242546445350069578436186049631016087978684261650522376979704236334012591001328931771671438 *
      1 ^ 5000 * (W_cop1155_list.map (fun p => p ^ 5000)).prod ≤
    1 * 2 ^ 5000 *
      (W_cop1155_list.map (fun p => minPrimePower false p * (p - 1) ^ 5000)).prod := by
  decide

/-- Abundancy-coupled analytical lower bound for quasiperfect numbers with `gcd(N, 1155) = 1`:
    `N ≥ 2.6207 × 10^468`, composing `ω(N) ≥ 42` with the 70-prime certified floor table. -/
theorem qpn_lower_bound_coprime_1155_of_cert
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop1155 : N.gcd 1155 = 1)
    (h_omega : 42 ≤ N.primeFactors.card) :
    2620752467396403820986199599885612070647495871070023219627841852072620427874924058728250617546284256671457758439690684672865351656142202626528129975990191089397437472714629475835405549579681994460939111450394439076735823172578350625024227612216888577131308592367618093069471399059732873713180998136099785458380702536190789130922499905979949404343697815712754009030277342537030209242546445350069578436186049631016087978684261650522376979704236334012591001328931771671438 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have h_ge13 := qpn_coprime_1155_primes_ge_13 h_qpn h_cop1155
  have hS_prime : ∀ p ∈ N.primeFactors, p.Prime ∧ 13 ≤ p := fun p hp =>
    ⟨(Nat.mem_primeFactors.mp hp).1, h_ge13 p hp⟩
  have h_euler : ((2 : ℚ) / (1 : ℚ)) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    simpa using le_of_lt (qpn_two_lt_euler_prod h_qpn)
  have hW_props :
      ∀ p ∈ W_cop1155_list.toFinset,
        2 ≤ p ∧ (minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 5000 ≤ (16 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ :=
      checkWinnerLe_sound false 5000 16 W_cop1155_list W_cop1155_winner_le p
        (List.mem_toFinset.mp hp)
    exact ⟨hp2, lagrangian_le_of_nat hp2 hle⟩
  have hS_card : W_cop1155_list.toFinset.card ≤ N.primeFactors.card := by
    rw [W_cop1155_card]
    exact h_omega
  have h_lag :
      ((2 : ℚ) / (1 : ℚ)) ^ 5000 *
        ∏ p ∈ W_cop1155_list.toFinset,
          ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 5000) ≤
      ∏ p ∈ N.primeFactors, (minPrimePower false p : ℚ) :=
    prod_weight_ge_of_euler_and_card (by norm_num) (by norm_num) hS_card
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler
      (fun p hp => (hW_props p hp).2)
      (fun p hpS hpW =>
        lagrangian_ge_of_cutoff_excl (by decide) (by decide) cutoff_cop1155_lag
          small_cop1155_lag (hS_prime p hpS).1 (hS_prime p hpS).2 (by simp) hpW)
  have h_nat_finset :
      2620752467396403820986199599885612070647495871070023219627841852072620427874924058728250617546284256671457758439690684672865351656142202626528129975990191089397437472714629475835405549579681994460939111450394439076735823172578350625024227612216888577131308592367618093069471399059732873713180998136099785458380702536190789130922499905979949404343697815712754009030277342537030209242546445350069578436186049631016087978684261650522376979704236334012591001328931771671438 *
        1 ^ 5000 * (∏ p ∈ W_cop1155_list.toFinset, p ^ 5000) ≤
      1 * 2 ^ 5000 *
        (∏ p ∈ W_cop1155_list.toFinset, minPrimePower false p * (p - 1) ^ 5000) := by
    rw [prod_toFinset_eq_list_map W_cop1155_nodup, prod_toFinset_eq_list_map W_cop1155_nodup]
    exact bound_cop1155_nat
  have h_q_lb :
      (2620752467396403820986199599885612070647495871070023219627841852072620427874924058728250617546284256671457758439690684672865351656142202626528129975990191089397437472714629475835405549579681994460939111450394439076735823172578350625024227612216888577131308592367618093069471399059732873713180998136099785458380702536190789130922499905979949404343697815712754009030277342537030209242546445350069578436186049631016087978684261650522376979704236334012591001328931771671438 : ℚ) ≤
        (1 : ℚ) *
          (((2 : ℚ) / (1 : ℚ)) ^ 5000 *
            ∏ p ∈ W_cop1155_list.toFinset,
              ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 5000)) :=
    nat_le_lagrangian_prod (by decide) (fun p hp => (hW_props p hp).1) h_nat_finset
  have h_q_le_N :
      (2620752467396403820986199599885612070647495871070023219627841852072620427874924058728250617546284256671457758439690684672865351656142202626528129975990191089397437472714629475835405549579681994460939111450394439076735823172578350625024227612216888577131308592367618093069471399059732873713180998136099785458380702536190789130922499905979949404343697815712754009030277342537030209242546445350069578436186049631016087978684261650522376979704236334012591001328931771671438 : ℚ) ≤
        (N : ℚ) := by
    calc (2620752467396403820986199599885612070647495871070023219627841852072620427874924058728250617546284256671457758439690684672865351656142202626528129975990191089397437472714629475835405549579681994460939111450394439076735823172578350625024227612216888577131308592367618093069471399059732873713180998136099785458380702536190789130922499905979949404343697815712754009030277342537030209242546445350069578436186049631016087978684261650522376979704236334012591001328931771671438 : ℚ)
        ≤ (1 : ℚ) *
            (((2 : ℚ) / (1 : ℚ)) ^ 5000 *
              ∏ p ∈ W_cop1155_list.toFinset,
                ((minPrimePower false p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 5000)) := h_q_lb
      _ ≤ (1 : ℚ) * ∏ p ∈ N.primeFactors, (minPrimePower false p : ℚ) :=
          mul_le_mul_of_nonneg_left h_lag (by norm_num)
      _ = ((∏ p ∈ N.primeFactors, minPrimePower false p : ℕ) : ℚ) := by
          rw [one_mul, Nat.cast_prod]
      _ ≤ (N : ℚ) := by
          exact_mod_cast prod_minPrimePower_le h_qpn false (fun h => by cases h)
  exact_mod_cast h_q_le_N

end UALBF.QPN.AnalyticalLowerBound
