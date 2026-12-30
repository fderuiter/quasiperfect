import Quasiperfect.AnalyticalLowerBound.Part22

/-!
# Analytical Lower Bound — Part 23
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

set_option maxHeartbeats 800000 in

lemma qpn_lower_bound_div_3_not_div_5_div_7_17_23 [FloorTableValid] {N : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h_omega : 8 ≤ N.primeFactors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k))
    (h7 : 7 ∣ N) (h17 : 17 ∣ N) (h23 : 23 ∣ N)
    (hS17_prime19 : ∀ p ∈ ((N.primeFactors.erase 3).erase 7).erase 17, p.Prime ∧ 19 ≤ p) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
  set S := N.primeFactors.erase 3
  have h7_mem : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h7, hN_ne⟩
  have h7_S : 7 ∈ S := Finset.mem_erase.mpr ⟨by decide, h7_mem⟩
  set S7 := S.erase 7
  have h17_mem : 17 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hN_ne⟩
  have h17_S7 : 17 ∈ S7 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
  set S17 := S7.erase 17
  have h_split3 :
      minPrimePower true 3 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p :=
    Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem
  have h_split37 :
      (minPrimePower true 3 * minPrimePower true 7) * ∏ p ∈ S7, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, Finset.mul_prod_erase S (minPrimePower true) h7_S, h_split3]
  have h_split3717 :
      (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17) *
        ∏ p ∈ S17, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7),
      Finset.mul_prod_erase S7 (minPrimePower true) h17_S7, h_split37]
  have h23_mem : 23 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hN_ne⟩
  have h23_S17 : 23 ∈ S17 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩⟩
  set S23 := S17.erase 23
  have hS23_card : S23.card = N.primeFactors.card - 4 := by
    rw [Finset.card_erase_of_mem h23_S17, Finset.card_erase_of_mem h17_S7,
      Finset.card_erase_of_mem h7_S, Finset.card_erase_of_mem h3_mem]
    omega
  have hT23_sub : ([3, 7, 17, 23] : List ℕ).toFinset ⊆ N.primeFactors := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact h3_mem
    · exact h7_mem
    · exact h17_mem
    · exact h23_mem
  have h_gt29 :=
    prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 17, 23]) (q_max := 29)
      (by decide) (by decide) (by decide) (by decide) hT23_sub ceil_1b_7_17_23_29_nat
  have hprime : ∀ p ∈ S23, p.Prime ∧ 30 ≤ p ∧ p ∉ ([] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have hb := Finset.mem_erase.mp ha.2
    have hc := Finset.mem_erase.mp hb.2
    have hd := Finset.mem_erase.mp hc.2
    have hnotT : p ∉ ([3, 7, 17, 23] : List ℕ).toFinset := by simp [ha.1, hb.1, hc.1, hd.1]
    have hgt := h_gt29 p hd.2 hnotT
    exact ⟨(Nat.mem_primeFactors.mp hd.2).1, by omega, by simp⟩
  have h_split23 :
      (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17),
      Finset.mul_prod_erase S17 (minPrimePower true) h23_S17, h_split3717]
  by_cases hom9 : 9 ≤ N.primeFactors.card
  · have hcard : W_1b_7_13_list.toFinset.card ≤ S23.card := by
      rw [W_1b_7_13_card]; omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
        hcard hprime W_1b_7_13_le small_1b_7_17_23_om9
    calc 119713742078038346977614370919309
        ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true 23 *
            ∏ p ∈ W_1b_7_13_list.toFinset, minPrimePower true p := prod_1b_7_17_23_om9
      _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p :=
          Nat.mul_le_mul_left _ h_sub
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hom8 : N.primeFactors.card = 8 := by omega
    rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with
        ⟨q, hq_mem, hq_bump⟩ | h_all_eq
    · have hcard : W_1aii_list.toFinset.card ≤ S23.card := by
        rw [W_1aii_card]; omega
      have h_euler_rem :
          ∏ p ∈ S23, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (1768096 : ℚ) / 1710625 := by
        have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
        have ha := Finset.mul_prod_erase S17 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h23_S17
        have hb := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
        have hc := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
        have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
        rw [← ha] at hb
        rw [← hb] at hc
        rw [← hc] at hd
        dsimp only at hd
        rw [← hd] at h_lt
        simp only [Nat.cast_ofNat] at h_lt
        linarith
      have h_floor :
          2027612444754291998601558628584 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p :=
        upper_euler_bound_of_fixed (P₀ := 312) (le_of_eq h_split23) (by decide) (by decide)
          (by decide) (by decide) (by decide) W_1aii_nodup hcard hprime h_euler_rem
          W_1b_7_17_23_winner_le small_1b_7_17_23_upper cutoff_1b_7_17_23_upper
          bound_1b_7_17_23_nat
      have h_17sq_mul :
          17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
        by_cases hq3 : q = 3
        · subst hq3
          have hv3_12 : 12 ≤ N.factorization 3 := by
            rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_12
            · have h3_exp : minPrimeExp true 3 = 4 := by decide
              omega
            · exact hv3_12
          have h3_le : 17 ^ 2 ≤ 3 ^ 8 := by decide
          have h_prod_3 :
              3 ^ 8 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
            rw [← h_split3, ← mul_assoc]
            have h3_eq : 3 ^ 8 * minPrimePower true 3 = 3 ^ 12 := by decide
            rw [h3_eq]
            exact prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_12
          exact le_trans (Nat.mul_le_mul_right _ h3_le) h_prod_3
        · by_cases hq7 : q = 7
          · subst hq7
            have hv7_8 : 8 ≤ N.factorization 7 := by
              rcases val_7_eq_4_or_ge_8 h_qpn h3 h7_mem with hv7_4 | hv7_8
              · have h7_exp : minPrimeExp true 7 = 4 := by decide
                omega
              · exact hv7_8
            have h7_le : 17 ^ 2 ≤ 7 ^ 4 := by decide
            have h_prod_7 :
                7 ^ 4 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
              have h7_split :
                  7 ^ 4 * ∏ p ∈ N.primeFactors, minPrimePower true p =
                    7 ^ 8 * ∏ p ∈ N.primeFactors.erase 7, minPrimePower true p := by
                rw [← Finset.mul_prod_erase N.primeFactors (minPrimePower true) h7_mem,
                  ← mul_assoc]
                have h7_eq : 7 ^ 4 * minPrimePower true 7 = 7 ^ 8 := by decide
                rw [h7_eq]
              rw [h7_split]
              exact prod_minPrimePower_le_with_prime h_qpn h3 h7_mem hv7_8
            exact le_trans (Nat.mul_le_mul_right _ h7_le) h_prod_7
          · have hq17 : 17 ≤ q := by
              by_cases h17q : q = 17
              · omega
              · have hq_S17 : q ∈ S17 :=
                  Finset.mem_erase.mpr ⟨h17q, Finset.mem_erase.mpr ⟨hq7,
                    Finset.mem_erase.mpr ⟨hq3, hq_mem⟩⟩⟩
                have := (hS17_prime19 q hq_S17).2
                omega
            exact le_trans
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq17 2))
              (prod_minPrimePower_mul_sq_le h_qpn h3 hq_mem hq_bump)
      calc 119713742078038346977614370919309
          ≤ 17 ^ 2 * 2027612444754291998601558628584 := by decide
        _ ≤ 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
            Nat.mul_le_mul_left _ h_floor
        _ ≤ N := h_17sq_mul
    · by_cases h41 : 41 ∣ N
      · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
        have h41_S23 : 41 ∈ S23 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩⟩
        set S41 := S23.erase 41
        have hS41_card : S41.card = 3 := by rw [Finset.card_erase_of_mem h41_S23]; omega
        have hT41_sub : ([3, 7, 17, 23, 41] : List ℕ).toFinset ⊆ N.primeFactors := by
          intro r hr
          simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl | rfl | rfl
          · exact h3_mem
          · exact h7_mem
          · exact h17_mem
          · exact h23_mem
          · exact h41_mem
        have h_gt113 :=
          prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 17, 23, 41]) (q_max := 113)
            (by decide) (by decide) (by decide) (by decide) hT41_sub
            ceil_1b_7_17_23_41_113_nat
        have hS41_ge115 : ∀ r ∈ S41, r.Prime ∧ 115 ≤ r := by
          intro r hr
          have ha := Finset.mem_erase.mp hr
          have hb := Finset.mem_erase.mp ha.2
          have hc := Finset.mem_erase.mp hb.2
          have hd := Finset.mem_erase.mp hc.2
          have he := Finset.mem_erase.mp hd.2
          have hnotT : r ∉ ([3, 7, 17, 23, 41] : List ℕ).toFinset := by
            simp [ha.1, hb.1, hc.1, hd.1, he.1]
          have hgt := h_gt113 r he.2 hnotT
          have hpr := (Nat.mem_primeFactors.mp he.2).1
          have hodd := qpn_prime_odd h_qpn he.2
          exact ⟨hpr, by omega⟩
        have h_sum_eq :
            N.factorization.sum (fun _ k => k) = 16 + ∑ r ∈ S41, N.factorization r := by
          rw [Finsupp.sum, Nat.support_factorization,
            ← Finset.add_sum_erase N.primeFactors N.factorization h3_mem,
            ← Finset.add_sum_erase S N.factorization h7_S,
            ← Finset.add_sum_erase S7 N.factorization h17_S7,
            ← Finset.add_sum_erase S17 N.factorization h23_S17,
            ← Finset.add_sum_erase S23 N.factorization h41_S23,
            h_all_eq 3 h3_mem, h_all_eq 7 h7_mem, h_all_eq 17 h17_mem,
            h_all_eq 23 h23_mem, h_all_eq 41 h41_mem]
          have h_base_sum :
              minPrimeExp true 3 + minPrimeExp true 7 + minPrimeExp true 17 +
                minPrimeExp true 23 + minPrimeExp true 41 = 16 := by decide
          change minPrimeExp true 3 + (minPrimeExp true 7 + (minPrimeExp true 17 +
            (minPrimeExp true 23 + (minPrimeExp true 41 + ∑ r ∈ S41, N.factorization r)))) =
            16 + ∑ r ∈ S41, N.factorization r
          simp only [← add_assoc]
          rw [h_base_sum]
        have h_sum_gt : 2 * 3 < ∑ r ∈ S41, N.factorization r := by omega
        obtain ⟨q, hq_S41, hq_ge4⟩ :=
          exists_exp_ge_four_of_sum_gt_two_mul h_qpn hS41_card h_sum_gt
        have hq_exp4 : 4 ≤ minPrimeExp true q := by
          have hq_mem : q ∈ N.primeFactors :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S41).2).2).2).2).2
          rw [← h_all_eq q hq_mem]; exact hq_ge4
        have hq_pow : 115 ^ 4 ≤ minPrimePower true q := by
          have ⟨hq_pr, hq_115⟩ := hS41_ge115 q hq_S41
          exact le_trans (Nat.pow_le_pow_left hq_115 4)
            (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
        set S41q := S41.erase q
        have hS41q_card : S41q.card = 2 := by
          rw [Finset.card_erase_of_mem hq_S41]; omega
        have h_rest_ge : (115 ^ 2) ^ 2 ≤ ∏ r ∈ S41q, minPrimePower true r := by
          have h_eq : (115 ^ 2) ^ 2 = ∏ _r ∈ S41q, 115 ^ 2 := by
            rw [Finset.prod_const, hS41q_card]
          rw [h_eq]
          apply Finset.prod_le_prod'
          intro r hr
          have ⟨hr_pr, hr_115⟩ := hS41_ge115 r (Finset.mem_erase.mp hr).2
          exact le_trans (Nat.pow_le_pow_left hr_115 2)
            (sq_le_minPrimePower true hr_pr.one_le)
        have h_nat :
            119713742078038346977614370919309 ≤
              (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true 23) * (minPrimePower true 41 *
                (115 ^ 4 * (115 ^ 2) ^ 2)) := by decide
        calc 119713742078038346977614370919309
            ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true 23) * (minPrimePower true 41 *
                (115 ^ 4 * (115 ^ 2) ^ 2)) := h_nat
          _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true 23) * (minPrimePower true 41 *
                (minPrimePower true q * ∏ r ∈ S41q, minPrimePower true r)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_rest_ge))
          _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p := by
              rw [Finset.mul_prod_erase S41 (minPrimePower true) hq_S41,
                Finset.mul_prod_erase S23 (minPrimePower true) h41_S23]
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · by_cases h43 : p43 ∣ N
        · have h43_mem : p43 ∈ N.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
          have h43_S23 : p43 ∈ S23 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩⟩⟩
          set S43 := S23.erase p43
          have hS43_card : S43.card = 3 := by rw [Finset.card_erase_of_mem h43_S23]; omega
          have hT43_sub : ([3, 7, 17, 23, p43] : List ℕ).toFinset ⊆ N.primeFactors := by
            intro r hr
            simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl | rfl | rfl | rfl
            · exact h3_mem
            · exact h7_mem
            · exact h17_mem
            · exact h23_mem
            · exact h43_mem
          have h_gt105 :=
            prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 7, 17, 23, p43]) (q_max := 105)
              (by decide) (by decide) (by decide) (by decide) hT43_sub
              ceil_1b_7_17_23_43_105_nat
          have h_rest_ge : (167 ^ 2) ^ 3 ≤ ∏ r ∈ S43, minPrimePower true r := by
            have h_eq : (167 ^ 2) ^ 3 = ∏ _r ∈ S43, 167 ^ 2 := by
              rw [Finset.prod_const, hS43_card]
            rw [h_eq]
            apply Finset.prod_le_prod'
            intro r hr
            have ha := Finset.mem_erase.mp hr
            have hb := Finset.mem_erase.mp ha.2
            have hc := Finset.mem_erase.mp hb.2
            have hd := Finset.mem_erase.mp hc.2
            have he := Finset.mem_erase.mp hd.2
            have hnotT : r ∉ ([3, 7, 17, 23, p43] : List ℕ).toFinset := by
              simp [ha.1, hb.1, hc.1, hd.1, he.1]
            have hgt := h_gt105 r he.2 hnotT
            have hpr := (Nat.mem_primeFactors.mp he.2).1
            by_cases hlt : r < 167
            · exact checkSmallBelowExcl_sound true 106 27889 [] [] 167
                small_1b_7_17_23_43_ge167 r hlt (primeCand_of_prime hpr (by omega))
                (by omega) (by simp) (by simp)
            · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
                (sq_le_minPrimePower true hpr.one_le)
          have h_nat :
              119713742078038346977614370919309 ≤
                (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) * (minPrimePower true p43 * (167 ^ 2) ^ 3) := by
            decide
          calc 119713742078038346977614370919309
              ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) * (minPrimePower true p43 * (167 ^ 2) ^ 3) := h_nat
            _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) *
                  (minPrimePower true p43 * ∏ r ∈ S43, minPrimePower true r) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_rest_ge)
            _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p := by
                rw [Finset.mul_prod_erase S23 (minPrimePower true) h43_S23]
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · have h_sum_eq :
              N.factorization.sum (fun _ k => k) = 14 + ∑ p ∈ S23, N.factorization p := by
            rw [Finsupp.sum, Nat.support_factorization,
              ← Finset.add_sum_erase N.primeFactors N.factorization h3_mem,
              ← Finset.add_sum_erase S N.factorization h7_S,
              ← Finset.add_sum_erase S7 N.factorization h17_S7,
              ← Finset.add_sum_erase S17 N.factorization h23_S17,
              h_all_eq 3 h3_mem, h_all_eq 7 h7_mem, h_all_eq 17 h17_mem, h_all_eq 23 h23_mem]
            have h_base_sum :
                minPrimeExp true 3 + minPrimeExp true 7 + minPrimeExp true 17 +
                  minPrimeExp true 23 = 14 := by decide
            change minPrimeExp true 3 + (minPrimeExp true 7 + (minPrimeExp true 17 +
              (minPrimeExp true 23 + ∑ p ∈ S23, N.factorization p))) =
              14 + ∑ p ∈ S23, N.factorization p
            simp only [← add_assoc]
            rw [h_base_sum]
          have hS23_card4 : S23.card = 4 := by omega
          have h_sum_gt : 2 * 4 < ∑ p ∈ S23, N.factorization p := by omega
          obtain ⟨q, hq_S23, hq_ge4⟩ :=
            exists_exp_ge_four_of_sum_gt_two_mul h_qpn hS23_card4 h_sum_gt
          have hq_exp4 : 4 ≤ minPrimeExp true q := by
            have hq_mem : q ∈ N.primeFactors :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S23).2).2).2).2
            rw [← h_all_eq q hq_mem]; exact hq_ge4
          have hprime_no41_43 :
              ∀ p ∈ S23, p.Prime ∧ 30 ≤ p ∧ p ∉ ([41, p43] : List ℕ) := by
            intro p hp
            have ⟨hpr, h30, _⟩ := hprime p hp
            have hp_dvd :=
              (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                  (Finset.mem_erase.mp hp).2).2).2).2).2.1
            have hne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
            have hne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
            exact ⟨hpr, h30, by simp [hne41, hne43]⟩
          have hq_pow : 67 ^ 4 ≤ minPrimePower true q := by
            have ⟨hq_pr, hq_30, hq_not⟩ := hprime_no41_43 q hq_S23
            by_cases hlt : q < 67
            · by_cases hq31 : q = 31
              · subst hq31; decide
              · have hq_not' : q ∉ ([23, 31, 41, p43] : List ℕ) := by
                  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
                  exact ⟨by omega, hq31, hq_not.1, hq_not.2⟩
                exact small_exp4_ge_67_pow4 q (List.mem_range.mpr hlt)
                  (primeCand_of_prime hq_pr (by omega)) (by omega)
                  hq_not' hq_exp4
            · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
          set S23q := S23.erase q
          have hcard : W_3_71_list.toFinset.card ≤ S23q.card := by
            rw [W_3_71_card, Finset.card_erase_of_mem hq_S23]; omega
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide)
              (by decide) hcard (fun p hp => hprime_no41_43 p (Finset.mem_erase.mp hp).2)
              W_3_71_le small_1b_7_17_23_no41_43
          have h_nat :
              119713742078038346977614370919309 ≤
                (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) *
                  (67 ^ 4 * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p) := by decide
          calc 119713742078038346977614370919309
              ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) *
                  (67 ^ 4 * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p) := h_nat
            _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) *
                  (minPrimePower true q * ∏ p ∈ S23q, minPrimePower true p) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
            _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p := by
                rw [Finset.mul_prod_erase S23 (minPrimePower true) hq_S23]
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

end UALBF.QPN.AnalyticalLowerBound
