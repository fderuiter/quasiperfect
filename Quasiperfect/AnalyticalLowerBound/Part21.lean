import Quasiperfect.AnalyticalLowerBound.Part20

/-!
# Analytical Lower Bound — Part 21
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

/-- Subcase 1b, Branch `3, 7, 17, 43 ∣ N; 5, 23, 31 ∤ N; ω(N) = 8; v_3(N) = 4`:
    floor on `∏ minPrimePower true p` (`≥ 4.0759 × 10^30`, so `17^2 * floor ≥ 1.1779 × 10^33`). -/
lemma subcase_1b_7_17_43_prod_floor {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : p43 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h7_mem : 7 ∈ N.primeFactors) (h17_mem : 17 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4)
    (h_omega : N.primeFactors.card = 8)
    (hS17_prime19 : ∀ p ∈ ((N.primeFactors.erase 3).erase 7).erase 17, p.Prime ∧ 19 ≤ p) :
    4075916842980852077841736847121 ≤ ∏ p ∈ N.primeFactors, minPrimePower true p := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S := N.primeFactors.erase 3
  have h7_S : 7 ∈ S := Finset.mem_erase.mpr ⟨by decide, h7_mem⟩
  set S7 := S.erase 7
  have h17_S7 : 17 ∈ S7 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
  set S17 := S7.erase 17
  have h43_mem : p43 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h43, hN_ne⟩
  have h43_S17 : p43 ∈ S17 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩⟩
  set S43 := S17.erase p43
  have hS43_card4 : 4 ≤ S43.card := by
    rw [Finset.card_erase_of_mem h43_S17, Finset.card_erase_of_mem h17_S7,
      Finset.card_erase_of_mem h7_S, Finset.card_erase_of_mem h3_mem]
    omega
  have hprime43 : ∀ p ∈ S43, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have ⟨hpr, h19⟩ := hS17_prime19 p ha.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2.1
    have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
    have hne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, hne31, ha.1]⟩
  have h_split3717 :
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        ∏ p ∈ S17, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7),
      Finset.mul_prod_erase S7 (minPrimePower true) h17_S7,
      mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S (minPrimePower true) h7_S,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have h_split43 :
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17),
      Finset.mul_prod_erase S17 (minPrimePower true) h43_S17, h_split3717]
  by_cases h41 : 41 ∣ N
  · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
    have h41_S43 : 41 ∈ S43 :=
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩⟩
    set S41 := S43.erase 41
    have hS41_card3 : 3 ≤ S41.card := by rw [Finset.card_erase_of_mem h41_S43]; omega
    have h_split41 :
        minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
          minPrimePower true p43 * minPrimePower true 41 *
          ∏ p ∈ S41, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
      rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43),
        Finset.mul_prod_erase S43 (minPrimePower true) h41_S43, h_split43]
    by_cases h71 : 71 ∣ N
    · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
      have h71_S41 : 71 ∈ S41 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩⟩
      set S71 := S41.erase 71
      have hS71_card2 : 2 ≤ S71.card := by rw [Finset.card_erase_of_mem h71_S41]; omega
      have h_split71 :
          minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
            ∏ p ∈ S71, minPrimePower true p =
          ∏ p ∈ N.primeFactors, minPrimePower true p := by
        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
          minPrimePower true p43 * minPrimePower true 41),
          Finset.mul_prod_erase S41 (minPrimePower true) h71_S41, h_split41]
      by_cases h89 : 89 ∣ N
      · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
        have h89_S71 : 89 ∈ S71 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩⟩⟩
        set S89 := S71.erase 89
        have hS89_card1 : S89.card = 1 := by
          rw [Finset.card_erase_of_mem h89_S71, Finset.card_erase_of_mem h71_S41,
            Finset.card_erase_of_mem h41_S43, Finset.card_erase_of_mem h43_S17,
            Finset.card_erase_of_mem h17_S7, Finset.card_erase_of_mem h7_S,
            Finset.card_erase_of_mem h3_mem, h_omega]
        obtain ⟨q, hS89_eq⟩ := Finset.card_eq_one.mp hS89_card1
        have hq_S89 : q ∈ S89 := by simp [hS89_eq]
        have hprime89 :
            ∀ r ∈ S89, r.Prime ∧ 19 ≤ r ∧ r ∉ ([23, 31, 41, p43, 71, 89] : List ℕ) := by
          intro r hr
          have ha := Finset.mem_erase.mp hr
          have hb := Finset.mem_erase.mp ha.2
          have hc := Finset.mem_erase.mp hb.2
          have ⟨hpr, h19, hnot⟩ := hprime43 r hc.2
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hc.1, hnot.2.2, hb.1, ha.1⟩
        have h_split89 :
            minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
              minPrimePower true 89 * ∏ r ∈ S89, minPrimePower true r =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71),
            Finset.mul_prod_erase S71 (minPrimePower true) h89_S71, h_split71]
        have h_prod_S89_ge_q : minPrimePower true q ≤ ∏ r ∈ S89, minPrimePower true r := by
          rw [← Finset.mul_prod_erase S89 (minPrimePower true) hq_S89]
          have h_pos : 1 ≤ ∏ r ∈ S89.erase q, minPrimePower true r := by
            apply Finset.one_le_prod'
            intro r hr
            have hpr := (hprime89 r (Finset.mem_erase.mp hr).2).1
            exact le_trans (by decide : 1 ≤ 2 ^ 2)
              (le_trans (Nat.pow_le_pow_left hpr.two_le 2) (sq_le_minPrimePower true hpr.one_le))
          exact Nat.le_mul_of_pos_right _ (by omega)
        have h_euler_N :
            ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
              ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) * ((43 : ℚ) / 42) *
                ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88) *
                ∏ r ∈ S89, ((r : ℚ) / ((r : ℚ) - 1)) := by
          have h1 := Finset.mul_prod_erase S71 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S71
          have h2 := Finset.mul_prod_erase S41 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_S41
          have h3' := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S43
          have h4 := Finset.mul_prod_erase S17 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S17
          have h5' := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
          have h6 := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
          have h7' := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
          rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4
          rw [← h4] at h5'; rw [← h5'] at h6; rw [← h6] at h7'
          dsimp only at h7'
          simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h7'
          rw [← h7']; ring
        have h_S89_ge_one :
            ∀ r ∈ S89, ((r : ℚ) / ((r : ℚ) - 1)) ≤ ∏ t ∈ S89, ((t : ℚ) / ((t : ℚ) - 1)) := by
          intro r hr
          rw [← Finset.mul_prod_erase S89 (fun t => (t : ℚ) / ((t : ℚ) - 1)) hr]
          have h_ge1 : (1 : ℚ) ≤ ∏ t ∈ S89.erase r, ((t : ℚ) / ((t : ℚ) - 1)) := by
            have h_one : (1 : ℚ) = ∏ _t ∈ S89.erase r, (1 : ℚ) := Finset.prod_const_one.symm
            rw [h_one]
            apply Finset.prod_le_prod
            · intro _ _; norm_num
            · intro t ht
              have hpr := (hprime89 t (Finset.mem_erase.mp ht).2).1
              have ht2 : (2 : ℚ) ≤ (t : ℚ) := by exact_mod_cast hpr.two_le
              rw [le_div_iff₀ (by linarith)]; linarith
          have hr_pos : (0 : ℚ) ≤ (r : ℚ) / ((r : ℚ) - 1) := by
            have hpr := (hprime89 r hr).1
            have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hpr.two_le
            exact div_nonneg (by linarith) (by linarith)
          nlinarith
        have h_S89_ge265 : ∀ r ∈ S89, 265 ≤ r := by
          intro r hr
          have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
          rw [h_euler_N] at h_lt
          have hr_le := h_S89_ge_one r hr
          have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (hprime89 r hr).1.two_le
          have hr_hi :
              ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) * ((43 : ℚ) / 42) *
                ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88) *
                ((r : ℚ) / ((r : ℚ) - 1)) < (5023 : ℚ) / 2500 := by linarith
          have hr_hi' : (r : ℚ) / ((r : ℚ) - 1) <
              ((5023 : ℚ) / 2500) / (((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) *
                ((43 : ℚ) / 42) * ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88)) := by
            linarith
          rw [div_lt_iff₀ (by linarith)] at hr_hi'
          have hr_gt : (264 : ℚ) < (r : ℚ) := by linarith
          have : 264 < r := by exact_mod_cast hr_gt
          omega
        have h_euler_N_v3_4 :
            ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (1004420 : ℚ) / 500000 := by
          have hS89_sub : S89 ⊆ N.primeFactors := by
            intro r hr
            exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp hr).2).2).2).2).2).2).2
          refine euler_N_1b_7_17_43_v3_4 h_qpn h3 h7_mem h17_mem h43_mem h41_mem
            h71_mem h89_mem hv3_4 hS89_sub h_S89_ge265 (fun r hr => (hprime89 r hr).1) ?_
          let corr : ℕ → ℚ := fun p =>
            (p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)
          change ∏ p ∈ N.primeFactors, corr p =
            corr 3 * (corr 7 * (corr 17 * (corr p43 *
              (corr 41 * (corr 71 * (corr 89 * ∏ r ∈ S89, corr r))))))
          rw [Finset.mul_prod_erase S71 corr h89_S71,
            Finset.mul_prod_erase S41 corr h71_S41,
            Finset.mul_prod_erase S43 corr h41_S43,
            Finset.mul_prod_erase S17 corr h43_S17,
            Finset.mul_prod_erase S7 corr h17_S7,
            Finset.mul_prod_erase S corr h7_S,
            Finset.mul_prod_erase N.primeFactors corr h3_mem]
        rw [h_euler_N] at h_euler_N_v3_4
        have hq_le := h_S89_ge_one q hq_S89
        have hq_pr := (hprime89 q hq_S89).1
        have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
        have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
            ((1004420 : ℚ) / 500000) / (((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) *
              ((43 : ℚ) / 42) * ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88)) := by
          linarith
        rw [div_le_iff₀ (by linarith)] at hq_hi
        have hq_gt : (277 : ℚ) < (q : ℚ) := by linarith
        have hq_ge278 : 278 ≤ q := by
          have : 277 < q := by exact_mod_cast hq_gt
          omega
        have hq_le301 : q ≤ 301 := by
          have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
          have h_S_eq : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
              ((7 : ℚ) / 6) * ((17 : ℚ) / 16) * ((43 : ℚ) / 42) *
                ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88) *
                ((q : ℚ) / ((q : ℚ) - 1)) := by
            have h1 := Finset.mul_prod_erase S71 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S71
            have h2 := Finset.mul_prod_erase S41 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_S41
            have h3' := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S43
            have h4 := Finset.mul_prod_erase S17 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S17
            have h5' := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
            have h6 := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
            rw [show S71.erase 89 = S89 from rfl, hS89_eq, Finset.prod_singleton] at h1
            rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4
            rw [← h4] at h5'; rw [← h5'] at h6
            dsimp only at h6; simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h6
            rw [← h6]; ring
          rw [h_S_eq] at h_lo
          have hq_lo : (2 : ℚ) / ((121 / 81) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) * ((43 : ℚ) / 42) *
              ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88)) <
              (q : ℚ) / ((q : ℚ) - 1) := by linarith
          rw [lt_div_iff₀ (by linarith)] at hq_lo
          norm_num at hq_lo
          have hq_lt : (q : ℚ) < 302 := by linarith
          have : q < 302 := by exact_mod_cast hq_lt
          omega
        have hq_pow : 293 ^ 6 ≤ minPrimePower true q :=
          small_1b_7_17_43_ge293_pow6 q (List.mem_range.mpr (by omega))
            (primeCand_of_prime hq_pr (by omega)) hq_ge278
            (fun h => absurd (h ▸ hq_pr) (by decide))
            (fun h => absurd (h ▸ hq_pr) (by decide))
        have h_nat :
            4075916842980852077841736847121 ≤
              minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                minPrimePower true 89 * 293 ^ 6 := by decide
        calc 4075916842980852077841736847121
            ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                minPrimePower true 89 * 293 ^ 6 := h_nat
          _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                minPrimePower true 89 * ∏ r ∈ S89, minPrimePower true r :=
              Nat.mul_le_mul_left _ (le_trans hq_pow h_prod_S89_ge_q)
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split89
      · have hS71_card_eq2 : S71.card = 2 := by
          rw [Finset.card_erase_of_mem h71_S41, Finset.card_erase_of_mem h41_S43,
            Finset.card_erase_of_mem h43_S17, Finset.card_erase_of_mem h17_S7,
            Finset.card_erase_of_mem h7_S, Finset.card_erase_of_mem h3_mem, h_omega]
        have hprime :
            ∀ p ∈ S71, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 71, 89] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have hb := Finset.mem_erase.mp ha.2
          have ⟨hpr, h19, hnot⟩ := hprime43 p hb.2
          have hp_dvd :=
            (Nat.mem_primeFactors.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp hb.2).2).2).2).2).2.1
          have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hb.1, hnot.2.2, ha.1, hp_ne89⟩
        obtain ⟨q0, r0, hqr_ne, hS71_eq⟩ := Finset.card_eq_two.mp hS71_card_eq2
        have hq0_S71 : q0 ∈ S71 := by simp [hS71_eq]
        have hr0_S71 : r0 ∈ S71 := by simp [hS71_eq]
        have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
        have h_S_eq : ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((7 : ℚ) / 6) * ((17 : ℚ) / 16) * ((43 : ℚ) / 42) *
              ((41 : ℚ) / 40) * ((71 : ℚ) / 70) *
              (((q0 : ℚ) / ((q0 : ℚ) - 1)) * ((r0 : ℚ) / ((r0 : ℚ) - 1))) := by
          have h1 := Finset.mul_prod_erase S41 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_S41
          have h2 := Finset.mul_prod_erase S43 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S43
          have h3' := Finset.mul_prod_erase S17 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h43_S17
          have h4 := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
          have h5' := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
          rw [show S41.erase 71 = S71 from rfl, hS71_eq, Finset.prod_pair hqr_ne] at h1
          rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4; rw [← h4] at h5'
          dsimp only at h5'; simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h5'
          rw [← h5']; ring
        rw [h_S_eq] at h_lo
        have h_lt167 : q0 < 167 ∨ r0 < 167 := by
          by_contra hge
          push Not at hge
          have hq_le : (q0 : ℚ) / ((q0 : ℚ) - 1) ≤ (167 : ℚ) / 166 := by
            have h := euler_factor_le_of_le (by decide : 2 ≤ 167) hge.1
            norm_num at h ⊢; exact h
          have hr_le : (r0 : ℚ) / ((r0 : ℚ) - 1) ≤ (167 : ℚ) / 166 := by
            have h := euler_factor_le_of_le (by decide : 2 ≤ 167) hge.2
            norm_num at h ⊢; exact h
          have hr_nn : (0 : ℚ) ≤ (r0 : ℚ) / ((r0 : ℚ) - 1) := by
            have : (2 : ℚ) ≤ (r0 : ℚ) := by exact_mod_cast (hprime r0 hr0_S71).1.two_le
            exact div_nonneg (by linarith) (by linarith)
          have hprod_le : ((q0 : ℚ) / ((q0 : ℚ) - 1)) * ((r0 : ℚ) / ((r0 : ℚ) - 1)) ≤
              ((167 : ℚ) / 166) * ((167 : ℚ) / 166) :=
            mul_le_mul hq_le hr_le hr_nn (by norm_num)
          linarith
        have h_pow_lt167 : ∀ p ∈ S71, p < 167 → 67 ^ 4 ≤ minPrimePower true p := by
          intro p hp hlt
          have ⟨hpr, h19, hnot⟩ := hprime p hp
          exact checkSmallBelowExcl_sound true 19 (67 ^ 4) [] [23, 31, 41, p43, 71, 89] 167
            (by decide) p hlt (primeCand_of_prime hpr (by omega)) h19 (by simp) hnot
        have h_pow_ge167sq : ∀ p ∈ S71, 167 ^ 2 ≤ minPrimePower true p := by
          intro p hp
          by_cases hlt : p < 167
          · exact le_trans (by decide : 167 ^ 2 ≤ 67 ^ 4) (h_pow_lt167 p hp hlt)
          · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
              (sq_le_minPrimePower true (hprime p hp).1.one_le)
        have h_S71_ge : 67 ^ 4 * 167 ^ 2 ≤ ∏ p ∈ S71, minPrimePower true p := by
          rw [hS71_eq, Finset.prod_pair hqr_ne]
          rcases h_lt167 with hq | hr
          · exact Nat.mul_le_mul (h_pow_lt167 q0 hq0_S71 hq) (h_pow_ge167sq r0 hr0_S71)
          · rw [mul_comm (minPrimePower true q0)]
            exact Nat.mul_le_mul (h_pow_lt167 r0 hr0_S71 hr) (h_pow_ge167sq q0 hq0_S71)
        calc 4075916842980852077841736847121
            ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                (67 ^ 4 * 167 ^ 2) := by decide
          _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                ∏ p ∈ S71, minPrimePower true p := Nat.mul_le_mul_left _ h_S71_ge
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split71
    · have hcard : W_3_89_list.toFinset.card ≤ S41.card := by
        rw [W_3_89_card]; omega
      have hprime :
          ∀ p ∈ S41, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 71] : List ℕ) := by
        intro p hp
        have ha := Finset.mem_erase.mp hp
        have ⟨hpr, h19, hnot⟩ := hprime43 p ha.2
        have hp_dvd :=
          (Nat.mem_primeFactors.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp ha.2).2).2).2).2).2.1
        have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
        exact ⟨hpr, h19, hnot.1, hnot.2.1, ha.1, hnot.2.2, hp_ne71⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
          hcard hprime W_3_89_le small_1b_7_17_43_41_no71
      calc 4075916842980852077841736847121
          ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true p43 * minPrimePower true 41 *
              ∏ p ∈ W_3_89_list.toFinset, minPrimePower true p := prod_1b_7_17_43_41_no71
        _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true p43 * minPrimePower true 41 *
              ∏ p ∈ S41, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split41
  · have hcard : W_4_no41_list.toFinset.card ≤ S43.card := by
      rw [W_4_no41_card]; omega
    have hprime : ∀ p ∈ S43, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) := by
      intro p hp
      have ⟨hpr, h19, hnot⟩ := hprime43 p hp
      have hp_dvd :=
        (Nat.mem_primeFactors.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp hp).2).2).2).2).2.1
      have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hpr, h19, hnot.1, hnot.2.1, hp_ne41, hnot.2.2⟩
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
        hcard hprime W_4_no41_le small_43_no41_ge
    calc 4075916842980852077841736847121
        ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 *
            ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_1b_7_17_43_no41
      _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p :=
          Nat.mul_le_mul_left _ h_sub
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split43

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
