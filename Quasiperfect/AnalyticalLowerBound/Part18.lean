import Quasiperfect.AnalyticalLowerBound.Part17

/-!
# Analytical Lower Bound — Part 18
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

lemma subcase_1aiii_no67_tau {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : ¬(67 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (h_tau : 19845 ≤ N.divisors.card) (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23)
    (hall : ∀ p ∈ N.primeFactors, N.factorization p = minPrimeExp true p) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hS_card_eq : S.card = 5 := by
    rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
  have h_split35 :
      minPrimePower true 3 * minPrimePower true 5 * ∏ p ∈ S, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc, Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have hS_not_excl : ∀ p ∈ S, p ∉ ([23, 31, p43, 67] : List ℕ) := by
    intro p hp
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
    have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
    have hne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
    have hne67 : p ≠ 67 := fun heq => h67 (heq ▸ hp_dvd)
    simp [hne23, hne31, hne43, hne67]
  have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
  have h_hi :=
    abundancy_v3_eq_4_euler_upper h_qpn h3 h3_mem h5_mem hv3_4 h_omega7 hS_prime19
  let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
  have hf_nn : ∀ p, 2 ≤ p → (0 : ℚ) ≤ f p := by
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    exact div_nonneg (by linarith) (by linarith)
  have h_tau_split :
      N.divisors.card = 35 * ∏ p ∈ S, (N.factorization p + 1) := by
    rw [card_divisors_eq_prod_primeFactors hN_ne,
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
      ← Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
      hv3_4, hv5_6]
    ring
  have h_prod_gt : 5 * 3 ^ (5 - 1) < ∏ p ∈ S, (N.factorization p + 1) := by omega
  rcases exists_two_exp_ge_four_or_one_ge_six_of_prod_gt h_qpn (by decide) hS_card_eq h_prod_gt
    with ⟨q, hq_S, hq_ge6⟩ | ⟨q1, hq1_S, q2, hq2_S, hne12, hq1_ge4, hq2_ge4⟩
  · have hq_mem : q ∈ N.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S).2).2
    have hq_exp6 : 6 ≤ minPrimeExp true q := by rw [← hall q hq_mem]; exact hq_ge6
    by_cases h47 : 47 ∣ N
    · have h47_mem : 47 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h47, hN_ne⟩
      have h47_S : 47 ∈ S :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h47_mem⟩⟩
      set S47 := S.erase 47
      have hS47_card : S47.card = 4 := by rw [Finset.card_erase_of_mem h47_S, hS_card_eq]
      by_cases h41 : 41 ∣ N
      · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
        have h41_S47 : 41 ∈ S47 :=
          Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
        set S_rem := S47.erase 41
        have hcard : W_3_89_list.toFinset.card ≤ S_rem.card := by
          rw [W_3_89_card, Finset.card_erase_of_mem h41_S47, hS47_card]
        have hprime :
            ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 47, 67] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have hb := Finset.mem_erase.mp ha.2
          have ⟨hpr, h19, _⟩ := hS_prime19 p hb.2
          have hnot := hS_not_excl p hb.2
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, ha.1, hnot.2.2.1, hb.1, hnot.2.2.2⟩
        have h_euler_rem :
            ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (3696928 : ℚ) / 3613125 := by
          have ha := Finset.mul_prod_erase S47 f h41_S47
          have hb := Finset.mul_prod_erase S f h47_S
          have hc := Finset.mul_prod_erase S1 f h5_S1
          rw [← ha] at hb; rw [← hb] at hc
          change ∏ p ∈ S1, f p ≤ (669443 : ℚ) / 500000 at h_hi
          rw [← hc] at h_hi
          simp only [f] at h_hi ⊢
          linarith
        have h_prod_le :
            (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true 47) * ∏ p ∈ S_rem, minPrimePower true p ≤ N := by
          calc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                  minPrimePower true 47) * ∏ p ∈ S_rem, minPrimePower true p
              = minPrimePower true 3 * minPrimePower true 5 *
                  (minPrimePower true 47 * (minPrimePower true 41 *
                    ∏ p ∈ S_rem, minPrimePower true p)) := by ring
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [Finset.mul_prod_erase S47 (minPrimePower true) h41_S47,
                  Finset.mul_prod_erase S (minPrimePower true) h47_S, h_split35]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        exact upper_euler_bound_of_fixed (P₀ := 240) h_prod_le (by decide) (by decide)
          (by decide) (by decide) (by decide) W_3_89_nodup hcard hprime h_euler_rem
          W_no67_47_41_winner_le small_no67_47_41_upper cutoff_no67_47_41_upper
          bound_no67_47_41_nat
      · have hcard : W_4_no41_list.toFinset.card ≤ S47.card := by
          rw [W_4_no41_card, hS47_card]
        have hprime :
            ∀ p ∈ S47, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 47, 67] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have ⟨hpr, h19, _⟩ := hS_prime19 p ha.2
          have hnot := hS_not_excl p ha.2
          have hp_dvd :=
            (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
          have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hp_ne41, hnot.2.2.1, ha.1, hnot.2.2.2⟩
        have h_euler_rem :
            (29808 : ℚ) / 28435 ≤ ∏ p ∈ S47, ((p : ℚ) / ((p : ℚ) - 1)) := by
          have hb := Finset.mul_prod_erase S f h47_S
          have hc := Finset.mul_prod_erase S1 f h5_S1
          rw [← hb] at hc
          change (2 : ℚ) < ((121 : ℚ) / 81) * ∏ p ∈ S1, f p at h_lo
          rw [← hc] at h_lo
          simp only [f] at h_lo ⊢
          linarith
        have h_prod_le :
            (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 47) *
              ∏ p ∈ S47, minPrimePower true p ≤ N := by
          calc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 47) *
                  ∏ p ∈ S47, minPrimePower true p
              = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
                  Finset.mul_prod_erase S (minPrimePower true) h47_S, h_split35]
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        exact lower_euler_bound_of_fixed (P₀ := 240) h_prod_le (by decide) (by decide)
          (by decide) (by decide) W_4_no41_nodup hcard hprime h_euler_rem
          W_no67_47_no41_winner_le small_no67_47_no41_lag cutoff_no67_47_no41_lag
          bound_no67_47_no41_nat
    · by_cases h59 : 59 ∣ N
      · have h59_mem : 59 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h59, hN_ne⟩
        have h59_S : 59 ∈ S :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h59_mem⟩⟩
        set S59 := S.erase 59
        have hS59_card : S59.card = 4 := by rw [Finset.card_erase_of_mem h59_S, hS_card_eq]
        by_cases h41 : 41 ∣ N
        · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
          have h41_S59 : 41 ∈ S59 :=
            Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
          set S_rem := S59.erase 41
          have hSrem_card : S_rem.card = 3 := by
            rw [Finset.card_erase_of_mem h41_S59, hS59_card]
          have h_split59_41 :
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true 59 * ∏ p ∈ S_rem, minPrimePower true p =
              ∏ p ∈ N.primeFactors, minPrimePower true p := by
            calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 59 * ∏ p ∈ S_rem, minPrimePower true p
                = minPrimePower true 3 * minPrimePower true 5 *
                    (minPrimePower true 59 * (minPrimePower true 41 *
                      ∏ p ∈ S_rem, minPrimePower true p)) := by ring
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                  rw [Finset.mul_prod_erase S59 (minPrimePower true) h41_S59,
                    Finset.mul_prod_erase S (minPrimePower true) h59_S, h_split35]
          by_cases h71 : 71 ∣ N
          · have h71_mem : 71 ∈ N.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
            have h71_rem : 71 ∈ S_rem :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
            set S2 := S_rem.erase 71
            have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h71_rem, hSrem_card]
            by_cases h89 : 89 ∣ N
            · have h89_mem : 89 ∈ N.primeFactors :=
                Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
              have h89_S2 : 89 ∈ S2 :=
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                    Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩⟩
              set S1' := S2.erase 89
              have hS1'_card : S1'.card = 1 := by rw [Finset.card_erase_of_mem h89_S2, hS2_card]
              obtain ⟨u, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
              have hu_S1' : u ∈ S1' := by simp [hS1'_eq]
              have hu_S2 : u ∈ S2 := (Finset.mem_erase.mp hu_S1').2
              have hu_rem : u ∈ S_rem := (Finset.mem_erase.mp hu_S2).2
              have hu_S59 : u ∈ S59 := (Finset.mem_erase.mp hu_rem).2
              have hu_S : u ∈ S := (Finset.mem_erase.mp hu_S59).2
              have hu_mem : u ∈ N.primeFactors :=
                (Finset.mem_erase.mp (Finset.mem_erase.mp hu_S).2).2
              have hu_pr := (hS_prime19 u hu_S).1
              have hT_sub : ([3, 5, 41, 59, 71, 89] : List ℕ).toFinset ⊆ N.primeFactors := by
                intro x hx
                simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
                · exact h3_mem
                · exact h5_mem
                · exact h41_mem
                · exact h59_mem
                · exact h71_mem
                · exact h89_mem
              have hu_notT : u ∉ ([3, 5, 41, 59, 71, 89] : List ℕ).toFinset := by
                have hne89 : u ≠ 89 := (Finset.mem_erase.mp hu_S1').1
                have hne71 : u ≠ 71 := (Finset.mem_erase.mp hu_S2).1
                have hne41 : u ≠ 41 := (Finset.mem_erase.mp hu_rem).1
                have hne59 : u ≠ 59 := (Finset.mem_erase.mp hu_S59).1
                have hne5 : u ≠ 5 := (Finset.mem_erase.mp hu_S).1
                have hne3 : u ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_S).2).1
                simp [hne3, hne5, hne41, hne59, hne71, hne89]
              have hu_gt167 :=
                prime_gt_of_euler_ceiling_div_3 h_qpn h3 (T := [3, 5, 41, 59, 71, 89])
                  (q_max := 167) (by decide) (by decide) (by decide) (by decide) hT_sub
                  ceil_no67_59_41_71_89_167_nat u hu_mem hu_notT
              have hu_168 : 168 ≤ u := Nat.succ_le_of_lt hu_gt167
              have hu_pow_ge : 239 ^ 2 ≤ minPrimePower true u := by
                by_cases hlt : u < 239
                · exact checkSmallBelowExcl_sound true 168 57121 [] [] 239
                    small_no67_59_41_ge239 u hlt
                    (primeCand_of_prime hu_pr (Nat.le_trans (by decide) hu_168))
                    hu_168 (by simp) (by simp)
                · exact le_trans (Nat.pow_le_pow_left (Nat.le_of_not_lt hlt) 2)
                    (sq_le_minPrimePower true hu_pr.one_le)
              have h_split :
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 59 * minPrimePower true 71 * minPrimePower true 89 *
                    minPrimePower true u = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                have hS2_prod : minPrimePower true 89 * minPrimePower true u =
                    ∏ p ∈ S2, minPrimePower true p := by
                  rw [← Finset.mul_prod_erase S2 (minPrimePower true) h89_S2,
                    show S2.erase 89 = S1' from rfl, hS1'_eq, Finset.prod_singleton]
                calc minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                        minPrimePower true 59 * minPrimePower true 71 * minPrimePower true 89 *
                        minPrimePower true u
                    = minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                        minPrimePower true 59 *
                        (minPrimePower true 71 *
                          (minPrimePower true 89 * minPrimePower true u)) := by ring
                  _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                      rw [hS2_prod, Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem,
                        h_split59_41]
              calc 119713742078038346977614370919309
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true 59 * minPrimePower true 71 * minPrimePower true 89 *
                      (239 ^ 2) := by decide
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true 59 * minPrimePower true 71 * minPrimePower true 89 *
                      minPrimePower true u := Nat.mul_le_mul_left _ hu_pow_ge
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
            · have hcard : W_2_167_list.toFinset.card ≤ S2.card := by
                rw [W_2_167_card, hS2_card]
              have hprime :
                  ∀ p ∈ S2, p.Prime ∧ 19 ≤ p ∧
                    p ∉ ([23, 31, 41, p43, 59, 67, 71, 89] : List ℕ) := by
                intro p hp
                have ha := Finset.mem_erase.mp hp
                have hb := Finset.mem_erase.mp ha.2
                have hc := Finset.mem_erase.mp hb.2
                have ⟨hpr, h19, _⟩ := hS_prime19 p hc.2
                have hnot := hS_not_excl p hc.2
                have hp_dvd :=
                  (Nat.mem_primeFactors.mp
                    (Finset.mem_erase.mp (Finset.mem_erase.mp hc.2).2).2).2.1
                have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
                exact ⟨hpr, h19, hnot.1, hnot.2.1, hb.1, hnot.2.2.1, hc.1, hnot.2.2.2,
                  ha.1, hp_ne89⟩
              have h_sub :=
                prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide)
                  (by decide) hcard hprime W_2_167_le small_no67_59_41_71_no89_ge
              have h_split :
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 59 * minPrimePower true 71 *
                    ∏ p ∈ S2, minPrimePower true p =
                  ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 *
                  minPrimePower true 41 * minPrimePower true 59),
                  Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem, h_split59_41]
              calc 119713742078038346977614370919309
                  ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true 59 * minPrimePower true 71 *
                      ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p := by decide
                _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                      minPrimePower true 59 * minPrimePower true 71 *
                      ∏ p ∈ S2, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
          · have hcard : W_3_89_list.toFinset.card ≤ S_rem.card := by
              rw [W_3_89_card, hSrem_card]
            have hprime :
                ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧
                  p ∉ ([23, 31, 41, p43, 59, 67, 71] : List ℕ) := by
              intro p hp
              have ha := Finset.mem_erase.mp hp
              have hb := Finset.mem_erase.mp ha.2
              have ⟨hpr, h19, _⟩ := hS_prime19 p hb.2
              have hnot := hS_not_excl p hb.2
              have hp_dvd :=
                (Nat.mem_primeFactors.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hb.2).2).2).2.1
              have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h19, hnot.1, hnot.2.1, ha.1, hnot.2.2.1, hb.1, hnot.2.2.2, hp_ne71⟩
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide)
                (by decide) hcard hprime W_3_89_le small_no67_59_41_no71_ge
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 59 *
                    ∏ p ∈ W_3_89_list.toFinset, minPrimePower true p := by decide
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                    minPrimePower true 59 * ∏ p ∈ S_rem, minPrimePower true p :=
                  Nat.mul_le_mul_left _ h_sub
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split59_41
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · have hcard : W_4_no41_list.toFinset.card ≤ S59.card := by
            rw [W_4_no41_card, hS59_card]
          have hprime :
              ∀ p ∈ S59, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 59, 67] : List ℕ) := by
            intro p hp
            have ha := Finset.mem_erase.mp hp
            have ⟨hpr, h19, _⟩ := hS_prime19 p ha.2
            have hnot := hS_not_excl p ha.2
            have hp_dvd :=
              (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
            have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hpr, h19, hnot.1, hnot.2.1, hp_ne41, hnot.2.2.1, ha.1, hnot.2.2.2⟩
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide)
              (by decide) hcard hprime W_4_no41_le small_no67_59_no41_ge
          have h_split :
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 59 *
                ∏ p ∈ S59, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
            rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
              Finset.mul_prod_erase S (minPrimePower true) h59_S, h_split35]
          calc 119713742078038346977614370919309
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 59 *
                  ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 59 *
                  ∏ p ∈ S59, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · have ⟨hq_pr, hq_19, _⟩ := hS_prime19 q hq_S
        have hq_not := hS_not_excl q hq_S
        have hq_dvd := (Nat.mem_primeFactors.mp hq_mem).2.1
        have hq_ne47 : q ≠ 47 := fun heq => h47 (heq ▸ hq_dvd)
        have hq_ne59 : q ≠ 59 := fun heq => h59 (heq ▸ hq_dvd)
        have hq_not' : q ∉ ([23, 31, p43, 47, 59, 67] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
          exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2.1, hq_ne47, hq_ne59, hq_not.2.2.2⟩
        have hq_pow_ge : 61 ^ 6 ≤ minPrimePower true q := by
          by_cases hlt : q < 61
          · exact small_exp6_ge_61_pow6 q (List.mem_range.mpr hlt)
              (primeCand_of_prime hq_pr (by omega)) hq_19 hq_not' hq_exp6
          · exact le_trans (Nat.pow_le_pow_left (by omega) 6)
              (Nat.pow_le_pow_right hq_pr.one_le hq_exp6)
        set Sq := S.erase q
        have hcard : W_43_list.toFinset.card ≤ Sq.card := by
          rw [W_43_card, Finset.card_erase_of_mem hq_S, hS_card_eq]
        have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p := fun p hp =>
          ⟨(hS_prime19 p (Finset.mem_erase.mp hp).2).1,
            (hS_prime19 p (Finset.mem_erase.mp hp).2).2.1⟩
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff (P₀ := 168) (by decide) (by decide) (by decide) hcard
            hprime W_43_le small_43_ge
        have h_split :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
              ∏ p ∈ Sq, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
            Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split35]
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * (61 ^ 6) *
                ∏ p ∈ W_43_list.toFinset, minPrimePower true p := by decide
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
                ∏ p ∈ Sq, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hq1_mem : q1 ∈ N.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hq1_S).2).2
    have hq2_mem : q2 ∈ N.primeFactors :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp hq2_S).2).2
    have hq1_exp4 : 4 ≤ minPrimeExp true q1 := by rw [← hall q1 hq1_mem]; exact hq1_ge4
    have hq2_exp4 : 4 ≤ minPrimeExp true q2 := by rw [← hall q2 hq2_mem]; exact hq2_ge4
    have h_ge83_of_ne79 : ∀ p ∈ S, p ≠ 79 → 4 ≤ minPrimeExp true p → 83 ^ 4 ≤ minPrimePower true p := by
      intro p hp hp79 hp4
      have ⟨hpr, h19, _⟩ := hS_prime19 p hp
      have hnot := hS_not_excl p hp
      have hnot' : p ∉ ([23, 31, p43, 67, 79] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
        exact ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hp79⟩
      by_cases hlt : p < 83
      · exact checkExpGeFourPowerBelow_sound 19 (83 ^ 4) [23, 31, p43, 67, 79] 83
          exp_ge_four_power_below_83 p hlt (primeCand_of_prime hpr (by omega)) h19 hnot' hp4
      · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
          (Nat.pow_le_pow_right hpr.one_le hp4)
    set Sq1 := S.erase q1
    have hq2_Sq1 : q2 ∈ Sq1 := Finset.mem_erase.mpr ⟨hne12.symm, hq2_S⟩
    set Srem3 := Sq1.erase q2
    have hcard : W_3_41_list.toFinset.card ≤ Srem3.card := by
      rw [W_3_41_card, Finset.card_erase_of_mem hq2_Sq1, Finset.card_erase_of_mem hq1_S,
        hS_card_eq]
    have hprime : ∀ p ∈ Srem3, p.Prime ∧ 19 ≤ p := fun p hp =>
      ⟨(hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1,
        (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1⟩
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff (P₀ := 90) (by decide) (by decide) (by decide) hcard
        hprime W_3_41_le small_3_41_ge
    have h_split :
        minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q1 *
          minPrimePower true q2 * ∏ p ∈ Srem3, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p := by
      rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q1),
        Finset.mul_prod_erase Sq1 (minPrimePower true) hq2_Sq1,
        mul_assoc (minPrimePower true 3 * minPrimePower true 5),
        Finset.mul_prod_erase S (minPrimePower true) hq1_S, h_split35]
    by_cases h1_79 : q1 = 79
    · have hq2_pow := h_ge83_of_ne79 q2 hq2_S (by omega) hq2_exp4
      rw [h1_79] at h_split
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 * (83 ^ 4) *
              ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := prod_W_om7_two_exp4_79
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 *
              minPrimePower true q2 * ∏ p ∈ Srem3, minPrimePower true p :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hq2_pow) h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · by_cases h2_79 : q2 = 79
      · have hq1_pow := h_ge83_of_ne79 q1 hq1_S h1_79 hq1_exp4
        rw [h2_79] at h_split
        have h_split' :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 *
              minPrimePower true q1 * ∏ p ∈ Srem3, minPrimePower true p =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [← h_split]; ring
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 * (83 ^ 4) *
                ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := prod_W_om7_two_exp4_79
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 79 *
                minPrimePower true q1 * ∏ p ∈ Srem3, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1_pow) h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split'
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · have hq1_pow := h_ge83_of_ne79 q1 hq1_S h1_79 hq1_exp4
        have hq2_pow := h_ge83_of_ne79 q2 hq2_S h2_79 hq2_exp4
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * (83 ^ 4) * (83 ^ 4) *
                ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := prod_W_om7_two_exp4_83
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q1 *
                minPrimePower true q2 * ∏ p ∈ Srem3, minPrimePower true p :=
              Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1_pow) hq2_pow) h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
