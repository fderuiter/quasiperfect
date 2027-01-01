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

set_option maxHeartbeats 800000 in
lemma subcase_1aiii_no67_tau {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : ¬(67 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (h_tau : 25515 ≤ N.divisors.card) (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23)
    (hall : ∀ p ∈ N.primeFactors, N.factorization p = minPrimeExp true p) :
    2875229984422060080513468613367977 ≤ N := by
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
  have h_tau_split :
      N.divisors.card = 35 * ∏ p ∈ S, (N.factorization p + 1) := by
    rw [card_divisors_eq_prod_primeFactors hN_ne,
      ← Finset.mul_prod_erase N.primeFactors (fun p => N.factorization p + 1) h3_mem,
      ← Finset.mul_prod_erase S1 (fun p => N.factorization p + 1) h5_S1,
      hv3_4, hv5_6]
    ring
  have h_prod_ge : 729 ≤ ∏ p ∈ S, (N.factorization p + 1) := by omega
  have h_pow79 : ∀ x ∈ S, 4 ≤ N.factorization x → 79 ^ 4 ≤ minPrimePower true x := by
    intro x hx hx4
    have hx_mem : x ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
    have hx_exp4 : 4 ≤ minPrimeExp true x := by rw [← hall x hx_mem]; exact hx4
    have ⟨hx_pr, hx_19, _⟩ := hS_prime19 x hx
    by_cases hlt : x < 79
    · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, p43, 67] 79
        exp_ge_four_power_below_79 x hlt (primeCand_of_prime hx_pr (by omega))
        hx_19 (hS_not_excl x hx) hx_exp4
    · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
        (Nat.pow_le_pow_right hx_pr.one_le hx_exp4)
  rcases exists_tau_729_cases h_qpn hS_card_eq h_prod_ge
    with ⟨q, hq_S, hq_ge8⟩ | ⟨q1, hq1_S, q2, hq2_S, hne12, hq1_ge6, hq2_ge4⟩
      | ⟨q1, hq1_S, q2, hq2_S, q3, hq3_S, hne12, hne13, hne23, hq1_ge4, hq2_ge4, hq3_ge4⟩
  · have hq_mem : q ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S).2).2
    have hq_exp8 : 8 ≤ minPrimeExp true q := by rw [← hall q hq_mem]; exact hq_ge8
    have ⟨hq_pr, hq_19, _⟩ := hS_prime19 q hq_S
    have hq_pow : 73 ^ 8 ≤ minPrimePower true q := by
      by_cases hlt : q < 73
      · exact exp_ge_eight_power_below_73 q (List.mem_range.mpr hlt)
          (primeCand_of_prime hq_pr (by omega)) hq_19 (hS_not_excl q hq_S) hq_exp8
      · exact le_trans (Nat.pow_le_pow_left (by omega) 8)
          (Nat.pow_le_pow_right hq_pr.one_le hq_exp8)
    set Sq := S.erase q
    have hcard : W_43_list.toFinset.card ≤ Sq.card := by
      rw [W_43_card, Finset.card_erase_of_mem hq_S, hS_card_eq]
    have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p := fun p hp =>
      ⟨(hS_prime19 p (Finset.mem_erase.mp hp).2).1,
        (hS_prime19 p (Finset.mem_erase.mp hp).2).2.1⟩
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff (P₀ := 168) (by decide) (by decide) (by decide) hcard
        hprime W_43_le small_43_ge
    calc 2875229984422060080513468613367977
        ≤ minPrimePower true 3 * minPrimePower true 5 * (73 ^ 8) *
            ∏ p ∈ W_43_list.toFinset, minPrimePower true p := by decide
      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q *
            ∏ p ∈ Sq, minPrimePower true p :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow) h_sub
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
            Finset.mul_prod_erase S (minPrimePower true) hq_S, h_split35]
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hq1_mem : q1 ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hq1_S).2).2
    have hq1_exp6 : 6 ≤ minPrimeExp true q1 := by rw [← hall q1 hq1_mem]; exact hq1_ge6
    have ⟨hq1_pr, hq1_19, _⟩ := hS_prime19 q1 hq1_S
    have hq1_not : q1 ∉ ([23, 31, p43] : List ℕ) := by
      have hnot := hS_not_excl q1 hq1_S
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hnot.1, hnot.2.1, hnot.2.2.1⟩
    have hq1_pow : 47 ^ 6 ≤ minPrimePower true q1 := by
      by_cases hlt : q1 < 47
      · exact exp_ge_six_power_below_47 q1 (List.mem_range.mpr hlt)
          (primeCand_of_prime hq1_pr (by omega)) hq1_19 hq1_not hq1_exp6
      · exact le_trans (Nat.pow_le_pow_left (by omega) 6)
          (Nat.pow_le_pow_right hq1_pr.one_le hq1_exp6)
    have hq2_pow := h_pow79 q2 hq2_S hq2_ge4
    set Sq1 := S.erase q1
    have hq2_Sq1 : q2 ∈ Sq1 := Finset.mem_erase.mpr ⟨hne12.symm, hq2_S⟩
    set Srem3 := Sq1.erase q2
    have hcard : W_3_41_list.toFinset.card ≤ Srem3.card := by
      rw [W_3_41_card, Finset.card_erase_of_mem hq2_Sq1, Finset.card_erase_of_mem hq1_S, hS_card_eq]
    have hprime : ∀ p ∈ Srem3, p.Prime ∧ 19 ≤ p := fun p hp =>
      ⟨(hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1,
        (hS_prime19 p (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1⟩
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff (P₀ := 90) (by decide) (by decide) (by decide) hcard
        hprime W_3_41_le small_3_41_ge
    calc 2875229984422060080513468613367977
        ≤ minPrimePower true 3 * minPrimePower true 5 * (47 ^ 6) * (79 ^ 4) *
            ∏ p ∈ W_3_41_list.toFinset, minPrimePower true p := by decide
      _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q1 *
            minPrimePower true q2 * ∏ p ∈ Srem3, minPrimePower true p :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1_pow) hq2_pow) h_sub
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true q1),
            Finset.mul_prod_erase Sq1 (minPrimePower true) hq2_Sq1,
            mul_assoc (minPrimePower true 3 * minPrimePower true 5),
            Finset.mul_prod_erase S (minPrimePower true) hq1_S, h_split35]
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hq1_pow := h_pow79 q1 hq1_S hq1_ge4
    have hq2_pow := h_pow79 q2 hq2_S hq2_ge4
    have hq3_pow := h_pow79 q3 hq3_S hq3_ge4
    set Sq1 := S.erase q1
    have hq2_Sq1 : q2 ∈ Sq1 := Finset.mem_erase.mpr ⟨hne12.symm, hq2_S⟩
    set Sq2 := Sq1.erase q2
    have hq3_Sq2 : q3 ∈ Sq2 :=
      Finset.mem_erase.mpr ⟨hne23.symm, Finset.mem_erase.mpr ⟨hne13.symm, hq3_S⟩⟩
    set Srem2 := Sq2.erase q3
    have hSrem2_card : Srem2.card = 2 := by
      rw [Finset.card_erase_of_mem hq3_Sq2, Finset.card_erase_of_mem hq2_Sq1,
        Finset.card_erase_of_mem hq1_S, hS_card_eq]
    obtain ⟨u, v, huv, hSrem2_eq⟩ := exists_pair_of_card_two hSrem2_card
    have h_pow41 : ∀ x ∈ S, 41 ^ 2 ≤ minPrimePower true x := by
      intro x hx
      have ⟨hx_pr, hx_19, _⟩ := hS_prime19 x hx
      by_cases hlt : x < 41
      · exact checkSmallBelowExcl_sound true 19 (41 ^ 2) [] [23, 31, p43, 67] 41
          (by decide) x hlt (primeCand_of_prime hx_pr (by omega)) hx_19 (by simp)
          (hS_not_excl x hx)
      · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
          (sq_le_minPrimePower true hx_pr.one_le)
    have hu_S : u ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp (by simp [hSrem2_eq] : u ∈ Srem2)).2).2).2
    have hv_S : v ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp
      (Finset.mem_erase.mp (by simp [hSrem2_eq] : v ∈ Srem2)).2).2).2
    calc 2875229984422060080513468613367977
        ≤ minPrimePower true 3 * minPrimePower true 5 *
            (79 ^ 4 * (79 ^ 4 * (79 ^ 4 * (41 ^ 2 * 41 ^ 2)))) := by decide
      _ ≤ minPrimePower true 3 * minPrimePower true 5 *
            (minPrimePower true q1 * (minPrimePower true q2 *
              (minPrimePower true q3 * (minPrimePower true u * minPrimePower true v)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hq1_pow (Nat.mul_le_mul hq2_pow
            (Nat.mul_le_mul hq3_pow (Nat.mul_le_mul (h_pow41 u hu_S) (h_pow41 v hv_S)))))
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [← Finset.prod_pair (ne_of_lt huv), ← hSrem2_eq,
            Finset.mul_prod_erase Sq2 (minPrimePower true) hq3_Sq2,
            Finset.mul_prod_erase Sq1 (minPrimePower true) hq2_Sq1,
            Finset.mul_prod_erase S (minPrimePower true) hq1_S, h_split35]
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

set_option maxHeartbeats 800000 in
lemma subcase_1aiii_no67_v3_12 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : ¬(p43 ∣ N)) (h67 : ¬(67 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hv3_ge12 : 12 ≤ N.factorization 3) (h_omega7 : N.primeFactors.card = 7)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23)
    (h_exists_exp4 : ∃ q ∈ (N.primeFactors.erase 3).erase 5, 4 ≤ minPrimeExp true q) :
    2875229984422060080513468613367977 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hS_card_eq : S.card = 5 := by
    rw [Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem, h_omega7]
  have hS_not_excl : ∀ p ∈ S, p ∉ ([23, 31, p43, 67] : List ℕ) := by
    intro p hp
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2.1
    have hne23 : p ≠ 23 := fun heq => h23 (heq ▸ hp_dvd)
    have hne31 : p ≠ 31 := fun heq => h31 (heq ▸ hp_dvd)
    have hne43 : p ≠ p43 := fun heq => h43 (heq ▸ hp_dvd)
    have hne67 : p ≠ 67 := fun heq => h67 (heq ▸ hp_dvd)
    simp [hne23, hne31, hne43, hne67]
  obtain ⟨q, hq_S, hq_exp4⟩ := h_exists_exp4
  have ⟨hq_prime, hq_19, _⟩ := hS_prime19 q hq_S
  have hq_pow_ge : 79 ^ 4 ≤ minPrimePower true q := by
    by_cases hlt : q < 79
    · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, p43, 67] 79
        exp_ge_four_power_below_79 q hlt (primeCand_of_prime hq_prime (by omega))
        hq_19 (hS_not_excl q hq_S) hq_exp4
    · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
        (Nat.pow_le_pow_right hq_prime.one_le hq_exp4)
  set Sq := S.erase q
  have hSq_card : Sq.card = 4 := by rw [Finset.card_erase_of_mem hq_S, hS_card_eq]
  have h_split_v3 :
      (3 ^ 12) * minPrimePower true 5 * minPrimePower true q *
        ∏ p ∈ Sq, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
    rw [mul_assoc (3 ^ 12 * minPrimePower true 5),
      Finset.mul_prod_erase S (minPrimePower true) hq_S,
      mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
  by_cases h41 : 41 ∣ N
  · by_cases h71 : 71 ∣ N
    · by_cases h89 : 89 ∣ N
      · have hq_ne41 : q ≠ 41 := by
          intro h; subst h; have : minPrimeExp true 41 = 2 := by decide
          omega
        have hq_ne71 : q ≠ 71 := by
          intro h; subst h; have : minPrimeExp true 71 = 2 := by decide
          omega
        have hq_ne89 : q ≠ 89 := by
          intro h; subst h; have : minPrimeExp true 89 = 2 := by decide
          omega
        have h41_Sq : 41 ∈ Sq := Finset.mem_erase.mpr ⟨hq_ne41.symm, Finset.mem_erase.mpr
          ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩⟩⟩⟩
        have h71_Sq41 : 71 ∈ Sq.erase 41 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
          ⟨hq_ne71.symm, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩⟩⟩⟩⟩
        have h89_Sq71 : 89 ∈ (Sq.erase 41).erase 71 := Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨hq_ne89.symm,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩⟩⟩⟩⟩⟩
        set S1' := ((Sq.erase 41).erase 71).erase 89
        have hS1'_card : S1'.card = 1 := by
          rw [Finset.card_erase_of_mem h89_Sq71, Finset.card_erase_of_mem h71_Sq41,
            Finset.card_erase_of_mem h41_Sq, hSq_card]
        obtain ⟨r, hS1'_eq⟩ := Finset.card_eq_one.mp hS1'_card
        have hr_Sq : r ∈ Sq := (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (by simp [hS1'_eq] : r ∈ S1')).2).2).2
        have hr_S : r ∈ S := (Finset.mem_erase.mp hr_Sq).2
        have ⟨hr_pr, hr_19, _⟩ := hS_prime19 r hr_S
        have h_prod_qr :
            (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 71 *
              minPrimePower true 89 * (minPrimePower true q * minPrimePower true r) =
            (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
          have hSq_prod :
              minPrimePower true 41 * minPrimePower true 71 * minPrimePower true 89 *
                minPrimePower true r = ∏ p ∈ Sq, minPrimePower true p := by
            calc _ = minPrimePower true 41 * (minPrimePower true 71 *
                      (minPrimePower true 89 * ∏ p ∈ S1', minPrimePower true p)) := by
                    rw [hS1'_eq, Finset.prod_singleton]; ring
              _ = ∏ p ∈ Sq, minPrimePower true p := by
                    rw [Finset.mul_prod_erase ((Sq.erase 41).erase 71) (minPrimePower true) h89_Sq71,
                      Finset.mul_prod_erase (Sq.erase 41) (minPrimePower true) h71_Sq41,
                      Finset.mul_prod_erase Sq (minPrimePower true) h41_Sq]
          rw [← h_split_v3, ← hSq_prod]; ring
        have h_euler_hi :=
          euler_prod_le_v3_ge_12 h_qpn h3 h3_mem h5_mem hv3_ge12 h_omega7 hS_prime19
        have h_euler_qr :
            ((q : ℚ) / ((q : ℚ) - 1)) * ((r : ℚ) / ((r : ℚ) - 1)) ≤
              (4001 : ℚ) / 2000 * (2 / 3) * (4 / 5) * (40 / 41) * (70 / 71) * (88 / 89) := by
          have hN_eq :
              ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
                ((3 : ℚ) / 2) * ((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((71 : ℚ) / 70) *
                  ((89 : ℚ) / 88) * (((q : ℚ) / ((q : ℚ) - 1)) * ((r : ℚ) / ((r : ℚ) - 1))) := by
            let g : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
            have h1 := Finset.mul_prod_erase ((Sq.erase 41).erase 71) g h89_Sq71
            have h2 := Finset.mul_prod_erase (Sq.erase 41) g h71_Sq41
            have h3' := Finset.mul_prod_erase Sq g h41_Sq
            have h4 := Finset.mul_prod_erase S g hq_S
            have h5' := Finset.mul_prod_erase S1 g h5_S1
            have h6 := Finset.mul_prod_erase N.primeFactors g h3_mem
            rw [show ((Sq.erase 41).erase 71).erase 89 = S1' from rfl,
              hS1'_eq, Finset.prod_singleton] at h1
            rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4
            rw [← h4] at h5'; rw [← h5'] at h6
            dsimp only [g] at h6; simp only [Nat.cast_ofNat] at h6; rw [← h6]; ring
          rw [hN_eq] at h_euler_hi; linarith
        by_cases h167 : 167 ∣ N
        · have hr_eq167 : r = 167 := by
            have h167_mem : 167 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h167, hN_ne⟩
            have hq_ne167 : q ≠ 167 := by
              intro h; subst h; have : minPrimeExp true 167 = 2 := by decide
              omega
            have h167_S1' : 167 ∈ S1' := Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                Finset.mem_erase.mpr ⟨hq_ne167.symm, Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_erase.mpr ⟨by decide, h167_mem⟩⟩⟩⟩⟩⟩
            rw [hS1'_eq, Finset.mem_singleton] at h167_S1'; exact h167_S1'.symm
          subst hr_eq167
          have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_prime.two_le
          have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
              (4001 : ℚ) / 2000 * (2 / 3) * (4 / 5) * (40 / 41) * (70 / 71) * (88 / 89) *
                (166 / 167) := by norm_num at h_euler_qr; linarith
          rw [div_le_iff₀ (by linarith)] at hq_hi
          norm_num at hq_hi
          have hq_ge117 : 117 ≤ q := by
            have : (116 : ℚ) < (q : ℚ) := by linarith
            have : 116 < q := by exact_mod_cast this
            omega
          have hq_pow117 : 117 ^ 4 ≤ minPrimePower true q :=
            le_trans (Nat.pow_le_pow_left hq_ge117 4) (Nat.pow_le_pow_right hq_prime.one_le hq_exp4)
          calc 2875229984422060080513468613367977
              ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 71 *
                  minPrimePower true 89 * (117 ^ 4 * minPrimePower true 167) := by decide
            _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 71 *
                  minPrimePower true 89 * (minPrimePower true q * minPrimePower true 167) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_pow117)
            _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_prod_qr
            _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
        · by_cases hq83 : q ≤ 83
          · have hq_ge : (83 : ℚ) / 82 ≤ (q : ℚ) / ((q : ℚ) - 1) := by
              have := euler_factor_le_of_le hq_prime.two_le hq83; norm_num at this ⊢; exact this
            have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr_pr.two_le
            have hr_nn : (0 : ℚ) ≤ (r : ℚ) / ((r : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
            have hr_hi : (r : ℚ) / ((r : ℚ) - 1) ≤
                (4001 : ℚ) / 2000 * (2 / 3) * (4 / 5) * (40 / 41) * (70 / 71) * (88 / 89) *
                  (82 / 83) := by
              have := mul_le_mul_of_nonneg_right hq_ge hr_nn; linarith
            rw [div_le_iff₀ (by linarith)] at hr_hi
            norm_num at hr_hi
            have hr_ge403 : 403 ≤ r := by
              have : (402 : ℚ) < (r : ℚ) := by linarith
              have : 402 < r := by exact_mod_cast this
              omega
            have hr_pow : 403 ^ 2 ≤ minPrimePower true r :=
              le_trans (Nat.pow_le_pow_left hr_ge403 2) (sq_le_minPrimePower true hr_pr.one_le)
            calc 2875229984422060080513468613367977
                ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 71 *
                    minPrimePower true 89 * (79 ^ 4 * 403 ^ 2) := by decide
              _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 71 *
                    minPrimePower true 89 * (minPrimePower true q * minPrimePower true r) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow_ge hr_pow)
              _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_prod_qr
              _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
          · have hq_pow103 : 103 ^ 4 ≤ minPrimePower true q := by
              by_cases hlt : q < 103
              · exact checkExpGeFourPowerBelow_sound 84 (103 ^ 4) [89] 103 (by decide) q hlt
                  (primeCand_of_prime hq_prime (by omega)) (by omega) (by simp [hq_ne89]) hq_exp4
              · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                  (Nat.pow_le_pow_right hq_prime.one_le hq_exp4)
            have hr_not : r ∉ ([23, 31, 41, p43, 67, 71, 89, 167] : List ℕ) := by
              have hnot := hS_not_excl r hr_S
              have hr_ne41 : r ≠ 41 := (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp (by simp [hS1'_eq] : r ∈ S1')).2).2).1
              have hr_ne71 : r ≠ 71 := (Finset.mem_erase.mp
                (Finset.mem_erase.mp (by simp [hS1'_eq] : r ∈ S1')).2).1
              have hr_ne89 : r ≠ 89 := (Finset.mem_erase.mp (by simp [hS1'_eq] : r ∈ S1')).1
              have hr_dvd := (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp hr_S).2).2).2.1
              have hr_ne167 : r ≠ 167 := fun heq => h167 (heq ▸ hr_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hnot.1, hnot.2.1, hr_ne41, hnot.2.2.1, hnot.2.2.2,
                hr_ne71, hr_ne89, hr_ne167⟩
            have hr_pow : 239 ^ 2 ≤ minPrimePower true r := by
              by_cases hlt : r < 239
              · exact checkSmallBelowExcl_sound true 19 57121 []
                  [23, 31, 41, p43, 67, 71, 89, 167] 239 small_67_41_71_ge239 r hlt
                  (primeCand_of_prime hr_pr (by omega)) hr_19 (by simp) hr_not
              · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
                  (sq_le_minPrimePower true hr_pr.one_le)
            calc 2875229984422060080513468613367977
                ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 71 *
                    minPrimePower true 89 * (103 ^ 4 * 239 ^ 2) := by decide
              _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 41 * minPrimePower true 71 *
                    minPrimePower true 89 * (minPrimePower true q * minPrimePower true r) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow103 hr_pow)
              _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_prod_qr
              _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
      · have hcard : ([41, 71, 167, 239] : List ℕ).toFinset.card ≤ Sq.card := by
          rw [show ([41, 71, 167, 239] : List ℕ).toFinset.card = 4 by decide, hSq_card]
        have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43, 67, 89] : List ℕ) := by
          intro p hp
          have hpS := (Finset.mem_erase.mp hp).2
          have ⟨hpr, h19, _⟩ := hS_prime19 p hpS
          have hnot := hS_not_excl p hpS
          have hp_dvd := (Nat.mem_primeFactors.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp hpS).2).2).2.1
          have hne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hne89⟩
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 239 ^ 2) (P₀ := 240)
            (by decide) (by decide) (by decide) hcard hprime (by decide) (by decide)
        calc 2875229984422060080513468613367977
            ≤ (3 ^ 12) * minPrimePower true 5 * (79 ^ 4) *
                ∏ p ∈ ([41, 71, 167, 239] : List ℕ).toFinset, minPrimePower true p := by decide
          _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true q *
                ∏ p ∈ Sq, minPrimePower true p :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
          _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
          _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
    · have hcard : ([41, 89, 167, 239] : List ℕ).toFinset.card ≤ Sq.card := by
        rw [show ([41, 89, 167, 239] : List ℕ).toFinset.card = 4 by decide, hSq_card]
      have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, p43, 67, 71] : List ℕ) := by
        intro p hp
        have hpS := (Finset.mem_erase.mp hp).2
        have ⟨hpr, h19, _⟩ := hS_prime19 p hpS
        have hnot := hS_not_excl p hpS
        have hp_dvd := (Nat.mem_primeFactors.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hpS).2).2).2.1
        have hne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
        exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2, hne71⟩
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 239 ^ 2) (P₀ := 240)
          (by decide) (by decide) (by decide) hcard hprime (by decide) (by decide)
      calc 2875229984422060080513468613367977
          ≤ (3 ^ 12) * minPrimePower true 5 * (79 ^ 4) *
              ∏ p ∈ ([41, 89, 167, 239] : List ℕ).toFinset, minPrimePower true p := by decide
        _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true q *
              ∏ p ∈ Sq, minPrimePower true p :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
        _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
  · have hcard : W_4_no41_list.toFinset.card ≤ Sq.card := by rw [W_4_no41_card, hSq_card]
    have hprime : ∀ p ∈ Sq, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 67] : List ℕ) := by
      intro p hp
      have hpS := (Finset.mem_erase.mp hp).2
      have ⟨hpr, h19, _⟩ := hS_prime19 p hpS
      have hnot := hS_not_excl p hpS
      have hp_dvd := (Nat.mem_primeFactors.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp hpS).2).2).2.1
      have hne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hpr, h19, hnot.1, hnot.2.1, hne41, hnot.2.2.1, hnot.2.2.2⟩
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
        hcard hprime W_4_no41_le small_67_no41_ge
    calc 2875229984422060080513468613367977
        ≤ (3 ^ 12) * minPrimePower true 5 * (79 ^ 4) *
            ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := by decide
      _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true q *
            ∏ p ∈ Sq, minPrimePower true p :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hq_pow_ge) h_sub
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
      _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
