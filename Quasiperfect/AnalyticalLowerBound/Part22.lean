import Quasiperfect.AnalyticalLowerBound.Part21

/-!
# Analytical Lower Bound — Part 22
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

/-- Subcase 1b, Branch `3, 7, 17, 43 ∣ N; 5, 23, 31 ∤ N; ω(N) ≥ 8; Ω(N) ≥ 24`:
    reaches `1002761148768862109645658188039841 ≤ N` (`≥ 1.00276 × 10^33`). -/
lemma subcase_1b_7_17_43 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h23 : ¬(23 ∣ N)) (h31 : ¬(31 ∣ N)) (h43 : p43 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h7_mem : 7 ∈ N.primeFactors) (h17_mem : 17 ∈ N.primeFactors)
    (h_omega : 8 ≤ N.primeFactors.card)
    (h_bigOmega : 24 ≤ N.factorization.sum (fun _ k => k))
    (hS17_prime19 : ∀ p ∈ ((N.primeFactors.erase 3).erase 7).erase 17, p.Prime ∧ 19 ≤ p)
    (h_lpf103 : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ 103 ≤ p) :
    1002761148768862109645658188039841 ≤ N := by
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
  have hS43_card : S43.card = N.primeFactors.card - 4 := by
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
  have h_split43 :
      minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17),
      Finset.mul_prod_erase S17 (minPrimePower true) h43_S17,
      mul_assoc (minPrimePower true 3 * minPrimePower true 7),
      Finset.mul_prod_erase S7 (minPrimePower true) h17_S7,
      mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S (minPrimePower true) h7_S,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  by_cases hom9 : 9 ≤ N.primeFactors.card
  · have hcard : W_1b_7_13_list.toFinset.card ≤ S43.card := by
      rw [W_1b_7_13_card]; omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide)
        hcard hprime43 W_1b_7_13_le small_1b_7_17_43_om9
    calc 1002761148768862109645658188039841
        ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * ∏ p ∈ W_1b_7_13_list.toFinset, minPrimePower true p :=
          prod_1b_7_17_43_om9
      _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p :=
          Nat.mul_le_mul_left _ h_sub
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split43
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hom8 : N.primeFactors.card = 8 := by omega
    rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
    · rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with
          ⟨q, hq_mem, hq_bump⟩ | h_all_eq
      · have h_floor := subcase_1b_7_17_43_prod_floor h_qpn h3 h23 h31 h43
          h3_mem h7_mem h17_mem hv3_4 hom8 hS17_prime19
        have hq_ge17_or_7 : 17 ≤ q ∨ q = 7 := by
          by_cases hq3 : q = 3
          · subst hq3
            have h3_exp : minPrimeExp true 3 = 4 := by decide
            omega
          · by_cases hq7 : q = 7
            · exact Or.inr hq7
            · by_cases hq17 : q = 17
              · exact Or.inl (by omega)
              · have hq_S17 : q ∈ S17 :=
                  Finset.mem_erase.mpr ⟨hq17, Finset.mem_erase.mpr ⟨hq7,
                    Finset.mem_erase.mpr ⟨hq3, hq_mem⟩⟩⟩
                exact Or.inl (by have := (hS17_prime19 q hq_S17).2; omega)
        have h_17sq_mul :
            17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
          rcases hq_ge17_or_7 with hq17 | rfl
          · exact le_trans
              (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq17 2))
              (prod_minPrimePower_mul_sq_le h_qpn h3 hq_mem hq_bump)
          · have hv7_ge8 : 8 ≤ N.factorization 7 := by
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
                rw [← Finset.mul_prod_erase N.primeFactors (minPrimePower true) h7_mem, ← mul_assoc]
                have h7_eq : 7 ^ 4 * minPrimePower true 7 = 7 ^ 8 := by decide
                rw [h7_eq]
              rw [h7_split]
              exact prod_minPrimePower_le_with_prime h_qpn h3 h7_mem hv7_ge8
            exact le_trans (Nat.mul_le_mul_right _ h7_le) h_prod_7
        calc 1002761148768862109645658188039841
            ≤ 17 ^ 2 * 4075916842980852077841736847121 := by decide
          _ ≤ 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p :=
              Nat.mul_le_mul_left _ h_floor
          _ ≤ N := h_17sq_mul
      · have h_sum_eq :
            N.factorization.sum (fun _ k => k) =
              14 + ∑ p ∈ S43, N.factorization p := by
          rw [Finsupp.sum, Nat.support_factorization,
            ← Finset.add_sum_erase N.primeFactors N.factorization h3_mem,
            ← Finset.add_sum_erase S N.factorization h7_S,
            ← Finset.add_sum_erase S7 N.factorization h17_S7,
            ← Finset.add_sum_erase S17 N.factorization h43_S17,
            h_all_eq 3 h3_mem, h_all_eq 7 h7_mem, h_all_eq 17 h17_mem, h_all_eq p43 h43_mem]
          have h_base_sum :
              minPrimeExp true 3 + (minPrimeExp true 7 + (minPrimeExp true 17 +
                minPrimeExp true p43)) = 14 := by decide
          change minPrimeExp true 3 + (minPrimeExp true 7 + (minPrimeExp true 17 +
            (minPrimeExp true p43 + ∑ p ∈ S43, N.factorization p))) =
              14 + ∑ p ∈ S43, N.factorization p
          omega
        have hS43_card4 : S43.card = 4 := by omega
        have h_sum_gt : 2 * 4 < ∑ p ∈ S43, N.factorization p := by omega
        obtain ⟨q, hq_S43, hq_ge4⟩ :=
          exists_exp_ge_four_of_sum_gt_two_mul h_qpn hS43_card4 h_sum_gt
        have hq_exp4 : 4 ≤ minPrimeExp true q := by
          have hq_mem : q ∈ N.primeFactors :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hq_S43).2).2).2).2
          rw [← h_all_eq q hq_mem]; exact hq_ge4
        have hq_pow : 67 ^ 4 ≤ minPrimePower true q := by
          have ⟨hq_pr, hq_19, hq_not⟩ := hprime43 q hq_S43
          by_cases hlt : q < 67
          · by_cases hq41 : q = 41
            · subst hq41; exact absurd hq_exp4 (by decide)
            · have hq_not' : q ∉ ([23, 31, 41, p43] : List ℕ) := by
                simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
                exact ⟨hq_not.1, hq_not.2.1, hq41, hq_not.2.2⟩
              exact small_exp4_ge_67_pow4 q (List.mem_range.mpr hlt)
                (primeCand_of_prime hq_pr (by omega)) hq_19 hq_not' hq_exp4
          · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
              (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
        set S43q := S43.erase q
        have hS43q_card3 : S43q.card = 3 := by rw [Finset.card_erase_of_mem hq_S43]; omega
        by_cases h41 : 41 ∣ N
        · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
          have hq_ne41 : q ≠ 41 := fun h => absurd (h ▸ hq_exp4) (by decide)
          have h41_S43q : 41 ∈ S43q := Finset.mem_erase.mpr ⟨hq_ne41.symm,
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩⟩⟩
          set S41 := S43q.erase 41
          have hS41_card2 : S41.card = 2 := by rw [Finset.card_erase_of_mem h41_S43q, hS43q_card3]
          by_cases h71 : 71 ∣ N
          · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
            have hq_ne71 : q ≠ 71 := fun h => absurd (h ▸ hq_exp4) (by decide)
            have h71_S41 : 71 ∈ S41 := Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨hq_ne71.symm, Finset.mem_erase.mpr ⟨by decide,
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩⟩⟩
            set S71 := S41.erase 71
            have hS71_card1 : S71.card = 1 := by rw [Finset.card_erase_of_mem h71_S41, hS41_card2]
            obtain ⟨r, hS71_eq⟩ := Finset.card_eq_one.mp hS71_card1
            have hr_S71 : r ∈ S71 := by simp [hS71_eq]
            have hr_S43 : r ∈ S43 :=
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr_S71).2).2).2
            have h_prod_r :
                minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                  (minPrimePower true q * minPrimePower true r) =
                ∏ p ∈ N.primeFactors, minPrimePower true p := by
              have h1 := Finset.mul_prod_erase S41 (minPrimePower true) h71_S41
              have h2 := Finset.mul_prod_erase S43q (minPrimePower true) h41_S43q
              have h3' := Finset.mul_prod_erase S43 (minPrimePower true) hq_S43
              rw [show S41.erase 71 = S71 from rfl, hS71_eq, Finset.prod_singleton] at h1
              rw [← h1] at h2; rw [← h2] at h3'; rw [← h_split43, ← h3']; ring
            by_cases h89 : 89 ∣ N
            · have hr_eq89 : r = 89 := by
                have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
                have hq_ne89 : q ≠ 89 := fun h => absurd (h ▸ hq_exp4) (by decide)
                have h89_S71 : 89 ∈ S71 := Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨hq_ne89.symm,
                    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩⟩⟩⟩
                rw [hS71_eq, Finset.mem_singleton] at h89_S71; exact h89_S71.symm
              subst hr_eq89
              have hq_ge103 : 103 ≤ q := by
                obtain ⟨p103, hp103_pr, hp103_dvd, hp103_ge⟩ := h_lpf103
                have hp103_mem : p103 ∈ N.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hp103_pr, hp103_dvd, hN_ne⟩
                by_cases heq : p103 = q
                · omega
                · have hp103_S71 : p103 ∈ S71 := Finset.mem_erase.mpr ⟨by omega,
                    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨heq,
                      Finset.mem_erase.mpr ⟨by simp [p43]; omega, Finset.mem_erase.mpr ⟨by omega,
                        Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega,
                          hp103_mem⟩⟩⟩⟩⟩⟩⟩
                  rw [hS71_eq, Finset.mem_singleton] at hp103_S71
                  omega
              have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
              have h_eN : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
                  ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) * ((43 : ℚ) / 42) *
                    ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88) *
                    ((q : ℚ) / ((q : ℚ) - 1)) := by
                let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
                have h1 := Finset.mul_prod_erase S41 f h71_S41
                have h2 := Finset.mul_prod_erase S43q f h41_S43q
                have h3' := Finset.mul_prod_erase S43 f hq_S43
                have h4 := Finset.mul_prod_erase S17 f h43_S17
                have h5 := Finset.mul_prod_erase S7 f h17_S7
                have h6 := Finset.mul_prod_erase S f h7_S
                have h7' := Finset.mul_prod_erase N.primeFactors f h3_mem
                rw [show S41.erase 71 = S71 from rfl, hS71_eq, Finset.prod_singleton] at h1
                rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4
                rw [← h4] at h5; rw [← h5] at h6; rw [← h6] at h7'
                dsimp only [f] at h7'
                simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h7'
                rw [← h7']; ring
              rw [h_eN] at h_lt
              have hq_pr := (hprime43 q hq_S43).1
              have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
              have hq_hi : (q : ℚ) / ((q : ℚ) - 1) <
                  ((5023 : ℚ) / 2500) / (((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) *
                    ((43 : ℚ) / 42) * ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88)) := by
                linarith
              rw [div_lt_iff₀ (by linarith)] at hq_hi
              norm_num at hq_hi
              have hq_ge265 : 265 ≤ q := by
                have : (264 : ℚ) < (q : ℚ) := by linarith
                have : 264 < q := by exact_mod_cast this
                omega
              have hq_pow265 : 265 ^ 4 ≤ minPrimePower true q :=
                le_trans (Nat.pow_le_pow_left (by omega : 265 ≤ q) 4)
                  (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
              calc 1002761148768862109645658188039841
                  ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                      minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                      (265 ^ 4 * minPrimePower true 89) := by decide
                _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                      minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                      (minPrimePower true q * minPrimePower true 89) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hq_pow265)
                _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_prod_r
                _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
            · have ⟨hr_pr, hr_19, hr_not⟩ := hprime43 r hr_S43
              have hr_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp hr_S43).2).2).2).2).2.1
              have hr_ne41 : r ≠ 41 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr_S71).2).1
              have hr_ne71 : r ≠ 71 := (Finset.mem_erase.mp hr_S71).1
              have hr_ne89 : r ≠ 89 := fun heq => h89 (heq ▸ hr_dvd)
              have hr_pow : 167 ^ 2 ≤ minPrimePower true r := by
                by_cases hlt : r < 167
                · exact checkSmallBelowExcl_sound true 19 27889 [] [23, 31, 41, p43, 71, 89] 167
                    (by decide) r hlt (primeCand_of_prime hr_pr (by omega)) hr_19 (by simp)
                    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr_not ⊢
                        exact ⟨hr_not.1, hr_not.2.1, hr_ne41, hr_not.2.2, hr_ne71, hr_ne89⟩)
                · exact le_trans (Nat.pow_le_pow_left (by omega) 2)
                    (sq_le_minPrimePower true hr_pr.one_le)
              by_cases hq67 : q = 67
              · subst hq67
                have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
                have h_eN : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
                    ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) * ((43 : ℚ) / 42) *
                      ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((67 : ℚ) / 66) *
                      ((r : ℚ) / ((r : ℚ) - 1)) := by
                  let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
                  have h1 := Finset.mul_prod_erase S41 f h71_S41
                  have h2 := Finset.mul_prod_erase S43q f h41_S43q
                  have h3' := Finset.mul_prod_erase S43 f hq_S43
                  have h4 := Finset.mul_prod_erase S17 f h43_S17
                  have h5 := Finset.mul_prod_erase S7 f h17_S7
                  have h6 := Finset.mul_prod_erase S f h7_S
                  have h7' := Finset.mul_prod_erase N.primeFactors f h3_mem
                  rw [show S41.erase 71 = S71 from rfl, hS71_eq, Finset.prod_singleton] at h1
                  rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4
                  rw [← h4] at h5; rw [← h5] at h6; rw [← h6] at h7'
                  dsimp only [f] at h7'
                  simp only [p43, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at h7'
                  rw [← h7']; ring
                rw [h_eN] at h_lt
                have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr_pr.two_le
                have hr_hi : (r : ℚ) / ((r : ℚ) - 1) <
                    ((5023 : ℚ) / 2500) / (((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((17 : ℚ) / 16) *
                      ((43 : ℚ) / 42) * ((41 : ℚ) / 40) * ((71 : ℚ) / 70) * ((67 : ℚ) / 66)) := by
                  linarith
                rw [div_lt_iff₀ (by linarith)] at hr_hi
                norm_num at hr_hi
                have hr_ge19764 : 19764 ≤ r := by
                  have : (19763 : ℚ) < (r : ℚ) := by linarith
                  have : 19763 < r := by exact_mod_cast this
                  omega
                have hr_pow_hi : 19764 ^ 2 ≤ minPrimePower true r :=
                  le_trans (Nat.pow_le_pow_left hr_ge19764 2) (sq_le_minPrimePower true hr_pr.one_le)
                calc 1002761148768862109645658188039841
                    ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                        (minPrimePower true 67 * 19764 ^ 2) := by decide
                  _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                        (minPrimePower true 67 * minPrimePower true r) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr_pow_hi)
                  _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_prod_r
                  _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
              · have hq_pow79 : 79 ^ 4 ≤ minPrimePower true q := by
                  have ⟨hq_pr, hq_19, hq_not⟩ := hprime43 q hq_S43
                  by_cases hlt : q < 79
                  · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
                      (by decide) q hlt (primeCand_of_prime hq_pr (by omega)) hq_19
                      (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
                          exact ⟨hq_not.1, hq_not.2.1, hq_ne41, hq_not.2.2, hq67⟩) hq_exp4
                  · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
                      (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
                calc 1002761148768862109645658188039841
                    ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                        (79 ^ 4 * 167 ^ 2) := by decide
                  _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                        minPrimePower true p43 * minPrimePower true 41 * minPrimePower true 71 *
                        (minPrimePower true q * minPrimePower true r) :=
                      Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow79 hr_pow)
                  _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_prod_r
                  _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
          · have hcard : ([89, 167] : List ℕ).toFinset.card ≤ S41.card := by
              rw [show ([89, 167] : List ℕ).toFinset.card = 2 by decide, hS41_card2]
            have hprime : ∀ p ∈ S41, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43, 71] : List ℕ) := by
              intro p hp
              have hp43 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
              have ⟨hpr, h19, hnot⟩ := hprime43 p hp43
              have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp hp43).2).2).2).2).2.1
              have hne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h19, hnot.1, hnot.2.1, (Finset.mem_erase.mp hp).1, hnot.2.2, hne71⟩
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 167 ^ 2) (P₀ := 168)
                (by decide) (by decide) (by decide) hcard hprime (by decide) (by decide)
            have h_sp : minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * minPrimePower true 41 *
                (minPrimePower true q * ∏ p ∈ S41, minPrimePower true p) =
                ∏ p ∈ N.primeFactors, minPrimePower true p := by
              have h2 := Finset.mul_prod_erase S43q (minPrimePower true) h41_S43q
              have h3' := Finset.mul_prod_erase S43 (minPrimePower true) hq_S43
              rw [← h2] at h3'; rw [← h_split43, ← h3']; ring
            calc 1002761148768862109645658188039841
                ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                    minPrimePower true p43 * minPrimePower true 41 *
                    (67 ^ 4 * ∏ p ∈ ([89, 167] : List ℕ).toFinset, minPrimePower true p) := by decide
              _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                    minPrimePower true p43 * minPrimePower true 41 *
                    (minPrimePower true q * ∏ p ∈ S41, minPrimePower true p) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_sp
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · have hcard : W_3_71_list.toFinset.card ≤ S43q.card := by rw [W_3_71_card, hS43q_card3]
          have hprime : ∀ p ∈ S43q, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ) := by
            intro p hp
            have hp43 := (Finset.mem_erase.mp hp).2
            have ⟨hpr, h19, hnot⟩ := hprime43 p hp43
            have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hp43).2).2).2).2).2.1
            have hne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hpr, h19, hnot.1, hnot.2.1, hne41, hnot.2.2⟩
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 167 ^ 2) (P₀ := 168)
              (by decide) (by decide) (by decide) hcard hprime (by decide) (by decide)
          calc 1002761148768862109645658188039841
              ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true p43 *
                  (67 ^ 4 * ∏ p ∈ W_3_71_list.toFinset, minPrimePower true p) := by decide
            _ ≤ minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true p43 *
                  (minPrimePower true q * ∏ p ∈ S43q, minPrimePower true p) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
            _ = minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p := by
                rw [Finset.mul_prod_erase S43 (minPrimePower true) hq_S43]
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split43
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · have hcard : W_4_41_list.toFinset.card ≤ S43.card := by
        rw [W_4_41_card]; omega
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 168) (by decide) (by decide) (by decide)
          hcard hprime43 W_4_41_le small_1b_7_17_43_v3_12
      have h_split_v3 :
          (3 ^ 12) * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p =
          (3 ^ 12) * ∏ p ∈ S, minPrimePower true p := by
        calc (3 ^ 12) * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p
            = (3 ^ 12) * (minPrimePower true 7 * (minPrimePower true 17 *
                (minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p))) := by ring
          _ = (3 ^ 12) * ∏ p ∈ S, minPrimePower true p := by
              rw [Finset.mul_prod_erase S17 (minPrimePower true) h43_S17,
                Finset.mul_prod_erase S7 (minPrimePower true) h17_S7,
                Finset.mul_prod_erase S (minPrimePower true) h7_S]
      calc 1002761148768862109645658188039841
          ≤ (3 ^ 12) * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true p43 * ∏ p ∈ W_4_41_list.toFinset, minPrimePower true p :=
            prod_1b_7_17_43_v3_12
        _ ≤ (3 ^ 12) * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true p43 * ∏ p ∈ S43, minPrimePower true p :=
            Nat.mul_le_mul_left _ h_sub
        _ = (3 ^ 12) * ∏ p ∈ S, minPrimePower true p := h_split_v3
        _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
