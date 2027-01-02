import Quasiperfect.AnalyticalLowerBound.Part22b

/-!
# Analytical Lower Bound — Part 22c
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
/-- Subcase 1b, Branch `3, 7, 13 ∣ N; 5, 17 ∤ N`: reaches `1002761148768862109645658188039841 ≤ N`
    by splitting on `41 ∣ N`, `val_3_eq_4_or_ge_12`, `71 ∣ N`, and `89 ∣ N`, with pure-kernel
    `decide` refutation of the three exact sub-`10^33` pairs `[167, 593]`, `[167, 617]`, `[167, 647]`. -/
lemma subcase_1b_7_13_no17 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h3_mem : 3 ∈ N.primeFactors) (h7_mem : 7 ∈ N.primeFactors)
    (h13_mem : 13 ∈ N.primeFactors) (h_omega : 8 ≤ N.primeFactors.card)
    (hprime : ∀ p ∈ ((N.primeFactors.erase 3).erase 7).erase 13, p.Prime ∧ 19 ≤ p ∧ p ∉ ([17] : List ℕ))
    (h_euler_S13 : ∏ p ∈ ((N.primeFactors.erase 3).erase 7).erase 13, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      (60276 : ℚ) / 56875) :
    1002761148768862109645658188039841 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S := N.primeFactors.erase 3
  have h7_S : 7 ∈ S := Finset.mem_erase.mpr ⟨by decide, h7_mem⟩
  set S7 := S.erase 7
  have h13_S7 : 13 ∈ S7 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h13_mem⟩⟩
  set S13 := S7.erase 13
  have hS13_card : S13.card = N.primeFactors.card - 3 := by
    rw [Finset.card_erase_of_mem h13_S7, Finset.card_erase_of_mem h7_S,
      Finset.card_erase_of_mem h3_mem]; omega
  have h_split13 :
      (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13) *
        ∏ p ∈ S13, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7),
      Finset.mul_prod_erase S7 (minPrimePower true) h13_S7, mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S (minPrimePower true) h7_S,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have h_elem_le : ∀ (T : Finset ℕ) (p : ℕ), p ∈ T → (∀ t ∈ T, 2 ≤ t) →
      ((p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) := by
    intro T p hp hT2
    rw [← Finset.mul_prod_erase T (fun t => (t : ℚ) / ((t : ℚ) - 1)) hp]
    have h1 : (1 : ℚ) ≤ ∏ t ∈ T.erase p, ((t : ℚ) / ((t : ℚ) - 1)) :=
      Finset.one_le_prod (fun t ht => by
        have ht2 : (2 : ℚ) ≤ (t : ℚ) := by exact_mod_cast hT2 t (Finset.mem_erase.mp ht).2
        rw [one_le_div (by linarith)]; linarith)
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hT2 p hp
    have hp_nn : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    nlinarith
  by_cases h41 : 41 ∣ N
  · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
    have h41_S13 : 41 ∈ S13 := Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
    set S41 := S13.erase 41
    have hS41_card : S41.card = N.primeFactors.card - 4 := by
      rw [Finset.card_erase_of_mem h41_S13, hS13_card]; omega
    have h_e41_hi : ∏ p ∈ S41, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (482208 : ℚ) / 466375 := by
      have ha := Finset.mul_prod_erase S13 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S13
      dsimp only at ha; rw [← ha] at h_euler_S13; simp only [Nat.cast_ofNat] at h_euler_S13
      linarith
    have hS41_pr31 : ∀ p ∈ S41, p.Prime ∧ 31 ≤ p ∧ p ∉ ([41] : List ℕ) := by
      intro p hp
      have ha := Finset.mem_erase.mp hp
      have hpr := (hprime p ha.2).1
      have hle := le_trans (h_elem_le S41 p hp (fun t ht => (hprime t (Finset.mem_erase.mp ht).2).1.two_le)) h_e41_hi
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpr.two_le
      rw [div_le_iff₀ (by linarith)] at hle; norm_num at hle
      have h30 : (30 : ℚ) < (p : ℚ) := by linarith
      have : 30 < p := by exact_mod_cast h30
      exact ⟨hpr, by omega, by simp [ha.1]⟩
    rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
    · have h_e41_lo : (466560 : ℚ) / 451451 ≤ ∏ p ∈ S41, ((p : ℚ) / ((p : ℚ) - 1)) := by
        have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
        have h1 := Finset.mul_prod_erase S13 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S13
        have h2 := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h13_S7
        have h3' := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
        rw [← h1] at h2; rw [← h2] at h3'; dsimp only at h3'; simp only [Nat.cast_ofNat] at h3'
        rw [← h3'] at h_lo; linarith
      have h_split41 : (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 *
          minPrimePower true 41) * ∏ p ∈ S41, minPrimePower true p =
          ∏ p ∈ N.primeFactors, minPrimePower true p := by
        rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13),
          Finset.mul_prod_erase S13 (minPrimePower true) h41_S13, h_split13]
      by_cases h71 : 71 ∣ N
      · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
        have h71_S41 : 71 ∈ S41 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
          ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
        set S71 := S41.erase 71
        have hS71_card : S71.card = N.primeFactors.card - 5 := by
          rw [Finset.card_erase_of_mem h71_S41, hS41_card]; omega
        have h_e71_hi : ∏ p ∈ S71, ((p : ℚ) / ((p : ℚ) - 1)) ≤
            ((482208 : ℚ) / 466375) * (70 / 71) := by
          have ha := Finset.mul_prod_erase S41 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_S41
          dsimp only at ha; rw [← ha] at h_e41_hi; simp only [Nat.cast_ofNat] at h_e41_hi; linarith
        have h_e71_lo : (4665600 : ℚ) / 4579003 ≤ ∏ p ∈ S71, ((p : ℚ) / ((p : ℚ) - 1)) := by
          have ha := Finset.mul_prod_erase S41 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_S41
          dsimp only at ha; rw [← ha] at h_e41_lo; simp only [Nat.cast_ofNat] at h_e41_lo; linarith
        have hS71_pr53 : ∀ p ∈ S71, p.Prime ∧ 53 ≤ p ∧ p ∉ ([71] : List ℕ) := by
          intro p hp
          have ha := Finset.mem_erase.mp hp
          have hpr := (hS41_pr31 p ha.2).1
          have hle := le_trans (h_elem_le S71 p hp (fun t ht => (hS41_pr31 t (Finset.mem_erase.mp ht).2).1.two_le)) h_e71_hi
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpr.two_le
          rw [div_le_iff₀ (by linarith)] at hle; norm_num at hle
          have h52 : (52 : ℚ) < (p : ℚ) := by linarith
          have : 52 < p := by exact_mod_cast h52
          exact ⟨hpr, by omega, by simp [ha.1]⟩
        have h_split71 : (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 *
            minPrimePower true 41 * minPrimePower true 71) * ∏ p ∈ S71, minPrimePower true p =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 *
            minPrimePower true 41), Finset.mul_prod_erase S41 (minPrimePower true) h71_S41, h_split41]
        by_cases h89 : 89 ∣ N
        · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
          have h89_S71 : 89 ∈ S71 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
            ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
              ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩⟩
          set S89 := S71.erase 89
          have hS89_card : S89.card = N.primeFactors.card - 6 := by
            rw [Finset.card_erase_of_mem h89_S71, hS71_card]; omega
          have h_e89_hi : ∏ p ∈ S89, ((p : ℚ) / ((p : ℚ) - 1)) ≤
              ((482208 : ℚ) / 466375) * (70 / 71) * (88 / 89) := by
            have ha := Finset.mul_prod_erase S71 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S71
            dsimp only at ha; rw [← ha] at h_e71_hi; simp only [Nat.cast_ofNat] at h_e71_hi; linarith
          have h_e89_lo : ((4665600 : ℚ) / 4579003) * (88 / 89) ≤
              ∏ p ∈ S89, ((p : ℚ) / ((p : ℚ) - 1)) := by
            have ha := Finset.mul_prod_erase S71 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S71
            dsimp only at ha; rw [← ha] at h_e71_lo; simp only [Nat.cast_ofNat] at h_e71_lo; linarith
          have hS89_ge127 : ∀ p ∈ S89, p.Prime ∧ 127 ≤ p := by
            intro p hp
            have hpr := (hS71_pr53 p (Finset.mem_erase.mp hp).2).1
            have hle := le_trans (h_elem_le S89 p hp (fun t ht => (hS71_pr53 t (Finset.mem_erase.mp ht).2).1.two_le)) h_e89_hi
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpr.two_le
            rw [div_le_iff₀ (by linarith)] at hle; norm_num at hle
            have h126 : (126 : ℚ) < (p : ℚ) := by linarith
            have : 126 < p := by exact_mod_cast h126
            exact ⟨hpr, by omega⟩
          have h_split89 : (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 *
              minPrimePower true 41 * minPrimePower true 71 * minPrimePower true 89) *
              ∏ p ∈ S89, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
            rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 *
              minPrimePower true 41 * minPrimePower true 71),
              Finset.mul_prod_erase S71 (minPrimePower true) h89_S71, h_split71]
          by_cases h3s : 3 ≤ S89.card
          · have h_rest : (127 ^ 2) ^ 3 ≤ ∏ p ∈ S89, minPrimePower true p := by
              calc (127 ^ 2) ^ 3 ≤ (127 ^ 2) ^ S89.card := Nat.pow_le_pow_right (by decide) h3s
                _ = ∏ _p ∈ S89, 127 ^ 2 := (Finset.prod_const _).symm
                _ ≤ ∏ p ∈ S89, minPrimePower true p := Finset.prod_le_prod' (fun p hp =>
                    le_trans (Nat.pow_le_pow_left (hS89_ge127 p hp).2 2)
                      (sq_le_minPrimePower true (hS89_ge127 p hp).1.one_le))
            calc 1002761148768862109645658188039841
                ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 *
                    minPrimePower true 41 * minPrimePower true 71 * minPrimePower true 89) *
                    (127 ^ 2) ^ 3 := by decide
              _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 *
                    minPrimePower true 41 * minPrimePower true 71 * minPrimePower true 89) *
                    ∏ p ∈ S89, minPrimePower true p := Nat.mul_le_mul_left _ h_rest
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split89
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
          · have hS89_card2 : S89.card = 2 := by omega
            obtain ⟨q0, r0, hne, hS89_eq⟩ := Finset.card_eq_two.mp hS89_card2
            have h_pair : ∀ a b : ℕ, S89 = {a, b} → a < b →
                1002761148768862109645658188039841 ≤ N := by
              intro a b heq hab
              have ha_mem : a ∈ S89 := by simp [heq]
              have hb_mem : b ∈ S89 := by simp [heq]
              have ⟨ha_pr, ha_127⟩ := hS89_ge127 a ha_mem
              have ⟨hb_pr, hb_127⟩ := hS89_ge127 b hb_mem
              have hprod_ab : ∏ p ∈ S89, minPrimePower true p =
                  minPrimePower true a * minPrimePower true b := by
                rw [heq, Finset.prod_pair (Nat.ne_of_lt hab)]
              by_cases hexp : 4 ≤ minPrimeExp true a ∨ 4 ≤ minPrimeExp true b
              · have h_ab_ge : 127 ^ 4 * 127 ^ 2 ≤ ∏ p ∈ S89, minPrimePower true p := by
                  rw [hprod_ab]
                  rcases hexp with ha4 | hb4
                  · exact Nat.mul_le_mul
                      (le_trans (Nat.pow_le_pow_left ha_127 4) (Nat.pow_le_pow_right ha_pr.one_le ha4))
                      (le_trans (Nat.pow_le_pow_left hb_127 2) (sq_le_minPrimePower true hb_pr.one_le))
                  · rw [mul_comm (minPrimePower true a)]
                    exact Nat.mul_le_mul
                      (le_trans (Nat.pow_le_pow_left hb_127 4) (Nat.pow_le_pow_right hb_pr.one_le hb4))
                      (le_trans (Nat.pow_le_pow_left ha_127 2) (sq_le_minPrimePower true ha_pr.one_le))
                calc 1002761148768862109645658188039841
                    ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 *
                        minPrimePower true 41 * minPrimePower true 71 * minPrimePower true 89) *
                        (127 ^ 4 * 127 ^ 2) := by decide
                  _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 13 *
                        minPrimePower true 41 * minPrimePower true 71 * minPrimePower true 89) *
                        ∏ p ∈ S89, minPrimePower true p := Nat.mul_le_mul_left _ h_ab_ge
                  _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split89
                  _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
              · push Not at hexp
                have h_e_ab : ∏ p ∈ S89, ((p : ℚ) / ((p : ℚ) - 1)) =
                    ((a : ℚ) / ((a : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) := by
                  rw [heq, Finset.prod_pair (Nat.ne_of_lt hab)]
                rw [h_e_ab] at h_e89_lo h_e89_hi
                have ha_cases : a = 167 ∨ a = 239 ∨ 311 ≤ a := by
                  by_contra hnot
                  push Not at hnot
                  have := checkExpGeFourBelow_sound 127 [167, 239] 311 (by decide) a hnot.2.2
                    (primeCand_of_prime ha_pr (by omega)) ha_127 (by simp [hnot.1, hnot.2.1])
                  omega
                rcases ha_cases with rfl | rfl | ha311
                · have hb2 : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb_pr.two_le
                  have hb_hi : (b : ℚ) / ((b : ℚ) - 1) ≤
                      ((482208 : ℚ) / 466375) * (70 / 71) * (88 / 89) * (166 / 167) := by
                    norm_num at h_e89_hi; linarith
                  rw [div_le_iff₀ (by linarith)] at hb_hi; norm_num at hb_hi
                  have hb528 : 528 ≤ b := by
                    have : (527 : ℚ) < (b : ℚ) := by linarith
                    have : 527 < b := by exact_mod_cast this
                    omega
                  have hb_ne551 : b ≠ 551 := fun h => absurd (h ▸ hb_pr) (by decide)
                  have hb580 : 580 ≤ b := by
                    by_contra hlt
                    have := checkExpGeFourBelow_sound 528 [551] 580 (by decide) b (by omega)
                      (primeCand_of_prime hb_pr (by omega)) hb528 (by simp [hb_ne551])
                    omega
                  have hb_lo : ((4665600 : ℚ) / 4579003) * (88 / 89) * (166 / 167) ≤
                      (b : ℚ) / ((b : ℚ) - 1) := by
                    norm_num at h_e89_lo; linarith
                  rw [le_div_iff₀ (by linarith)] at hb_lo; norm_num at hb_lo
                  have hb700 : b ≤ 700 := by
                    have : (b : ℚ) < 701 := by linarith
                    have : b < 701 := by exact_mod_cast this
                    omega
                  have hb_ne689 : b ≠ 689 := fun h => by
                    have h13 := (h ▸ hb_pr).eq_one_or_self_of_dvd 13 (by decide)
                    omega
                  have hb_cases : b = 593 ∨ b = 617 ∨ b = 647 := by
                    by_contra hnot
                    push Not at hnot
                    have := checkExpGeFourBelow_sound 580 [593, 617, 647, 689] 701 (by decide) b
                      (by omega) (primeCand_of_prime hb_pr (by omega)) hb580
                      (by simp [hnot.1, hnot.2.1, hnot.2.2, hb_ne689])
                    omega
                  rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with
                      ⟨q, hq_mem, hq_bump⟩ | h_all_eq
                  · have h_13sq_mul :
                        13 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
                      by_cases hq3 : q = 3
                      · subst hq3
                        have h3_exp : minPrimeExp true 3 = 4 := by decide
                        omega
                      · by_cases hq7 : q = 7
                        · subst hq7
                          have hv7_8 : 8 ≤ N.factorization 7 := by
                            rcases val_7_eq_4_or_ge_8 h_qpn h3 h7_mem with hv7_4 | hv7_8
                            · have h7_exp : minPrimeExp true 7 = 4 := by decide
                              omega
                            · exact hv7_8
                          have h7_split :
                              7 ^ 4 * ∏ p ∈ N.primeFactors, minPrimePower true p =
                                7 ^ 8 * ∏ p ∈ N.primeFactors.erase 7, minPrimePower true p := by
                            rw [← Finset.mul_prod_erase N.primeFactors (minPrimePower true) h7_mem,
                              ← mul_assoc]
                            have h7_eq : 7 ^ 4 * minPrimePower true 7 = 7 ^ 8 := by decide
                            rw [h7_eq]
                          exact le_trans (Nat.mul_le_mul_right _ (by decide : 13 ^ 2 ≤ 7 ^ 4))
                            (h7_split ▸ prod_minPrimePower_le_with_prime h_qpn h3 h7_mem hv7_8)
                        · have hq13 : 13 ≤ q := by
                            by_cases hq13' : q = 13
                            · omega
                            · have hq_S13 : q ∈ S13 := Finset.mem_erase.mpr ⟨hq13',
                                Finset.mem_erase.mpr ⟨hq7, Finset.mem_erase.mpr ⟨hq3, hq_mem⟩⟩⟩
                              have := (hprime q hq_S13).2.1
                              omega
                          exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq13 2))
                            (prod_minPrimePower_mul_sq_le h_qpn h3 hq_mem hq_bump)
                    have h_ab_ge : 167 ^ 2 * 580 ^ 2 ≤ ∏ p ∈ S89, minPrimePower true p := by
                      rw [hprod_ab]
                      exact Nat.mul_le_mul (sq_le_minPrimePower true (by decide))
                        (le_trans (Nat.pow_le_pow_left hb580 2)
                          (sq_le_minPrimePower true hb_pr.one_le))
                    calc 1002761148768862109645658188039841
                        ≤ 13 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 *
                            minPrimePower true 13 * minPrimePower true 41 *
                            minPrimePower true 71 * minPrimePower true 89) *
                            (167 ^ 2 * 580 ^ 2)) := by decide
                      _ ≤ 13 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 *
                            minPrimePower true 13 * minPrimePower true 41 *
                            minPrimePower true 71 * minPrimePower true 89) *
                            ∏ p ∈ S89, minPrimePower true p) :=
                          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_ab_ge)
                      _ = 13 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by rw [h_split89]
                      _ ≤ N := h_13sq_mul
                  · exfalso
                    have hN_eq : N = (minPrimePower true 3 * minPrimePower true 7 *
                        minPrimePower true 13 * minPrimePower true 41 *
                        minPrimePower true 71 * minPrimePower true 89) *
                        (minPrimePower true 167 * minPrimePower true b) := by
                      calc N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
                            simpa [Finsupp.prod, Nat.support_factorization] using
                              (Nat.prod_factorization_pow_eq_self hN_ne).symm
                        _ = ∏ p ∈ N.primeFactors, minPrimePower true p :=
                            Finset.prod_congr rfl (fun p hp => by
                              rw [minPrimePower, h_all_eq p hp])
                        _ = _ := by rw [← h_split89, hprod_ab]
                    have hsig_eq : UALBF.sigma N =
                        (UALBF.sigma (minPrimePower true 3) * UALBF.sigma (minPrimePower true 7) *
                          UALBF.sigma (minPrimePower true 13) * UALBF.sigma (minPrimePower true 41) *
                          UALBF.sigma (minPrimePower true 71) * UALBF.sigma (minPrimePower true 89)) *
                        (UALBF.sigma (minPrimePower true 167) * UALBF.sigma (minPrimePower true b)) := by
                      rw [UALBF.Pure.DivisorSum.sigma_eq_prod_primeFactors hN_ne]
                      have hcongr : ∏ p ∈ N.primeFactors, UALBF.sigma (p ^ N.factorization p) =
                          ∏ p ∈ N.primeFactors, UALBF.sigma (minPrimePower true p) :=
                        Finset.prod_congr rfl (fun p hp => by rw [minPrimePower, h_all_eq p hp])
                      rw [hcongr]
                      let f : ℕ → ℕ := fun p => UALBF.sigma (minPrimePower true p)
                      have h1 := Finset.mul_prod_erase S71 f h89_S71
                      have h2 := Finset.mul_prod_erase S41 f h71_S41
                      have h3' := Finset.mul_prod_erase S13 f h41_S13
                      have h4 := Finset.mul_prod_erase S7 f h13_S7
                      have h5' := Finset.mul_prod_erase S f h7_S
                      have h6 := Finset.mul_prod_erase N.primeFactors f h3_mem
                      rw [show S71.erase 89 = S89 from rfl, heq, Finset.prod_pair (Nat.ne_of_lt hab)] at h1
                      rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4
                      rw [← h4] at h5'; rw [← h5'] at h6
                      dsimp only [f] at h6
                      rw [← h6]; ring
                    have hq := h_qpn.2
                    rw [hsig_eq, hN_eq] at hq
                    have hsig_b : ∀ (p k : ℕ), p.Prime →
                        UALBF.sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i :=
                      fun _ _ hp => UALBF.Pure.DivisorSum.sigma_pp_eq_geom hp
                    have h3s : UALBF.sigma (minPrimePower true 3) = 121 := by
                      rw [show minPrimePower true 3 = 3 ^ 4 by decide, hsig_b 3 4 (by decide)]; decide
                    have h7s : UALBF.sigma (minPrimePower true 7) = 2801 := by
                      rw [show minPrimePower true 7 = 7 ^ 4 by decide, hsig_b 7 4 (by decide)]; decide
                    have h13s : UALBF.sigma (minPrimePower true 13) = 5229043 := by
                      rw [show minPrimePower true 13 = 13 ^ 6 by decide, hsig_b 13 6 (by decide)]; decide
                    have h41s : UALBF.sigma (minPrimePower true 41) = 1723 := by
                      rw [show minPrimePower true 41 = 41 ^ 2 by decide, hsig_b 41 2 (by decide)]; decide
                    have h71s : UALBF.sigma (minPrimePower true 71) = 5113 := by
                      rw [show minPrimePower true 71 = 71 ^ 2 by decide, hsig_b 71 2 (by decide)]; decide
                    have h89s : UALBF.sigma (minPrimePower true 89) = 8011 := by
                      rw [show minPrimePower true 89 = 89 ^ 2 by decide, hsig_b 89 2 (by decide)]; decide
                    have h167s : UALBF.sigma (minPrimePower true 167) = 28057 := by
                      rw [show minPrimePower true 167 = 167 ^ 2 by decide, hsig_b 167 2 (by decide)]; decide
                    rw [h3s, h7s, h13s, h41s, h71s, h89s, h167s] at hq
                    rcases hb_cases with rfl | rfl | rfl
                    · have hbs : UALBF.sigma (minPrimePower true 593) = 352243 := by
                        rw [show minPrimePower true 593 = 593 ^ 2 by decide, hsig_b 593 2 (by decide)]; decide
                      rw [hbs] at hq; revert hq; decide
                    · have hbs : UALBF.sigma (minPrimePower true 617) = 381307 := by
                        rw [show minPrimePower true 617 = 617 ^ 2 by decide, hsig_b 617 2 (by decide)]; decide
                      rw [hbs] at hq; revert hq; decide
                    · have hbs : UALBF.sigma (minPrimePower true 647) = 419257 := by
                        rw [show minPrimePower true 647 = 647 ^ 2 by decide, hsig_b 647 2 (by decide)]; decide
                      rw [hbs] at hq; revert hq; decide
                · have hb2 : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb_pr.two_le
                  have hb_lo : ((4665600 : ℚ) / 4579003) * (88 / 89) * (238 / 239) ≤
                      (b : ℚ) / ((b : ℚ) - 1) := by norm_num at h_e89_lo; linarith
                  rw [le_div_iff₀ (by linarith)] at hb_lo; norm_num at hb_lo
                  have hb308 : b < 309 := by
                    have : (b : ℚ) < 309 := by linarith
                    exact_mod_cast this
                  have := checkExpGeFourBelow_sound 240 [] 309 (by decide) b hb308
                    (primeCand_of_prime hb_pr (by omega)) (by omega) (by simp)
                  omega
                · have ha_le : (a : ℚ) / ((a : ℚ) - 1) ≤ (311 : ℚ) / 310 := by
                    have h := euler_factor_le_of_le (by decide : 2 ≤ 311) ha311; norm_num at h ⊢; exact h
                  have hb_le : (b : ℚ) / ((b : ℚ) - 1) ≤ (311 : ℚ) / 310 := by
                    have h := euler_factor_le_of_le (by decide : 2 ≤ 311) (by omega : 311 ≤ b)
                    norm_num at h ⊢; exact h
                  have ha_nn : (0 : ℚ) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
                    have : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha_pr.two_le
                    exact div_nonneg (by linarith) (by linarith)
                  have hb_nn : (0 : ℚ) ≤ (b : ℚ) / ((b : ℚ) - 1) := by
                    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb_pr.two_le
                    exact div_nonneg (by linarith) (by linarith)
                  have hprod_le : ((a : ℚ) / ((a : ℚ) - 1)) * ((b : ℚ) / ((b : ℚ) - 1)) ≤
                      ((311 : ℚ) / 310) * ((311 : ℚ) / 310) :=
                    mul_le_mul ha_le hb_le hb_nn (by norm_num)
                  linarith
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact h_pair q0 r0 hS89_eq hlt
            · exact h_pair r0 q0 (by rw [hS89_eq, Finset.pair_comm]) hgt
        · have hcard : ([67, 167, 239] : List ℕ).toFinset.card ≤ S71.card := by
            rw [show ([67, 167, 239] : List ℕ).toFinset.card = 3 by decide, hS71_card]; omega
          have hpr_no89 : ∀ p ∈ S71, p.Prime ∧ 53 ≤ p ∧ p ∉ ([71, 89] : List ℕ) := by
            intro p hp
            have ⟨hpr, h53, hnot⟩ := hS71_pr53 p hp
            have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2).2).2.1
            have hne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hpr, h53, hnot, hne89⟩
          exact lower_euler_bound_of_fixed (P₀ := 303)
            (le_trans (le_of_eq h_split71) (prod_minPrimePower_le h_qpn true (fun _ => h3)))
            (by decide) (by decide) (by decide) (by decide) (by decide) hcard hpr_no89 h_e71_lo
            W_1b_7_13_41_71_no89_winner_le small_1b_7_13_41_71_no89_lag cutoff_1b_7_13_41_71_no89_lag
            bound_1b_7_13_41_71_no89_nat
      · have hcard : ([p43, 89, 167, 239] : List ℕ).toFinset.card ≤ S41.card := by
          rw [show ([p43, 89, 167, 239] : List ℕ).toFinset.card = 4 by decide, hS41_card]; omega
        have hpr_no71 : ∀ p ∈ S41, p.Prime ∧ 31 ≤ p ∧ p ∉ ([41, 71] : List ℕ) := by
          intro p hp
          have ⟨hpr, h31, hnot⟩ := hS41_pr31 p hp
          have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2).2.1
          have hne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h31, hnot, hne71⟩
        exact lower_euler_bound_of_fixed (P₀ := 301)
          (le_trans (le_of_eq h_split41) (prod_minPrimePower_le h_qpn true (fun _ => h3)))
          (by decide) (by decide) (by decide) (by decide) (by decide) hcard hpr_no71 h_e41_lo
          W_1b_7_13_41_no71_winner_le small_1b_7_13_41_no71_lag cutoff_1b_7_13_41_no71_lag
          bound_1b_7_13_41_no71_nat
    · have hcard : W_1aii_list.toFinset.card ≤ S41.card := by rw [W_1aii_card, hS41_card]; omega
      have h_prod_v3 : ((3 ^ 12) * minPrimePower true 7 * minPrimePower true 13 *
          minPrimePower true 41) * ∏ p ∈ S41, minPrimePower true p ≤ N := by
        calc ((3 ^ 12) * minPrimePower true 7 * minPrimePower true 13 *
                minPrimePower true 41) * ∏ p ∈ S41, minPrimePower true p
            = (3 ^ 12) * (minPrimePower true 7 * (minPrimePower true 13 *
                (minPrimePower true 41 * ∏ p ∈ S41, minPrimePower true p))) := by ring
          _ = (3 ^ 12) * ∏ p ∈ S, minPrimePower true p := by
              rw [Finset.mul_prod_erase S13 (minPrimePower true) h41_S13,
                Finset.mul_prod_erase S7 (minPrimePower true) h13_S7,
                Finset.mul_prod_erase S (minPrimePower true) h7_S]
          _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12
      exact upper_euler_bound_of_fixed (P₀ := 312) h_prod_v3 (by decide) (by decide) (by decide)
        (by decide) (by decide) W_1aii_nodup hcard
        (fun p hp => ⟨(hS41_pr31 p hp).1, by have := (hS41_pr31 p hp).2.1; omega, by simp⟩)
        h_e41_hi W_1b_7_17_23_winner_le small_1b_7_17_23_upper cutoff_1b_7_17_23_upper
        bound_1b_7_13_41_v3_12_nat
  · have hcard : ([71, 89, 167, 239, 311] : List ℕ).toFinset.card ≤ S13.card := by
      rw [show ([71, 89, 167, 239, 311] : List ℕ).toFinset.card = 5 by decide, hS13_card]; omega
    have hpr_no41 : ∀ p ∈ S13, p.Prime ∧ 19 ≤ p ∧ p ∉ ([17, 41] : List ℕ) := by
      intro p hp
      have ⟨hpr, h19, hnot⟩ := hprime p hp
      have hp_dvd := (Nat.mem_primeFactors.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
      have hne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hpr, h19, hnot, hne41⟩
    exact upper_euler_bound_of_fixed (P₀ := 312)
      (le_trans (le_of_eq h_split13) (prod_minPrimePower_le h_qpn true (fun _ => h3)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hcard hpr_no41
      h_euler_S13 bound_1b_7_13_no41_winner_le small_1b_7_13_no41_upper cutoff_1b_7_13_no41_upper
      bound_1b_7_13_no41_nat

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
