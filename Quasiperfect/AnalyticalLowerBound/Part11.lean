import Quasiperfect.AnalyticalLowerBound.Part10

/-!
# Analytical Lower Bound — Part 11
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

/-- Subcase 1a-iii, Branch 2 (`31 ∣ N, 41 ∤ N`): splits on `val_3_mod_12`, `ω ≥ 8`, and
    `71, 89, 167 ∣ N` to yield `N ≥ 2.47 × 10^32 > 1.1971 × 10^32`. -/
lemma subcase_1aiii_31_no41 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h31 : 31 ∣ N) (h41 : ¬(41 ∣ N))
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h_omega : 7 ≤ N.primeFactors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23) :
    119713742078038346977614370919309 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S1 := N.primeFactors.erase 3
  set S := S1.erase 5
  have h5_S1 : 5 ∈ S1 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have h31_mem : 31 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h31, hN_ne⟩
  have h31_S : 31 ∈ S :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h31_mem⟩⟩
  set S31 := S.erase 31
  have hprime : ∀ p ∈ S31, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41] : List ℕ) := by
    intro p hp
    have ha := Finset.mem_erase.mp hp
    have ⟨hpr, h19, hne23⟩ := hS_prime19 p ha.2
    have hp_dvd :=
      (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2.1
    have hp_ne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
    exact ⟨hpr, h19, by simp [hne23, ha.1, hp_ne41]⟩
  have h_split :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
        ∏ p ∈ S31, minPrimePower true p = ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5),
      Finset.mul_prod_erase S (minPrimePower true) h31_S,
      mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S1 (minPrimePower true) h5_S1,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  rcases val_3_eq_4_or_ge_12 h_qpn h3_mem with hv3_4 | hv3_ge12
  · by_cases hom8 : 8 ≤ N.primeFactors.card
    · have hcard : W_5_no41_list.toFinset.card ≤ S31.card := by
        rw [W_5_no41_card, Finset.card_erase_of_mem h31_S,
          Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
        omega
      have h_sub :=
        prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide) hcard
          hprime W_5_no41_le small_31_no41_om8_ge
      calc 119713742078038346977614370919309
          ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              ∏ p ∈ W_5_no41_list.toFinset, minPrimePower true p := prod_W_31_no41_om8
        _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              ∏ p ∈ S31, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · have hS31_card : S31.card = 4 := by
        rw [Finset.card_erase_of_mem h31_S, Finset.card_erase_of_mem h5_S1,
          Finset.card_erase_of_mem h3_mem]
        omega
      by_cases h71 : 71 ∣ N
      · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
        have h71_S31 : 71 ∈ S31 :=
          Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩
        set S71 := S31.erase 71
        have hS71_card : S71.card = 3 := by rw [Finset.card_erase_of_mem h71_S31, hS31_card]
        have h_split71 :
            minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              minPrimePower true 71 * ∏ p ∈ S71, minPrimePower true p =
            ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31),
            Finset.mul_prod_erase S31 (minPrimePower true) h71_S31, h_split]
        by_cases h89 : 89 ∣ N
        · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
          have h89_S71 : 89 ∈ S71 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩
          set S89 := S71.erase 89
          have hS89_card : S89.card = 2 := by rw [Finset.card_erase_of_mem h89_S71, hS71_card]
          have h_split89 :
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                minPrimePower true 71 * minPrimePower true 89 * ∏ p ∈ S89, minPrimePower true p =
              ∏ p ∈ N.primeFactors, minPrimePower true p := by
            rw [mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
              minPrimePower true 71),
              Finset.mul_prod_erase S71 (minPrimePower true) h89_S71, h_split71]
          by_cases h167 : 167 ∣ N
          · have h167_mem : 167 ∈ N.primeFactors :=
              Nat.mem_primeFactors.mpr ⟨by decide, h167, hN_ne⟩
            have h167_S89 : 167 ∈ S89 :=
              Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
                  Finset.mem_erase.mpr ⟨by decide, h167_mem⟩⟩⟩⟩⟩
            set S167 := S89.erase 167
            have hS167_card : S167.card = 1 := by rw [Finset.card_erase_of_mem h167_S89, hS89_card]
            obtain ⟨q, hS167_eq⟩ := Finset.card_eq_one.mp hS167_card
            have hq_S167 : q ∈ S167 := by simp [hS167_eq]
            have ha := Finset.mem_erase.mp hq_S167
            have hb := Finset.mem_erase.mp ha.2
            have hc := Finset.mem_erase.mp hb.2
            have ⟨hq_pr, hq_19, hq_not⟩ := hprime q hc.2
            have h_lo := abundancy_v3_eq_4_euler_lower h_qpn h3_mem hv3_4
            have h_euler_S1 :
                ∏ p ∈ S1, ((p : ℚ) / ((p : ℚ) - 1)) =
                  ((5 : ℚ) / 4) * ((31 : ℚ) / 30) * ((71 : ℚ) / 70) * ((89 : ℚ) / 88) *
                    ((167 : ℚ) / 166) * ((q : ℚ) / ((q : ℚ) - 1)) := by
              have h1 := Finset.mul_prod_erase S89 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h167_S89
              have h2 := Finset.mul_prod_erase S71 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S71
              have h3' := Finset.mul_prod_erase S31 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_S31
              have h4 := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h31_S
              have h5' := Finset.mul_prod_erase S1 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_S1
              rw [show S89.erase 167 = S167 from rfl, hS167_eq, Finset.prod_singleton] at h1
              rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4; rw [← h4] at h5'
              dsimp only at h5'
              simp only [Nat.cast_ofNat] at h5'
              rw [← h5']; ring
            rw [h_euler_S1] at h_lo
            have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
            have hq_lo : (162 : ℚ) / 121 * (4 / 5) * (30 / 31) * (70 / 71) * (88 / 89) *
                (166 / 167) < (q : ℚ) / ((q : ℚ) - 1) := by linarith
            rw [lt_div_iff₀ (by linarith)] at hq_lo
            have hq_lt_q : (q : ℚ) < (229 : ℚ) := by linarith
            have hq_lt229 : q < 229 := by exact_mod_cast hq_lt_q
            have hq_not' : q ∉ ([23, 31, 41, 71, 89, 167] : List ℕ) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
              exact ⟨hq_not.1, hq_not.2.1, hq_not.2.2, hc.1, hb.1, ha.1⟩
            have hq_pow : p43 ^ 4 ≤ minPrimePower true q :=
              checkSmallBelowExcl_sound true 19 (p43 ^ 4) [] [23, 31, 41, 71, 89, 167] 229
                small_31_no41_71_89_167_ge43_4 q hq_lt229 (primeCand_of_prime hq_pr (by omega))
                hq_19 (by simp) hq_not'
            have h_nat :
                119713742078038346977614370919309 ≤
                  minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                    minPrimePower true 71 * minPrimePower true 89 * minPrimePower true 167 *
                    (p43 ^ 4) := by decide
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                    minPrimePower true 71 * minPrimePower true 89 * minPrimePower true 167 *
                    (p43 ^ 4) := h_nat
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                    minPrimePower true 71 * minPrimePower true 89 * minPrimePower true 167 *
                    minPrimePower true q := Nat.mul_le_mul_left _ hq_pow
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := by
                  rw [← Finset.prod_singleton (minPrimePower true) q, ← hS167_eq,
                    mul_assoc (minPrimePower true 3 * minPrimePower true 5 *
                      minPrimePower true 31 * minPrimePower true 71 * minPrimePower true 89),
                    Finset.mul_prod_erase S89 (minPrimePower true) h167_S89, h_split89]
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
          · have hcard : W_2_239_list.toFinset.card ≤ S89.card := by
              rw [W_2_239_card, hS89_card]
            have hprime89 :
                ∀ p ∈ S89, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, 71, 89, 167] : List ℕ) := by
              intro p hp
              have ha := Finset.mem_erase.mp hp
              have hb := Finset.mem_erase.mp ha.2
              have ⟨hpr, h19, hnot⟩ := hprime p hb.2
              have hp_dvd :=
                (Nat.mem_primeFactors.mp
                  (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hb.2).2).2).2).2.1
              have hp_ne167 : p ≠ 167 := fun heq => h167 (heq ▸ hp_dvd)
              simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
              exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2, hb.1, ha.1, hp_ne167⟩
            have h_sub :=
              prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
                hcard hprime89 W_2_239_le small_31_no41_71_89_no167_ge
            calc 119713742078038346977614370919309
                ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                    minPrimePower true 71 * minPrimePower true 89 *
                    ∏ p ∈ W_2_239_list.toFinset, minPrimePower true p := prod_W_31_no41_71_89_no167
              _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                    minPrimePower true 71 * minPrimePower true 89 *
                    ∏ p ∈ S89, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
              _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split89
              _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
        · have hcard : W_3_167_list.toFinset.card ≤ S71.card := by
            rw [W_3_167_card, hS71_card]
          have hprime71 :
              ∀ p ∈ S71, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, 71, 89] : List ℕ) := by
            intro p hp
            have ha := Finset.mem_erase.mp hp
            have ⟨hpr, h19, hnot⟩ := hprime p ha.2
            have hp_dvd :=
              (Nat.mem_primeFactors.mp
                (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ha.2).2).2).2).2.1
            have hp_ne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
            exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2, ha.1, hp_ne89⟩
          have h_sub :=
            prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
              hcard hprime71 W_3_167_le small_31_no41_71_no89_ge
          calc 119713742078038346977614370919309
              ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                  minPrimePower true 71 *
                  ∏ p ∈ W_3_167_list.toFinset, minPrimePower true p := prod_W_31_no41_71_no89
            _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                  minPrimePower true 71 * ∏ p ∈ S71, minPrimePower true p :=
                Nat.mul_le_mul_left _ h_sub
            _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split71
            _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
      · have hcard : W_4_89_list.toFinset.card ≤ S31.card := by
          rw [W_4_89_card, hS31_card]
        have hprime_no71 :
            ∀ p ∈ S31, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, 71] : List ℕ) := by
          intro p hp
          have ⟨hpr, h19, hnot⟩ := hprime p hp
          have hp_dvd :=
            (Nat.mem_primeFactors.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2.1
          have hp_ne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
          exact ⟨hpr, h19, hnot.1, hnot.2.1, hnot.2.2, hp_ne71⟩
        have h_sub :=
          prod_minPrimePower_ge_of_cutoff_excl (P₀ := 312) (by decide) (by decide) (by decide)
            hcard hprime_no71 W_4_89_le small_31_no41_no71_ge
        calc 119713742078038346977614370919309
            ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                ∏ p ∈ W_4_89_list.toFinset, minPrimePower true p := prod_W_31_no41_no71
          _ ≤ minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 31 *
                ∏ p ∈ S31, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
          _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split
          _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hcard : W_4_no41_list.toFinset.card ≤ S31.card := by
      rw [W_4_no41_card, Finset.card_erase_of_mem h31_S,
        Finset.card_erase_of_mem h5_S1, Finset.card_erase_of_mem h3_mem]
      omega
    have h_sub :=
      prod_minPrimePower_ge_of_cutoff_excl (P₀ := 240) (by decide) (by decide) (by decide) hcard
        hprime W_4_no41_le small_31_no41_ge
    have h_split_v3 :
        (3 ^ 12) * minPrimePower true 5 * minPrimePower true 31 *
          ∏ p ∈ S31, minPrimePower true p = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := by
      rw [mul_assoc (3 ^ 12 * minPrimePower true 5),
        Finset.mul_prod_erase S (minPrimePower true) h31_S,
        mul_assoc (3 ^ 12), Finset.mul_prod_erase S1 (minPrimePower true) h5_S1]
    calc 119713742078038346977614370919309
        ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 31 *
            ∏ p ∈ W_4_no41_list.toFinset, minPrimePower true p := prod_W_31_no41_v3_12
      _ ≤ (3 ^ 12) * minPrimePower true 5 * minPrimePower true 31 *
            ∏ p ∈ S31, minPrimePower true p := Nat.mul_le_mul_left _ h_sub
      _ = (3 ^ 12) * ∏ p ∈ S1, minPrimePower true p := h_split_v3
      _ ≤ N := prod_minPrimePower_le_with_v3 h_qpn h3 h3_mem hv3_ge12

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
