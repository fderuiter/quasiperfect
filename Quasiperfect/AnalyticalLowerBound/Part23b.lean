import Quasiperfect.AnalyticalLowerBound.Part22c

/-!
# Analytical Lower Bound — Part 23b

Five-way case split of the `3, 7, 17, 23 ∣ N; 5 ∤ N; ω(N) = 8` exponent-bump branch
on `41`, `71`, `89`, and `167`, lifting its floor from `5.8598 × 10^32` to
`1002761148768862109645658188039841` (`1.00276 × 10^33`).

Zero `sorry`, zero custom axioms, zero `native_decide`.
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

private lemma elem_euler_le_prod {T : Finset ℕ} {p : ℕ} (hp : p ∈ T)
    (hT2 : ∀ t ∈ T, 2 ≤ t) :
    ((p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ t ∈ T, ((t : ℚ) / ((t : ℚ) - 1)) := by
  rw [← Finset.mul_prod_erase T (fun t => (t : ℚ) / ((t : ℚ) - 1)) hp]
  have h1 : (1 : ℚ) ≤ ∏ t ∈ T.erase p, ((t : ℚ) / ((t : ℚ) - 1)) :=
    Finset.one_le_prod (fun t ht => by
      have ht2 : (2 : ℚ) ≤ (t : ℚ) := by exact_mod_cast hT2 t (Finset.mem_erase.mp ht).2
      rw [one_le_div (by linarith)]; linarith)
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hT2 p hp
  have hp_nn : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
  nlinarith

set_option maxHeartbeats 800000 in
/-- Five-way split of the `3, 7, 17, 23 ∣ N; 5 ∤ N; ω(N) = 8` exponent-bump branch
    on `41`, `71`, `89`, and `167`:
    - `41 ∣ N` (`p ≥ 121`, `W = [167, 239, 311]`): `≥ 1177338766058301000772354900588929`
    - `41, 71 ∤ N` (`W = [89, 167, 239, 311]`): `≥ 5547709914305652722854148225797089`
    - `41, 89 ∤ N`, `71 ∣ N` (`W = [167, 239, 311]`): `≥ 3530615538191490389585628229547169`
    - `41 ∤ N`, `71, 89, 167 ∣ N` (`p ≥ 647`): `≥ 2118958362329700650893338246722001`
    - `41, 167 ∤ N`, `71, 89 ∣ N` (`p ≥ 131`, `W = [239, 311]`):
      `≥ 1002761148768862109645658188039841`. -/
lemma qpn_lower_bound_div_3_not_div_5_div_7_17_23_bump {N : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hom8 : N.primeFactors.card = 8)
    (h3_mem : 3 ∈ N.primeFactors) (h7_mem : 7 ∈ N.primeFactors)
    (h17_mem : 17 ∈ N.primeFactors) (h23_mem : 23 ∈ N.primeFactors)
    (hprime : ∀ p ∈ (((N.primeFactors.erase 3).erase 7).erase 17).erase 23,
      p.Prime ∧ 30 ≤ p ∧ p ∉ ([] : List ℕ))
    (h_17sq_mul : 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N) :
    1002761148768862109645658188039841 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S := N.primeFactors.erase 3
  have h7_S : 7 ∈ S := Finset.mem_erase.mpr ⟨by decide, h7_mem⟩
  set S7 := S.erase 7
  have h17_S7 : 17 ∈ S7 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h17_mem⟩⟩
  set S17 := S7.erase 17
  have h23_S17 : 23 ∈ S17 :=
    Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23_mem⟩⟩⟩
  set S23 := S17.erase 23
  have hS23_card : S23.card = 4 := by
    rw [Finset.card_erase_of_mem h23_S17, Finset.card_erase_of_mem h17_S7,
      Finset.card_erase_of_mem h7_S, Finset.card_erase_of_mem h3_mem, hom8]
  have h_split23 :
      (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p := by
    rw [mul_assoc (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17),
      Finset.mul_prod_erase S17 (minPrimePower true) h23_S17,
      mul_assoc (minPrimePower true 3 * minPrimePower true 7),
      Finset.mul_prod_erase S7 (minPrimePower true) h17_S7,
      mul_assoc (minPrimePower true 3),
      Finset.mul_prod_erase S (minPrimePower true) h7_S,
      Finset.mul_prod_erase N.primeFactors (minPrimePower true) h3_mem]
  have h_euler_S23 :
      ∏ p ∈ S23, ((p : ℚ) / ((p : ℚ) - 1)) < (1768096 : ℚ) / 1710625 := by
    have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
    have ha := Finset.mul_prod_erase S17 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h23_S17
    have hb := Finset.mul_prod_erase S7 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h17_S7
    have hc := Finset.mul_prod_erase S (fun p => (p : ℚ) / ((p : ℚ) - 1)) h7_S
    have hd := Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem
    rw [← ha] at hb; rw [← hb] at hc; rw [← hc] at hd
    dsimp only at hd; rw [← hd] at h_lt; simp only [Nat.cast_ofNat] at h_lt
    linarith
  by_cases h41 : 41 ∣ N
  · have h41_mem : 41 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h41, hN_ne⟩
    have h41_S23 : 41 ∈ S23 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
      ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩⟩
    set S41 := S23.erase 41
    have hS41_card : S41.card = 3 := by rw [Finset.card_erase_of_mem h41_S23, hS23_card]
    have h_euler_S41 : ∏ p ∈ S41, ((p : ℚ) / ((p : ℚ) - 1)) <
        ((1768096 : ℚ) / 1710625) * (40 / 41) := by
      have ha := Finset.mul_prod_erase S23 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h41_S23
      dsimp only at ha; rw [← ha] at h_euler_S23; simp only [Nat.cast_ofNat] at h_euler_S23
      linarith
    have hpr41 : ∀ p ∈ S41, p.Prime ∧ 121 ≤ p ∧ p ∉ ([] : List ℕ) := by
      intro p hp
      have hpr := (hprime p (Finset.mem_erase.mp hp).2).1
      have hle := lt_of_le_of_lt
        (elem_euler_le_prod hp (fun t ht => (hprime t (Finset.mem_erase.mp ht).2).1.two_le))
        h_euler_S41
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpr.two_le
      rw [div_lt_iff₀ (by linarith)] at hle; norm_num at hle
      have h120 : (120 : ℚ) < (p : ℚ) := by linarith
      have : 120 < p := by exact_mod_cast h120
      exact ⟨hpr, by omega, by simp⟩
    have hcard : ([167, 239, 311] : List ℕ).toFinset.card ≤ S41.card := by
      rw [show ([167, 239, 311] : List ℕ).toFinset.card = 3 by decide, hS41_card]
    have h_sub := prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 311 ^ 2) (P₀ := 312)
      (by decide) (by decide) (by decide) hcard hpr41 (by decide) (by decide)
    calc 1002761148768862109645658188039841
        ≤ 17 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true 23) * (minPrimePower true 41 *
            ∏ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p)) := by decide
      _ ≤ 17 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true 23) * (minPrimePower true 41 *
            ∏ p ∈ S41, minPrimePower true p)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_sub))
      _ = 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by
          rw [Finset.mul_prod_erase S23 (minPrimePower true) h41_S23, h_split23]
      _ ≤ N := h_17sq_mul
  · by_cases h71 : 71 ∣ N
    · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
      have h71_S23 : 71 ∈ S23 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
        ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩
      set S71 := S23.erase 71
      have hS71_card : S71.card = 3 := by rw [Finset.card_erase_of_mem h71_S23, hS23_card]
      have h_euler_S71 : ∏ p ∈ S71, ((p : ℚ) / ((p : ℚ) - 1)) <
          ((1768096 : ℚ) / 1710625) * (70 / 71) := by
        have ha := Finset.mul_prod_erase S23 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h71_S23
        dsimp only at ha; rw [← ha] at h_euler_S23; simp only [Nat.cast_ofNat] at h_euler_S23
        linarith
      by_cases h89 : 89 ∣ N
      · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
        have h89_S71 : 89 ∈ S71 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
          ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
            ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩⟩
        set S89 := S71.erase 89
        have hS89_card : S89.card = 2 := by rw [Finset.card_erase_of_mem h89_S71, hS71_card]
        have h_euler_S89 : ∏ p ∈ S89, ((p : ℚ) / ((p : ℚ) - 1)) <
            ((1768096 : ℚ) / 1710625) * (70 / 71) * (88 / 89) := by
          have ha := Finset.mul_prod_erase S71 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h89_S71
          dsimp only at ha; rw [← ha] at h_euler_S71; simp only [Nat.cast_ofNat] at h_euler_S71
          linarith
        by_cases h167 : 167 ∣ N
        · have h167_mem : 167 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h167, hN_ne⟩
          have h167_S89 : 167 ∈ S89 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
            ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
              ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
                ⟨by decide, h167_mem⟩⟩⟩⟩⟩⟩
          set S167 := S89.erase 167
          have hS167_card : S167.card = 1 := by rw [Finset.card_erase_of_mem h167_S89, hS89_card]
          obtain ⟨q, hS167_eq⟩ := Finset.card_eq_one.mp hS167_card
          have hq_S167 : q ∈ S167 := by simp [hS167_eq]
          have hq_pr := (hprime q (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp hq_S167).2).2).2).1
          have h_euler_q : ((q : ℚ) / ((q : ℚ) - 1)) <
              ((1768096 : ℚ) / 1710625) * (70 / 71) * (88 / 89) * (166 / 167) := by
            have ha := Finset.mul_prod_erase S89 (fun p => (p : ℚ) / ((p : ℚ) - 1)) h167_S89
            rw [show S89.erase 167 = S167 from rfl, hS167_eq, Finset.prod_singleton] at ha
            dsimp only at ha; rw [← ha] at h_euler_S89; simp only [Nat.cast_ofNat] at h_euler_S89
            linarith
          have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
          rw [div_lt_iff₀ (by linarith)] at h_euler_q; norm_num at h_euler_q
          have hq644 : 644 ≤ q := by
            have : (643 : ℚ) < (q : ℚ) := by linarith
            have : 643 < q := by exact_mod_cast this
            omega
          have hq647 : 647 ≤ q := by
            by_contra hlt
            have hcases : q = 644 ∨ q = 645 ∨ q = 646 := by omega
            rcases hcases with rfl | rfl | rfl <;> exact absurd hq_pr (by decide)
          have hq_pow : 647 ^ 2 ≤ ∏ p ∈ S167, minPrimePower true p := by
            rw [hS167_eq, Finset.prod_singleton]
            exact le_trans (Nat.pow_le_pow_left hq647 2) (sq_le_minPrimePower true hq_pr.one_le)
          calc 1002761148768862109645658188039841
              ≤ 17 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) * (minPrimePower true 71 * (minPrimePower true 89 *
                  (minPrimePower true 167 * 647 ^ 2)))) := by decide
            _ ≤ 17 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) * (minPrimePower true 71 * (minPrimePower true 89 *
                  (minPrimePower true 167 * ∏ p ∈ S167, minPrimePower true p)))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq_pow))))
            _ = 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [Finset.mul_prod_erase S89 (minPrimePower true) h167_S89,
                  Finset.mul_prod_erase S71 (minPrimePower true) h89_S71,
                  Finset.mul_prod_erase S23 (minPrimePower true) h71_S23, h_split23]
            _ ≤ N := h_17sq_mul
        · have hpr89 : ∀ p ∈ S89, p.Prime ∧ 131 ≤ p ∧ p ∉ ([167] : List ℕ) := by
            intro p hp
            have hp23 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
            have hpr := (hprime p hp23).1
            have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
              (Finset.mem_erase.mp (Finset.mem_erase.mp hp23).2).2).2).2).2.1
            have hne167 : p ≠ 167 := fun heq => h167 (heq ▸ hp_dvd)
            have hle := lt_of_le_of_lt
              (elem_euler_le_prod hp (fun t ht =>
                (hprime t (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1.two_le))
              h_euler_S89
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpr.two_le
            rw [div_lt_iff₀ (by linarith)] at hle; norm_num at hle
            have h130 : (130 : ℚ) < (p : ℚ) := by linarith
            have : 130 < p := by exact_mod_cast h130
            exact ⟨hpr, by omega, by simp [hne167]⟩
          have hcard : ([239, 311] : List ℕ).toFinset.card ≤ S89.card := by
            rw [show ([239, 311] : List ℕ).toFinset.card = 2 by decide, hS89_card]
          have h_sub := prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 311 ^ 2)
            (P₀ := 312) (by decide) (by decide) (by decide) hcard hpr89 (by decide) (by decide)
          calc 1002761148768862109645658188039841
              ≤ 17 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) * (minPrimePower true 71 * (minPrimePower true 89 *
                  ∏ p ∈ ([239, 311] : List ℕ).toFinset, minPrimePower true p))) := by decide
            _ ≤ 17 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                  minPrimePower true 23) * (minPrimePower true 71 * (minPrimePower true 89 *
                  ∏ p ∈ S89, minPrimePower true p))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                  (Nat.mul_le_mul_left _ h_sub)))
            _ = 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by
                rw [Finset.mul_prod_erase S71 (minPrimePower true) h89_S71,
                  Finset.mul_prod_erase S23 (minPrimePower true) h71_S23, h_split23]
            _ ≤ N := h_17sq_mul
      · have hpr71 : ∀ p ∈ S71, p.Prime ∧ 30 ≤ p ∧ p ∉ ([41, 71, 89] : List ℕ) := by
          intro p hp
          have hp23 := (Finset.mem_erase.mp hp).2
          have ⟨hpr, h30, _⟩ := hprime p hp23
          have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp hp23).2).2).2).2).2.1
          have hne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
          have hne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
          exact ⟨hpr, h30, by simp [hne41, (Finset.mem_erase.mp hp).1, hne89]⟩
        have hcard : ([167, 239, 311] : List ℕ).toFinset.card ≤ S71.card := by
          rw [show ([167, 239, 311] : List ℕ).toFinset.card = 3 by decide, hS71_card]
        have h_sub := prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 311 ^ 2) (P₀ := 312)
          (by decide) (by decide) (by decide) hcard hpr71 (by decide) (by decide)
        calc 1002761148768862109645658188039841
            ≤ 17 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true 23) * (minPrimePower true 71 *
                ∏ p ∈ ([167, 239, 311] : List ℕ).toFinset, minPrimePower true p)) := by decide
          _ ≤ 17 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
                minPrimePower true 23) * (minPrimePower true 71 *
                ∏ p ∈ S71, minPrimePower true p)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_sub))
          _ = 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by
              rw [Finset.mul_prod_erase S23 (minPrimePower true) h71_S23, h_split23]
          _ ≤ N := h_17sq_mul
    · have hpr_no41_71 : ∀ p ∈ S23, p.Prime ∧ 30 ≤ p ∧ p ∉ ([41, 71] : List ℕ) := by
        intro p hp
        have ⟨hpr, h30, _⟩ := hprime p hp
        have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).2).2).2.1
        have hne41 : p ≠ 41 := fun heq => h41 (heq ▸ hp_dvd)
        have hne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
        exact ⟨hpr, h30, by simp [hne41, hne71]⟩
      have hcard : ([89, 167, 239, 311] : List ℕ).toFinset.card ≤ S23.card := by
        rw [show ([89, 167, 239, 311] : List ℕ).toFinset.card = 4 by decide, hS23_card]
      have h_sub := prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 311 ^ 2) (P₀ := 312)
        (by decide) (by decide) (by decide) hcard hpr_no41_71 (by decide) (by decide)
      calc 1002761148768862109645658188039841
          ≤ 17 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true 23) *
              ∏ p ∈ ([89, 167, 239, 311] : List ℕ).toFinset, minPrimePower true p) := by decide
        _ ≤ 17 ^ 2 * ((minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h_sub)
        _ = 17 ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p := by rw [h_split23]
        _ ≤ N := h_17sq_mul

/-- Helper for the `7, 17, 23 ∣ N`, `¬(41 ∣ N)`, `¬(43 ∣ N)`, `all_eq`, `q ≠ 67` sub-branch. -/
lemma qpn_lower_bound_div_3_not_div_5_div_7_17_23_all_eq_no41_43_ne67 [FloorTableValid] {N q : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors)
    (h7_S : 7 ∈ N.primeFactors.erase 3)
    (h17_S7 : 17 ∈ (N.primeFactors.erase 3).erase 7)
    (h23_S17 : 23 ∈ ((N.primeFactors.erase 3).erase 7).erase 17)
    (hq_S23 : q ∈ (((N.primeFactors.erase 3).erase 7).erase 17).erase 23)
    (hS23_card4 : ((((N.primeFactors.erase 3).erase 7).erase 17).erase 23).card = 4)
    (h_split23 :
      (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
        minPrimePower true 23) *
        ∏ p ∈ (((N.primeFactors.erase 3).erase 7).erase 17).erase 23, minPrimePower true p =
        ∏ p ∈ N.primeFactors, minPrimePower true p)
    (hprime_no41_43 :
      ∀ p ∈ (((N.primeFactors.erase 3).erase 7).erase 17).erase 23,
        p.Prime ∧ 30 ≤ p ∧ p ∉ ([41, p43] : List ℕ))
    (hq_exp4 : 4 ≤ minPrimeExp true q) (hq67 : q ≠ 67) :
    1002761148768862109645658188039841 ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  set S := N.primeFactors.erase 3
  set S7 := S.erase 7
  set S17 := S7.erase 17
  set S23 := S17.erase 23
  set S23q := S23.erase q
  have hS23q_card : S23q.card = 3 := by rw [Finset.card_erase_of_mem hq_S23, hS23_card4]
  have hq_pow : 79 ^ 4 ≤ minPrimePower true q := by
    have ⟨hq_pr, hq_30, hq_not⟩ := hprime_no41_43 q hq_S23
    by_cases hlt : q < 79
    · by_cases hq31 : q = 31
      · subst hq31; decide
      · exact checkExpGeFourPowerBelow_sound 19 (79 ^ 4) [23, 31, 41, p43, 67] 79
          exp_ge_four_power_below_79_no41 q hlt (primeCand_of_prime hq_pr (by omega))
          (by omega)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq_not ⊢
              exact ⟨by omega, hq31, hq_not.1, hq_not.2, hq67⟩) hq_exp4
    · exact le_trans (Nat.pow_le_pow_left (by omega) 4)
        (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
  by_cases h71 : 71 ∣ N
  · have h71_mem : 71 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h71, hN_ne⟩
    have hq_ne71 : q ≠ 71 := fun h => absurd (h ▸ hq_exp4) (by decide)
    have h71_S23q : 71 ∈ S23q := Finset.mem_erase.mpr ⟨hq_ne71.symm, Finset.mem_erase.mpr
      ⟨by decide, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
        ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h71_mem⟩⟩⟩⟩⟩
    set S71 := S23q.erase 71
    have hS71_card : S71.card = 2 := by rw [Finset.card_erase_of_mem h71_S23q, hS23q_card]
    by_cases h89 : 89 ∣ N
    · have h89_mem : 89 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h89, hN_ne⟩
      have hq_ne89 : q ≠ 89 := fun h => absurd (h ▸ hq_exp4) (by decide)
      have h89_S71 : 89 ∈ S71 := Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
        ⟨hq_ne89.symm, Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr
          ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
            Finset.mem_erase.mpr ⟨by decide, h89_mem⟩⟩⟩⟩⟩⟩
      set S89 := S71.erase 89
      have hS89_card : S89.card = 1 := by rw [Finset.card_erase_of_mem h89_S71, hS71_card]
      obtain ⟨r, hS89_eq⟩ := Finset.card_eq_one.mp hS89_card
      have hr_S89 : r ∈ S89 := by simp [hS89_eq]
      have h_e89 : ((q : ℚ) / ((q : ℚ) - 1)) * ((r : ℚ) / ((r : ℚ) - 1)) <
          ((1768096 : ℚ) / 1710625) * (70 / 71) * (88 / 89) := by
        have h_lt := euler_prod_lt_ceil_div_3 h_qpn h3
        let f : ℕ → ℚ := fun p => (p : ℚ) / ((p : ℚ) - 1)
        have h1 := Finset.mul_prod_erase S71 f h89_S71
        have h2 := Finset.mul_prod_erase S23q f h71_S23q
        have h3' := Finset.mul_prod_erase S23 f hq_S23
        have h4 := Finset.mul_prod_erase S17 f h23_S17
        have h5 := Finset.mul_prod_erase S7 f h17_S7
        have h6 := Finset.mul_prod_erase S f h7_S
        have h7' := Finset.mul_prod_erase N.primeFactors f h3_mem
        rw [show S71.erase 89 = S89 from rfl, hS89_eq, Finset.prod_singleton] at h1
        rw [← h1] at h2; rw [← h2] at h3'; rw [← h3'] at h4
        rw [← h4] at h5; rw [← h5] at h6; rw [← h6] at h7'
        dsimp only [f] at h7'; simp only [Nat.cast_ofNat] at h7'; rw [← h7'] at h_lt
        linarith
      have hq_pr := (hprime_no41_43 q hq_S23).1
      have hr_pr := (hprime_no41_43 r (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp hr_S89).2).2).2).1
      have hq2 : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
      have hr2 : (2 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr_pr.two_le
      have hq_ge1 : (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by rw [one_le_div (by linarith)]; linarith
      have hr_ge1 : (1 : ℚ) ≤ (r : ℚ) / ((r : ℚ) - 1) := by rw [one_le_div (by linarith)]; linarith
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) <
          ((1768096 : ℚ) / 1710625) * (70 / 71) * (88 / 89) := by nlinarith
      have hr_hi : (r : ℚ) / ((r : ℚ) - 1) <
          ((1768096 : ℚ) / 1710625) * (70 / 71) * (88 / 89) := by nlinarith
      rw [div_lt_iff₀ (by linarith)] at hq_hi hr_hi; norm_num at hq_hi hr_hi
      have hq133 : 133 ≤ q := by
        have : (132 : ℚ) < (q : ℚ) := by linarith
        have : 132 < q := by exact_mod_cast this
        omega
      have hr133 : 133 ≤ r := by
        have : (132 : ℚ) < (r : ℚ) := by linarith
        have : 132 < r := by exact_mod_cast this
        omega
      have hq_pow133 : 133 ^ 4 ≤ minPrimePower true q :=
        le_trans (Nat.pow_le_pow_left hq133 4) (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
      have hr_pow133 : 133 ^ 2 ≤ ∏ p ∈ S89, minPrimePower true p := by
        rw [hS89_eq, Finset.prod_singleton]
        exact le_trans (Nat.pow_le_pow_left hr133 2) (sq_le_minPrimePower true hr_pr.one_le)
      calc 1002761148768862109645658188039841
          ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true 23) * (133 ^ 4 * (minPrimePower true 71 *
              (minPrimePower true 89 * 133 ^ 2))) := by decide
        _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true 23) * (minPrimePower true q * (minPrimePower true 71 *
              (minPrimePower true 89 * ∏ p ∈ S89, minPrimePower true p))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow133
              (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hr_pow133)))
        _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p := by
            rw [Finset.mul_prod_erase S71 (minPrimePower true) h89_S71,
              Finset.mul_prod_erase S23q (minPrimePower true) h71_S23q,
              Finset.mul_prod_erase S23 (minPrimePower true) hq_S23]
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
    · have hcard : W_2_167_list.toFinset.card ≤ S71.card := by rw [W_2_167_card, hS71_card]
      have hpr_no89 : ∀ p ∈ S71, p.Prime ∧ 30 ≤ p ∧ p ∉ ([41, p43, 71, 89] : List ℕ) := by
        intro p hp
        have hp23 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2
        have ⟨hpr, h30, hnot⟩ := hprime_no41_43 p hp23
        have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
          (Finset.mem_erase.mp (Finset.mem_erase.mp hp23).2).2).2).2).2.1
        have hne89 : p ≠ 89 := fun heq => h89 (heq ▸ hp_dvd)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
        exact ⟨hpr, h30, hnot.1, hnot.2, (Finset.mem_erase.mp hp).1, hne89⟩
      have h_sub := prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 239 ^ 2)
        (P₀ := 240) (by decide) (by decide) (by decide) hcard hpr_no89 (by decide) (by decide)
      calc 1002761148768862109645658188039841
          ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true 23) * (79 ^ 4 * (minPrimePower true 71 *
              ∏ p ∈ W_2_167_list.toFinset, minPrimePower true p)) := by decide
        _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true 23) * (minPrimePower true q * (minPrimePower true 71 *
              ∏ p ∈ S71, minPrimePower true p)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow (Nat.mul_le_mul_left _ h_sub))
        _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
              minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p := by
            rw [Finset.mul_prod_erase S23q (minPrimePower true) h71_S23q,
              Finset.mul_prod_erase S23 (minPrimePower true) hq_S23]
        _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
        _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)
  · have hcard : W_3_89_list.toFinset.card ≤ S23q.card := by rw [W_3_89_card, hS23q_card]
    have hpr_no71 : ∀ p ∈ S23q, p.Prime ∧ 30 ≤ p ∧ p ∉ ([41, p43, 71] : List ℕ) := by
      intro p hp
      have hp23 := (Finset.mem_erase.mp hp).2
      have ⟨hpr, h30, hnot⟩ := hprime_no41_43 p hp23
      have hp_dvd := (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_erase.mp
        (Finset.mem_erase.mp (Finset.mem_erase.mp hp23).2).2).2).2).2.1
      have hne71 : p ≠ 71 := fun heq => h71 (heq ▸ hp_dvd)
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      exact ⟨hpr, h30, hnot.1, hnot.2, hne71⟩
    have h_sub := prod_minPrimePower_ge_of_cutoff_excl (div3 := true) (M := 239 ^ 2)
      (P₀ := 240) (by decide) (by decide) (by decide) hcard hpr_no71 (by decide) (by decide)
    calc 1002761148768862109645658188039841
        ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true 23) *
            (79 ^ 4 * ∏ p ∈ W_3_89_list.toFinset, minPrimePower true p) := by decide
      _ ≤ (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true 23) *
            (minPrimePower true q * ∏ p ∈ S23q, minPrimePower true p) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hq_pow h_sub)
      _ = (minPrimePower true 3 * minPrimePower true 7 * minPrimePower true 17 *
            minPrimePower true 23) * ∏ p ∈ S23, minPrimePower true p := by
          rw [Finset.mul_prod_erase S23 (minPrimePower true) hq_S23]
      _ = ∏ p ∈ N.primeFactors, minPrimePower true p := h_split23
      _ ≤ N := prod_minPrimePower_le h_qpn true (fun _ => h3)

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
