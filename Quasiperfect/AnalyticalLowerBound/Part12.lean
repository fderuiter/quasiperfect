import Quasiperfect.AnalyticalLowerBound.Part11

/-!
# Analytical Lower Bound — Part 12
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

/-- Shared `hexp4` helper for `subcase_1aiii_43_41_71` (`x = 71`, `L = 160`) and
    `subcase_1aiii_43_41_no71_89` (`x = 89`, `L = 110`): uses `exists_bump_or_all_eq_minPrimeExp`
    with `τ(N) ≥ 25515` (`1575 · 5 · 3 = 23625 < 25515`). -/
lemma subcase_1aiii_43_41_pair_exp4 {N x p q L : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h41_mem : 41 ∈ N.primeFactors) (h43_mem : p43 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (h_tau : 25515 ≤ N.divisors.card)
    (hS_prime19 : ∀ r ∈ (N.primeFactors.erase 3).erase 5, r.Prime ∧ 19 ≤ r ∧ r ≠ 23)
    {S_rem : Finset ℕ} (hSrem_eq : S_rem = (((N.primeFactors.erase 3).erase 5).erase p43).erase 41)
    (hx_rem : x ∈ S_rem) (hx_exp2 : minPrimeExp true x = 2)
    (hp_pr : p.Prime) (hq_pr : q.Prime) (hpq : p < q)
    (hS2_eq : S_rem.erase x = {p, q})
    (h_eq_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * minPrimePower true x *
        (minPrimePower true p * minPrimePower true q) =
      ∏ r ∈ N.primeFactors, minPrimePower true r)
    (hp_ge : L ≤ p) (hexp4 : 4 ≤ minPrimeExp true p)
    (h_bump_nat :
      2875229984422060080513468613367977 ≤
        19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
          minPrimePower true p43 * minPrimePower true x * (L ^ 4 * L ^ 2)))
    (h_eq_nat :
      2875229984422060080513468613367977 ≤
        minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
          minPrimePower true p43 * minPrimePower true x * (L ^ 8)) :
    2875229984422060080513468613367977 ≤ N := by
  have hp4 : L ^ 4 ≤ minPrimePower true p :=
    le_trans (Nat.pow_le_pow_left hp_ge 4) (Nat.pow_le_pow_right hp_pr.one_le hexp4)
  have hq2 : L ^ 2 ≤ minPrimePower true q :=
    le_trans (Nat.pow_le_pow_left (by omega) 2) (sq_le_minPrimePower true hq_pr.one_le)
  rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with ⟨r, hr_mem, hr_bump⟩ | hall
  · have hr19 : 19 ≤ r := by
      have hr_ne3 : r ≠ 3 := by
        intro heq; subst heq; have h3e : minPrimeExp true 3 = 4 := by decide
        omega
      have hr_ne5 : r ≠ 5 := by
        intro heq; subst heq; have h5e : minPrimeExp true 5 = 6 := by decide
        omega
      exact (hS_prime19 r (Finset.mem_erase.mpr ⟨hr_ne5,
        Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩)).2.1
    calc 2875229984422060080513468613367977
        ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true p43 * minPrimePower true x * (L ^ 4 * L ^ 2)) := h_bump_nat
      _ ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true p43 * minPrimePower true x *
            (minPrimePower true p * minPrimePower true q)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp4 hq2))
      _ = 19 ^ 2 * ∏ t ∈ N.primeFactors, minPrimePower true t := by rw [h_eq_pq]
      _ ≤ r ^ 2 * ∏ t ∈ N.primeFactors, minPrimePower true t :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr19 2)
      _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
  · have h_tau_eq :
        N.divisors.card =
          1575 * ((minPrimeExp true p + 1) * (minPrimeExp true q + 1)) := by
      rw [card_divisors_eq_prod_primeFactors (Nat.ne_of_gt h_qpn.1),
        Finset.prod_congr rfl (fun t ht => by rw [hall t ht])]
      have h5_S1 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
      have h43_S : p43 ∈ (N.primeFactors.erase 3).erase 5 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩
      have h41_S43 : 41 ∈ ((N.primeFactors.erase 3).erase 5).erase p43 :=
        Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
          Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
      rw [← Finset.mul_prod_erase N.primeFactors (fun t => minPrimeExp true t + 1) h3_mem,
        ← Finset.mul_prod_erase _ (fun t => minPrimeExp true t + 1) h5_S1,
        ← Finset.mul_prod_erase _ (fun t => minPrimeExp true t + 1) h43_S,
        ← Finset.mul_prod_erase _ (fun t => minPrimeExp true t + 1) h41_S43,
        ← hSrem_eq,
        ← Finset.mul_prod_erase S_rem (fun t => minPrimeExp true t + 1) hx_rem,
        hS2_eq, Finset.prod_pair (ne_of_lt hpq), hx_exp2]
      have h_base :
          (minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
            ((minPrimeExp true p43 + 1) * ((minPrimeExp true 41 + 1) * (2 + 1)))) = 1575 := by
        decide
      calc _ = ((minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
                ((minPrimeExp true p43 + 1) * ((minPrimeExp true 41 + 1) * (2 + 1))))) *
                ((minPrimeExp true p + 1) * (minPrimeExp true q + 1)) := by ring
        _ = 1575 * ((minPrimeExp true p + 1) * (minPrimeExp true q + 1)) := by rw [h_base]
    have hSrem_sub : S_rem ⊆ N.primeFactors := by
      rw [hSrem_eq]
      exact Finset.Subset.trans (Finset.erase_subset _ _)
        (Finset.Subset.trans (Finset.erase_subset _ _)
          (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)))
    have hp_mem : p ∈ N.primeFactors :=
      hSrem_sub (Finset.mem_erase.mp (by rw [hS2_eq]; simp : p ∈ S_rem.erase x)).2
    have hq_mem : q ∈ N.primeFactors :=
      hSrem_sub (Finset.mem_erase.mp (by rw [hS2_eq]; simp : q ∈ S_rem.erase x)).2
    obtain ⟨kp, hkp⟩ := qpn_factorization_even h_qpn p
    obtain ⟨kq, hkq⟩ := qpn_factorization_even h_qpn q
    rw [hall p hp_mem] at hkp; rw [hall q hq_mem] at hkq
    have hge2q : 2 ≤ minPrimeExp true q := minPrimeExp_ge_two true q
    have h_or : 6 ≤ minPrimeExp true p ∨ 4 ≤ minPrimeExp true q := by
      by_contra hnot
      have hp_eq4 : minPrimeExp true p = 4 := by omega
      have hq_eq2 : minPrimeExp true q = 2 := by omega
      rw [hp_eq4, hq_eq2] at h_tau_eq; omega
    have hpq_pow : L ^ 8 ≤ minPrimePower true p * minPrimePower true q := by
      rcases h_or with hp6 | hq4
      · calc L ^ 8 = L ^ 6 * L ^ 2 := by ring
          _ ≤ p ^ minPrimeExp true p * minPrimePower true q :=
              Nat.mul_le_mul
                (le_trans (Nat.pow_le_pow_left hp_ge 6) (Nat.pow_le_pow_right hp_pr.one_le hp6))
                hq2
      · calc L ^ 8 = L ^ 4 * L ^ 4 := by ring
          _ ≤ minPrimePower true p * q ^ minPrimeExp true q :=
              Nat.mul_le_mul hp4
                (le_trans (Nat.pow_le_pow_left (by omega) 4)
                  (Nat.pow_le_pow_right hq_pr.one_le hq4))
    exact le_trans h_eq_nat
      (le_trans (Nat.mul_le_mul_left _ hpq_pow)
        (h_eq_pq ▸ prod_minPrimePower_le h_qpn true (fun _ => h3)))

/-- Subcase 1a-iii, Branch 4a (`31 ∤ N, 43 ∣ N, 41 ∣ N, v_3 = 4, v_5 = 6, ω = 7, 71 ∣ N`). -/
lemma subcase_1aiii_43_41_71 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h43 : p43 ∣ N) (h71 : 71 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h41_mem : 41 ∈ N.primeFactors) (h43_mem : p43 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (h_tau : 25515 ≤ N.divisors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23)
    {S_rem : Finset ℕ} (hSrem_eq : S_rem = (((N.primeFactors.erase 3).erase 5).erase p43).erase 41)
    (hSrem_card3 : S_rem.card = 3)
    (hSrem_sub : S_rem ⊆ N.primeFactors)
    (h71_rem : 71 ∈ S_rem)
    (hprime_rem : ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ))
    (h_split_rem :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p)
    (h_lo : (2 : ℚ) < ((121 : ℚ) / 81) *
      (((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((p43 : ℚ) / 42) *
        ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1))))
    (h_hi : ((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((p43 : ℚ) / 42) *
        ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (669443 : ℚ) / 500000) :
    2875229984422060080513468613367977 ≤ N := by
  have _ := h71
  set S2 := S_rem.erase 71
  have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h71_rem, hSrem_card3]
  obtain ⟨p, q, hpq, hS2_eq⟩ := exists_pair_of_card_two hS2_card
  have hp_S2 : p ∈ S2 := by simp [hS2_eq]
  have hq_S2 : q ∈ S2 := by simp [hS2_eq]
  have ⟨hp_pr, _, _⟩ := hprime_rem p (Finset.mem_erase.mp hp_S2).2
  have ⟨hq_pr, _, _⟩ := hprime_rem q (Finset.mem_erase.mp hq_S2).2
  have hp_ne_q : p ≠ q := ne_of_lt hpq
  have h_euler_rem :
      ∏ r ∈ S_rem, ((r : ℚ) / ((r : ℚ) - 1)) =
        ((71 : ℚ) / 70) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) := by
    rw [← Finset.mul_prod_erase S_rem (fun r => (r : ℚ) / ((r : ℚ) - 1)) h71_rem]
    change ((71 : ℚ) / ((71 : ℚ) - 1)) * ∏ r ∈ S2, ((r : ℚ) / ((r : ℚ) - 1)) = _
    rw [hS2_eq, Finset.prod_pair hp_ne_q]
    norm_num
  rw [h_euler_rem] at h_lo h_hi
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
  have hq_q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
  have hq_gt1 : (1 : ℚ) < (q : ℚ) / ((q : ℚ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hp_pos : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
  have h_pq_hi :
      ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
        (28116606 : ℚ) * 70 / (27546875 * 71) := by linarith
  have h_pq_lo :
      (217728 : ℚ) * 70 / (213323 * 71) <
        ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) := by linarith
  have hp_ge160 : 160 ≤ p := by
    have h1 : (p : ℚ) / ((p : ℚ) - 1) ≤ (28116606 : ℚ) * 70 / (27546875 * 71) := by
      have := mul_lt_mul_of_pos_left hq_gt1 hp_pos
      linarith
    rw [div_le_iff₀ (by linarith)] at h1
    have hp_gt : (159 : ℚ) < (p : ℚ) := by linarith
    have : 159 < p := by exact_mod_cast hp_gt
    omega
  have hp_lt321 : p < 321 := by
    have hq_le_p : (q : ℚ) / ((q : ℚ) - 1) ≤ (p : ℚ) / ((p : ℚ) - 1) :=
      euler_factor_le_of_le hp_pr.two_le (Nat.le_of_lt hpq)
    have hsq : (217728 : ℚ) * 70 / (213323 * 71) < ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 := by
      nlinarith
    by_contra hge
    have hp321 : 321 ≤ p := Nat.le_of_not_lt hge
    have hle := euler_factor_le_of_le (by decide : 2 ≤ 321) hp321
    have hle_sq : ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 ≤ ((321 : ℚ) / ((321 : ℚ) - 1)) ^ 2 := by
      nlinarith
    have hnum : ((321 : ℚ) / ((321 : ℚ) - 1)) ^ 2 < (217728 : ℚ) * 70 / (213323 * 71) := by
      norm_num
    linarith
  have h_eq_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * minPrimePower true 71 *
        (minPrimePower true p * minPrimePower true q) =
      ∏ r ∈ N.primeFactors, minPrimePower true r := by
    rw [← Finset.prod_pair hp_ne_q, ← hS2_eq,
      mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43),
      Finset.mul_prod_erase S_rem (minPrimePower true) h71_rem, h_split_rem]
  have h_prod_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * minPrimePower true 71 *
        (minPrimePower true p * minPrimePower true q) ≤ N := by
    rw [h_eq_pq]
    exact prod_minPrimePower_le h_qpn true (fun _ => h3)
  by_cases hexp4 : 4 ≤ minPrimeExp true p
  · exact subcase_1aiii_43_41_pair_exp4 (L := 160) h_qpn h3 h3_mem h5_mem h41_mem h43_mem
      hv3_4 hv5_6 h_tau hS_prime19 hSrem_eq h71_rem (by decide) hp_pr hq_pr hpq hS2_eq h_eq_pq
      hp_ge160 hexp4 (by decide) (by decide)
  · have hp_mem : p ∈ ([167, 239, 311] : List ℕ) := by
      by_contra hnot
      exact hexp4 (checkExpGeFourBelow_sound 160 [167, 239, 311] 321 exp_ge_four_160_321 p
        hp_lt321 (primeCand_of_prime hp_pr (by omega)) hp_ge160 hnot)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
    rcases hp_mem with rfl | rfl | rfl
    · norm_num at h_pq_hi
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          ((28116606 : ℚ) * 70 / (27546875 * 71)) * (166 / 167) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      have hq_gt : (3564 : ℚ) < (q : ℚ) := by linarith
      have hq_ge : 3565 ≤ q := by
        have : 3564 < q := by exact_mod_cast hq_gt
        omega
      rcases exists_bump_or_all_eq_minPrimeExp h_qpn h3 with
          ⟨r, hr_mem, hr_bump⟩ | h_all_eq
      · have hr19 : 19 ≤ r := by
          have hr_ne3 : r ≠ 3 := by
            intro heq; subst heq
            have h3e : minPrimeExp true 3 = 4 := by decide
            omega
          have hr_ne5 : r ≠ 5 := by
            intro heq; subst heq
            have h5e : minPrimeExp true 5 = 6 := by decide
            omega
          exact (hS_prime19 r (Finset.mem_erase.mpr ⟨hr_ne5,
            Finset.mem_erase.mpr ⟨hr_ne3, hr_mem⟩⟩)).2.1
        have hq2 : 3565 ^ 2 ≤ minPrimePower true q :=
          le_trans (Nat.pow_le_pow_left hq_ge 2) (sq_le_minPrimePower true hq_pr.one_le)
        have h_nat :
            2875229984422060080513468613367977 ≤
              19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true p43 * minPrimePower true 71 *
                (minPrimePower true 167 * 3565 ^ 2)) := by decide
        calc 2875229984422060080513468613367977
            ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true p43 * minPrimePower true 71 *
                (minPrimePower true 167 * 3565 ^ 2)) := h_nat
          _ ≤ 19 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true p43 * minPrimePower true 71 *
                (minPrimePower true 167 * minPrimePower true q)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq2))
          _ = 19 ^ 2 * ∏ t ∈ N.primeFactors, minPrimePower true t := by rw [h_eq_pq]
          _ ≤ r ^ 2 * ∏ t ∈ N.primeFactors, minPrimePower true t :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr19 2)
          _ ≤ N := prod_minPrimePower_mul_sq_le h_qpn h3 hr_mem hr_bump
      · have h_tau_eq : N.divisors.card = 4725 * (minPrimeExp true q + 1) := by
          rw [card_divisors_eq_prod_primeFactors (Nat.ne_of_gt h_qpn.1),
            Finset.prod_congr rfl (fun t ht => by rw [h_all_eq t ht])]
          have h5_S1 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
          have h43_S : p43 ∈ (N.primeFactors.erase 3).erase 5 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h43_mem⟩⟩
          have h41_S43 : 41 ∈ ((N.primeFactors.erase 3).erase 5).erase p43 :=
            Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide,
              Finset.mem_erase.mpr ⟨by decide, h41_mem⟩⟩⟩
          rw [← Finset.mul_prod_erase N.primeFactors (fun t => minPrimeExp true t + 1) h3_mem,
            ← Finset.mul_prod_erase _ (fun t => minPrimeExp true t + 1) h5_S1,
            ← Finset.mul_prod_erase _ (fun t => minPrimeExp true t + 1) h43_S,
            ← Finset.mul_prod_erase _ (fun t => minPrimeExp true t + 1) h41_S43,
            ← hSrem_eq, ← Finset.mul_prod_erase S_rem (fun t => minPrimeExp true t + 1) h71_rem,
            show S_rem.erase 71 = S2 from rfl, hS2_eq, Finset.prod_pair hp_ne_q]
          have h_base :
              (minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
                ((minPrimeExp true p43 + 1) * ((minPrimeExp true 41 + 1) *
                  ((minPrimeExp true 71 + 1) * (minPrimeExp true 167 + 1))))) = 4725 := by decide
          calc _ = ((minPrimeExp true 3 + 1) * ((minPrimeExp true 5 + 1) *
                    ((minPrimeExp true p43 + 1) * ((minPrimeExp true 41 + 1) *
                      ((minPrimeExp true 71 + 1) * (minPrimeExp true 167 + 1)))))) *
                    (minPrimeExp true q + 1) := by ring
            _ = 4725 * (minPrimeExp true q + 1) := by rw [h_base]
        have hq_exp4 : 4 ≤ minPrimeExp true q := by
          have hq_mem : q ∈ N.primeFactors := hSrem_sub (Finset.mem_erase.mp hq_S2).2
          obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q
          rw [h_all_eq q hq_mem] at hk; omega
        have hq4 : 3565 ^ 4 ≤ minPrimePower true q :=
          le_trans (Nat.pow_le_pow_left hq_ge 4) (Nat.pow_le_pow_right hq_pr.one_le hq_exp4)
        exact le_trans (by decide :
            2875229984422060080513468613367977 ≤
              minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
                minPrimePower true p43 * minPrimePower true 71 *
                (minPrimePower true 167 * 3565 ^ 4))
          (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hq4)) h_prod_pq)
    · norm_num at h_pq_hi h_pq_lo
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          ((28116606 : ℚ) * 70 / (27546875 * 71)) * (238 / 239) := by linarith
      have hq_lo : ((217728 : ℚ) * 70 / (213323 * 71)) * (238 / 239) <
          (q : ℚ) / ((q : ℚ) - 1) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      rw [lt_div_iff₀ (by linarith)] at hq_lo
      have hq_gt : (478 : ℚ) < (q : ℚ) := by linarith
      have hq_lt : (q : ℚ) < (486 : ℚ) := by linarith
      have hq1 : 478 < q := by exact_mod_cast hq_gt
      have hq2 : q < 486 := by exact_mod_cast hq_lt
      have hq_eq : q = 479 := by
        have hcases : q = 479 ∨ q = 480 ∨ q = 481 ∨ q = 482 ∨ q = 483 ∨ q = 484 ∨ q = 485 := by
          omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        all_goals exact absurd hq_pr (by decide)
      subst hq_eq
      have h479_pf : 479 ∈ N.primeFactors := hSrem_sub (Finset.mem_erase.mp hq_S2).2
      have hv479_ge4 : 4 ≤ N.factorization 479 := by
        have hge2 := qpn_factorization_ge_two h_qpn h479_pf
        obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 479
        by_contra hlt
        have hv2 : N.factorization 479 = 2 := by omega
        have h_exact : ExactValuation 479 (2 * 1) N := by
          refine ⟨?_, ?_⟩
          · rw [mul_one, ← hv2]; exact Nat.ordProj_dvd N 479
          · intro h3d
            have hle := (Nat.Prime.pow_dvd_iff_le_factorization (by decide : Nat.Prime 479)
              (Nat.ne_of_gt h_qpn.1)).mp h3d
            omega
        have h_sig : p43 ∣ sigma (479 ^ (2 * 1)) := by
          unfold sigma
          rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 479)]
          decide
        exact qpn_exact_val_sigma_not_dvd h_qpn (by decide : Nat.Prime 479)
          (by decide : Nat.Prime p43) h_exact h_sig h43
      have h_mul479_le : 479 ^ 2 * ∏ r ∈ N.primeFactors, minPrimePower true r ≤ N :=
        prod_minPrimePower_mul_sq_le h_qpn h3 h479_pf (by
          have h479e : minPrimeExp true 479 = 2 := by decide
          omega)
      have h_nat :
          2875229984422060080513468613367977 ≤
            479 ^ 2 * (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
              minPrimePower true p43 * minPrimePower true 71 *
              (minPrimePower true 239 * minPrimePower true 479)) := by decide
      rw [h_eq_pq] at h_nat
      exact le_trans h_nat h_mul479_le
    · norm_num at h_pq_hi h_pq_lo
      have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
          ((28116606 : ℚ) * 70 / (27546875 * 71)) * (310 / 311) := by linarith
      have hq_lo : ((217728 : ℚ) * 70 / (213323 * 71)) * (310 / 311) <
          (q : ℚ) / ((q : ℚ) - 1) := by linarith
      rw [div_le_iff₀ (by linarith)] at hq_hi
      rw [lt_div_iff₀ (by linarith)] at hq_lo
      have hq_gt : (326 : ℚ) < (q : ℚ) := by linarith
      have hq_lt : (q : ℚ) < (331 : ℚ) := by linarith
      have hq1 : 326 < q := by exact_mod_cast hq_gt
      have hq2 : q < 331 := by exact_mod_cast hq_lt
      have hcases : q = 327 ∨ q = 328 ∨ q = 329 ∨ q = 330 := by omega
      rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hq_pr (by decide)

/-- Subcase 1a-iii, Branch 4b-ii (`31 ∤ N, 43 ∣ N, 41 ∣ N, v_3 = 4, v_5 = 6, ω = 7, 71 ∤ N, 89 ∣ N`). -/
lemma subcase_1aiii_43_41_no71_89 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (h41_mem : 41 ∈ N.primeFactors) (h43_mem : p43 ∈ N.primeFactors)
    (hv3_4 : N.factorization 3 = 4) (hv5_6 : N.factorization 5 = 6)
    (h_tau : 25515 ≤ N.divisors.card)
    (hS_prime19 : ∀ p ∈ (N.primeFactors.erase 3).erase 5, p.Prime ∧ 19 ≤ p ∧ p ≠ 23)
    {S_rem : Finset ℕ} (hSrem_eq : S_rem = (((N.primeFactors.erase 3).erase 5).erase p43).erase 41)
    (hSrem_card3 : S_rem.card = 3)
    (h89_rem : 89 ∈ S_rem)
    (hprime_rem : ∀ p ∈ S_rem, p.Prime ∧ 19 ≤ p ∧ p ∉ ([23, 31, 41, p43] : List ℕ))
    (h_split_rem :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * ∏ p ∈ S_rem, minPrimePower true p =
      ∏ p ∈ N.primeFactors, minPrimePower true p)
    (h_lo : (2 : ℚ) < ((121 : ℚ) / 81) *
      (((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((p43 : ℚ) / 42) *
        ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1))))
    (h_hi : ((5 : ℚ) / 4) * ((41 : ℚ) / 40) * ((p43 : ℚ) / 42) *
        ∏ p ∈ S_rem, ((p : ℚ) / ((p : ℚ) - 1)) ≤ (669443 : ℚ) / 500000) :
    2875229984422060080513468613367977 ≤ N := by
  set S2 := S_rem.erase 89
  have hS2_card : S2.card = 2 := by rw [Finset.card_erase_of_mem h89_rem, hSrem_card3]
  obtain ⟨p, q, hpq, hS2_eq⟩ := exists_pair_of_card_two hS2_card
  have hp_S2 : p ∈ S2 := by simp [hS2_eq]
  have hq_S2 : q ∈ S2 := by simp [hS2_eq]
  have ⟨hp_pr, _, _⟩ := hprime_rem p (Finset.mem_erase.mp hp_S2).2
  have ⟨hq_pr, _, _⟩ := hprime_rem q (Finset.mem_erase.mp hq_S2).2
  have hp_ne_q : p ≠ q := ne_of_lt hpq
  have h_euler_rem :
      ∏ r ∈ S_rem, ((r : ℚ) / ((r : ℚ) - 1)) =
        ((89 : ℚ) / 88) * (((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1))) := by
    rw [← Finset.mul_prod_erase S_rem (fun r => (r : ℚ) / ((r : ℚ) - 1)) h89_rem]
    change ((89 : ℚ) / ((89 : ℚ) - 1)) * ∏ r ∈ S2, ((r : ℚ) / ((r : ℚ) - 1)) = _
    rw [hS2_eq, Finset.prod_pair hp_ne_q]
    norm_num
  rw [h_euler_rem] at h_lo h_hi
  have hp_q : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_pr.two_le
  have hq_q : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_pr.two_le
  have hq_gt1 : (1 : ℚ) < (q : ℚ) / ((q : ℚ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have hp_pos : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := div_pos (by linarith) (by linarith)
  have h_pq_hi :
      ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) ≤
        (28116606 : ℚ) * 88 / (27546875 * 89) := by linarith
  have h_pq_lo :
      (217728 : ℚ) * 88 / (213323 * 89) <
        ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) := by linarith
  have hp_ge110 : 110 ≤ p := by
    have h1 : (p : ℚ) / ((p : ℚ) - 1) ≤ (28116606 : ℚ) * 88 / (27546875 * 89) := by
      have := mul_lt_mul_of_pos_left hq_gt1 hp_pos
      linarith
    rw [div_le_iff₀ (by linarith)] at h1
    have hp_gt : (109 : ℚ) < (p : ℚ) := by linarith
    have : 109 < p := by exact_mod_cast hp_gt
    omega
  have hp_lt220 : p < 220 := by
    have hq_le_p : (q : ℚ) / ((q : ℚ) - 1) ≤ (p : ℚ) / ((p : ℚ) - 1) :=
      euler_factor_le_of_le hp_pr.two_le (Nat.le_of_lt hpq)
    have hsq : (217728 : ℚ) * 88 / (213323 * 89) < ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 := by
      nlinarith
    by_contra hge
    have hp220 : 220 ≤ p := Nat.le_of_not_lt hge
    have hle := euler_factor_le_of_le (by decide : 2 ≤ 220) hp220
    have hle_sq : ((p : ℚ) / ((p : ℚ) - 1)) ^ 2 ≤ ((220 : ℚ) / ((220 : ℚ) - 1)) ^ 2 := by
      nlinarith
    have hnum : ((220 : ℚ) / ((220 : ℚ) - 1)) ^ 2 < (217728 : ℚ) * 88 / (213323 * 89) := by
      norm_num
    linarith
  have h_eq_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * minPrimePower true 89 *
        (minPrimePower true p * minPrimePower true q) =
      ∏ r ∈ N.primeFactors, minPrimePower true r := by
    rw [← Finset.prod_pair hp_ne_q, ← hS2_eq,
      mul_assoc (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43),
      Finset.mul_prod_erase S_rem (minPrimePower true) h89_rem, h_split_rem]
  have h_prod_pq :
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
        minPrimePower true p43 * minPrimePower true 89 *
        (minPrimePower true p * minPrimePower true q) ≤ N := by
    rw [h_eq_pq]
    exact prod_minPrimePower_le h_qpn true (fun _ => h3)
  by_cases hexp4 : 4 ≤ minPrimeExp true p
  · exact subcase_1aiii_43_41_pair_exp4 (L := 110) h_qpn h3 h3_mem h5_mem h41_mem h43_mem
      hv3_4 hv5_6 h_tau hS_prime19 hSrem_eq h89_rem (by decide) hp_pr hq_pr hpq hS2_eq h_eq_pq
      hp_ge110 hexp4 (by decide) (by decide)
  · have hp_eq : p = 167 := by
      have hp_mem : p ∈ ([167] : List ℕ) := by
        by_contra hnot
        exact hexp4 (checkExpGeFourBelow_sound 110 [167] 220 exp_ge_four_110_220 p
          hp_lt220 (primeCand_of_prime hp_pr (by omega)) hp_ge110 hnot)
      simpa using hp_mem
    subst hp_eq
    norm_num at h_pq_hi h_pq_lo
    have hq_hi : (q : ℚ) / ((q : ℚ) - 1) ≤
        ((28116606 : ℚ) * 88 / (27546875 * 89)) * (166 / 167) := by linarith
    have hq_lo : ((217728 : ℚ) * 88 / (213323 * 89)) * (166 / 167) <
        (q : ℚ) / ((q : ℚ) - 1) := by linarith
    rw [div_le_iff₀ (by linarith)] at hq_hi
    rw [lt_div_iff₀ (by linarith)] at hq_lo
    have hq_gt : (316 : ℚ) < (q : ℚ) := by linarith
    have hq_lt : (q : ℚ) < (320 : ℚ) := by linarith
    have hq1 : 316 < q := by exact_mod_cast hq_gt
    have hq2 : q < 320 := by exact_mod_cast hq_lt
    have hq_eq : q = 317 := by
      have hcases : q = 317 ∨ q = 318 ∨ q = 319 := by omega
      rcases hcases with rfl | rfl | rfl
      · rfl
      · exact absurd hq_pr (by decide)
      · exact absurd hq_pr (by decide)
    subst hq_eq
    have h_nat :
        2875229984422060080513468613367977 ≤
          minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 41 *
            minPrimePower true p43 * minPrimePower true 89 *
            (minPrimePower true 167 * minPrimePower true 317) := by decide
    exact le_trans h_nat h_prod_pq

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
