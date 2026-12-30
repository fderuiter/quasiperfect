import Quasiperfect.AbundancyBound.CorrectionBounds

/-!
# Partitioned Totient Geometric Windows
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-! ### Totient Geometric Windows (Partitioned) -/

/-- Helper: compare a product of two natural-number fractions against a third
    via pure-kernel `Nat` cross-multiplication, without expanding manifest constants
    or large powers into raw `Expr` literals. -/
lemma nat_mul_div_lt_nat_div {a b c d e f : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * f < e * (b * d)) :
    ((a : ℚ) / (b : ℚ)) * ((c : ℚ) / (d : ℚ)) < (e : ℚ) / (f : ℚ) := by
  have hb' : (0 : ℚ) < b := Nat.cast_pos.mpr hb
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hf' : (0 : ℚ) < f := Nat.cast_pos.mpr hf
  have hbd : (0 : ℚ) < (b : ℚ) * (d : ℚ) := mul_pos hb' hd'
  have hmul : ((a : ℚ) / (b : ℚ)) * ((c : ℚ) / (d : ℚ)) =
      ((a : ℚ) * (c : ℚ)) / ((b : ℚ) * (d : ℚ)) := by ring
  rw [hmul, div_lt_div_iff₀ hbd hf']
  exact_mod_cast h

/-- Elementary Layer 2 lower bound `2000000 < N` for every quasiperfect number `N`,
    proved directly from `qpn_is_odd_square`, `val_3_ge_4`, `val_5_ge_6`, and
    `qpn_prod_ratio_gt_two` without importing any Layer 3 certificate. -/
lemma qpn_gt_two_million {N : ℕ} (h_qpn : IsQuasiperfect N) :
    2000000 < N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have hN_gt1 := abundancy_qpn_gt_one h_qpn
  have h_gt2 := qpn_prod_ratio_gt_two h_qpn
  have h_ratio_le : ∀ {p a : ℕ}, 2 ≤ a → a ≤ p →
      ((p : ℚ) / ((p : ℚ) - 1)) ≤ ((a : ℚ) / ((a : ℚ) - 1)) := by
    intro p a ha hap
    have ha_q : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have hap_q : (a : ℚ) ≤ (p : ℚ) := by exact_mod_cast hap
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  by_cases h3 : 3 ∣ N
  · by_cases h5 : 5 ∣ N
    · have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
      have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
      have hv3 : 4 ≤ N.factorization 3 := UALBF.QPN.Valuation.val_3_ge_4 h_qpn h3_mem
      have hv5 : 6 ≤ N.factorization 5 := UALBF.QPN.Valuation.val_5_ge_6 h_qpn h5_mem
      have h34 : 3 ^ 4 ∣ N := dvd_trans (Nat.pow_dvd_pow 3 hv3) (Nat.ordProj_dvd N 3)
      have h56 : 5 ^ 6 ∣ N := dvd_trans (Nat.pow_dvd_pow 5 hv5) (Nat.ordProj_dvd N 5)
      have hdvd : 3 ^ 4 * 5 ^ 6 ∣ N :=
        (by decide : Nat.Coprime (3 ^ 4) (5 ^ 6)).mul_dvd_of_dvd_of_dvd h34 h56
      rcases hdvd with ⟨k, hk⟩
      have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; exact hN_ne hk
      have hk_ne1 : k ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hk
        have hsig := h_qpn.2
        rw [hk] at hsig
        have hval : sigma (3 ^ 4 * 5 ^ 6) = 2363251 := by
          have hsig_eq : sigma (3 ^ 4 * 5 ^ 6) = ArithmeticFunction.sigma 1 (3 ^ 4 * 5 ^ 6) := by
            simp [sigma, ArithmeticFunction.sigma_apply]
          rw [hsig_eq,
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
              (by decide : Nat.Coprime (3 ^ 4) (5 ^ 6)),
            ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
            ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
          norm_num [Finset.sum_range_succ]
        have hprod : 3 ^ 4 * 5 ^ 6 = 1265625 := by norm_num
        rw [hval, hprod] at hsig
        linarith
      have hprod : 3 ^ 4 * 5 ^ 6 = 1265625 := by norm_num
      rw [hprod] at hk
      have hk2 : 2 ≤ k :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hk_ne0) hk_ne1.symm)
      nlinarith
    · have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
      have h_ge7_erase : ∀ p ∈ N.primeFactors.erase 3, 7 ≤ p := by
        intro p hp
        have ⟨hp_ne3, hp_mem⟩ := Finset.mem_erase.mp hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_odd := qpn_prime_odd h_qpn hp_mem
        have hp_ne5 : p ≠ 5 := fun h => h5 (h ▸ Nat.dvd_of_mem_primeFactors hp_mem)
        have hp2 := hp_prime.two_le
        have : p ≠ 2 := by omega
        have : p ≠ 4 := by intro h; subst h; exact absurd hp_prime (by decide)
        have : p ≠ 6 := by intro h; subst h; exact absurd hp_prime (by decide)
        omega
      have h_card : 4 ≤ N.primeFactors.card := by
        by_contra hlt
        have hS_le : (N.primeFactors.erase 3).card ≤ 2 := by
          have := Finset.card_erase_of_mem h3_mem
          omega
        have hsplit : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((3 : ℚ) / 2) * ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) := by
          rw [← Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem]
          norm_num
        rw [hsplit] at h_gt2
        set S := N.primeFactors.erase 3
        interval_cases hSc : S.card
        · have h_emp : S = ∅ := Finset.card_eq_zero.mp hSc
          rw [h_emp, Finset.prod_empty] at h_gt2; norm_num at h_gt2
        · obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp hSc
          have hp7 : 7 ≤ p := h_ge7_erase p (by rw [hpS]; simp)
          have hle := h_ratio_le (by decide : 2 ≤ 7) hp7
          rw [hpS, Finset.prod_singleton] at h_gt2
          nlinarith
        · obtain ⟨p, q, hne, hpqS⟩ := Finset.card_eq_two.mp hSc
          have hp7 : 7 ≤ p := h_ge7_erase p (by rw [hpqS]; simp)
          have hq7 : 7 ≤ q := h_ge7_erase q (by rw [hpqS]; simp)
          have hp_memS : p ∈ N.primeFactors.erase 3 := by change p ∈ S; rw [hpqS]; simp
          have hq_memS : q ∈ N.primeFactors.erase 3 := by change q ∈ S; rw [hpqS]; simp
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_memS)
          have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_memS)
          have hmax11 : 11 ≤ max p q := by
            by_contra hlt11
            have hp_lt : p < 11 := by omega
            have hq_lt : q < 11 := by omega
            have hp_eq : p = 7 := by
              interval_cases p <;> first | rfl | exact absurd hp_pr (by decide)
            have hq_eq : q = 7 := by
              interval_cases q <;> first | rfl | exact absurd hq_pr (by decide)
            omega
          rw [hpqS, Finset.prod_pair hne] at h_gt2
          have hpos_p : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
            have : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp7
            exact div_nonneg (by linarith) (by linarith)
          have hpos_q : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
            have : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
            exact div_nonneg (by linarith) (by linarith)
          rcases le_total p q with hpq | hqp
          · have hq11 : 11 ≤ q := by omega
            have h1 := h_ratio_le (by decide : 2 ≤ 7) hp7
            have h2 := h_ratio_le (by decide : 2 ≤ 11) hq11
            nlinarith [mul_le_mul h1 h2 hpos_q (by norm_num : (0 : ℚ) ≤ 7 / (7 - 1))]
          · have hp11 : 11 ≤ p := by omega
            have h1 := h_ratio_le (by decide : 2 ≤ 11) hp11
            have h2 := h_ratio_le (by decide : 2 ≤ 7) hq7
            nlinarith [mul_le_mul h1 h2 hpos_q (by norm_num : (0 : ℚ) ≤ 11 / (11 - 1))]
      have h_ge3 : ∀ p ∈ N.primeFactors, 3 ≤ p := fun p hp => by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_odd := qpn_prime_odd h_qpn hp
        have := hp_pr.two_le; omega
      have h_prod_ge : ([3, 7, 11, 13].map (· ^ 2)).prod ≤ ∏ p ∈ N.primeFactors, p ^ 2 := by
        have h_erase_card : 3 ≤ (N.primeFactors.erase 3).card := by
          have := Finset.card_erase_of_mem h3_mem; omega
        have h_erase_prod := UALBF.QPN.AnalyticalLowerBound.finset_prod_sq_ge_of_prime_chain
          (S := N.primeFactors.erase 3) (lb := 7) [7, 11, 13] (by decide)
          (by simpa using h_erase_card)
          (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
          h_ge7_erase
        have hsplit_sq : ∏ p ∈ N.primeFactors, p ^ 2 =
            3 ^ 2 * ∏ p ∈ N.primeFactors.erase 3, p ^ 2 :=
          (Finset.mul_prod_erase N.primeFactors (fun p => p ^ 2) h3_mem).symm
        rw [hsplit_sq]
        simpa [List.map_cons, List.prod_cons] using Nat.mul_le_mul_left (3 ^ 2) h_erase_prod
      have hN_ge := le_trans h_prod_ge (UALBF.QPN.AnalyticalLowerBound.qpn_prod_primeFactors_sq_le h_qpn)
      have hval : 2000000 < ([3, 7, 11, 13].map (· ^ 2)).prod := by decide
      omega
  · have h_ge5 : ∀ p ∈ N.primeFactors, 5 ≤ p := fun p hp => by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_odd := qpn_prime_odd h_qpn hp
      have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have := hp_pr.two_le; omega
    have h_card : 4 ≤ N.primeFactors.card := by
      by_contra hlt
      have hle_pow : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
          ((5 : ℚ) / 4) ^ N.primeFactors.card := by
        calc ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))
            ≤ ∏ _p ∈ N.primeFactors, ((5 : ℚ) / 4) := by
              apply Finset.prod_le_prod
              · intro p hp
                have : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h_ge5 p hp
                exact div_nonneg (by linarith) (by linarith)
              · intro p hp
                have h := h_ratio_le (by decide : 2 ≤ 5) (h_ge5 p hp)
                linarith
          _ = ((5 : ℚ) / 4) ^ N.primeFactors.card := by rw [Finset.prod_const]
      have hpow_le : ((5 : ℚ) / 4) ^ N.primeFactors.card ≤ ((5 : ℚ) / 4) ^ 3 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hlt2 : ((5 : ℚ) / 4) ^ 3 < 2 := by norm_num
      linarith
    have h_prod_ge := UALBF.QPN.AnalyticalLowerBound.qpn_prod_sq_ge_of_prime_chain
      h_qpn [5, 7, 11, 13] (by decide) (by simpa using h_card) h_ge5
    have hval : 2000000 < ([5, 7, 11, 13].map (· ^ 2)).prod := by decide
    omega

/-- For QPNs with gcd(N, 15) = 1,
    the Euler ceiling N/φ(N) < EULER_CEILING_NUM / EULER_CEILING_DEN (= 2.0067).

    Chain: σ(N)/N = 2 + 1/N < 2 + 1/10^6,
           C < 100333/100000,
           product < 2.0067. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
  (N : ℚ) / (N.totient : ℚ) < ((UALBF.Manifest.EULER_CEILING_NUM : ℚ) / (UALBF.Manifest.EULER_CEILING_DEN : ℚ)) := by
  have hN_gt1 := abundancy_qpn_gt_one h_qpn
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_abund := qpn_abundancy_target h_qpn
  have h_corr := correction_factor_bound h_qpn h_coprime
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN_gt : (2000000 : ℚ) < (N : ℚ) := by
    exact_mod_cast qpn_gt_two_million h_qpn
  have h_abund_bound : abundancy_index N < (4000001 : ℚ) / 2000000 := by
    rw [h_abund]
    have h_inv : 1 / (N : ℚ) < 1 / (2000000 : ℚ) := by
      rw [div_lt_div_iff₀ hN_pos (by norm_num)]
      linarith
    linarith
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (100333 / 100000) := by
        apply mul_lt_mul h_abund_bound (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_NUM : ℚ) / (UALBF.Manifest.EULER_CEILING_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 100333) (d := 100000)
          (e := UALBF.Manifest.EULER_CEILING_NUM) (f := UALBF.Manifest.EULER_CEILING_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Partitioned Euler ceiling for QPNs with `3 ∤ N ∧ 5 ∣ N`:
    uses `val_5_ge_6` (`correction_factor_bound_div_5_coprime_3`) and
    the mod-6 prime tail bound to prove `N / φ(N) < 20067 / 10000`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) (h_div_5 : 5 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) := by
  have hN_gt1 := abundancy_qpn_gt_one h_qpn
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_abund := qpn_abundancy_target h_qpn
  have h_corr := correction_factor_bound_div_5_coprime_3 h_qpn h_coprime_3 h_div_5
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have h_N_ge : (2000000 : ℚ) < (N : ℚ) := by
    exact_mod_cast qpn_gt_two_million h_qpn
  have h_abund_bound : abundancy_index N < (4000001 : ℚ) / 2000000 := by
    rw [h_abund]
    have h_inv : 1 / (N : ℚ) < 1 / (2000000 : ℚ) := by
      rw [div_lt_div_iff₀ hN_pos (by norm_num)]
      linarith
    linarith
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (100334 / 100000) := by
        apply mul_lt_mul h_abund_bound (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 100334) (d := 100000)
          (e := UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM)
          (f := UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Combined Euler ceiling for all QPNs coprime to 3 (regardless of divisibility by 5). -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) := by
  by_cases h5 : 5 ∣ N
  · exact qpn_totient_bound_div_5_coprime_3 h_qpn h_coprime_3 h5
  · have h_cop5 : N.Coprime 5 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5 |>.symm
    have h_cop3 : N.Coprime 3 := h_coprime_3
    have h_cop15 : N.gcd 15 = 1 := (h_cop3.mul_right h_cop5).gcd_eq_one
    have h15 := qpn_totient_bound h_qpn h_cop15
    have h_le : ((UALBF.Manifest.EULER_CEILING_NUM : ℚ) / (UALBF.Manifest.EULER_CEILING_DEN : ℚ)) ≤
        ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))]
      exact_mod_cast (by decide :
        UALBF.Manifest.EULER_CEILING_NUM * UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN ≤
          UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM * UALBF.Manifest.EULER_CEILING_DEN)
    exact lt_of_lt_of_le h15 h_le

/-- Partitioned Euler ceiling for QPNs with `3 ∣ N`:
    uses `val_3_ge_4`, `val_5_ge_6` (`correction_factor_bound_div_3`), and
    the mod-6 prime tail bound to prove `N / φ(N) < 20092 / 10000`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_div_3 : 3 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) := by
  have hN_gt1 := abundancy_qpn_gt_one h_qpn
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_abund := qpn_abundancy_target h_qpn
  have h_corr := correction_factor_bound_div_3 h_qpn h_div_3
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have h_N_ge : (2000000 : ℚ) < (N : ℚ) := by
    exact_mod_cast qpn_gt_two_million h_qpn
  have h_abund_bound : abundancy_index N < (4000001 : ℚ) / 2000000 := by
    rw [h_abund]
    have h_inv : 1 / (N : ℚ) < 1 / (2000000 : ℚ) := by
      rw [div_lt_div_iff₀ hN_pos (by norm_num)]
      linarith
    linarith
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (100458 / 100000) := by
        apply mul_lt_mul h_abund_bound (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 100458) (d := 100000)
          (e := UALBF.Manifest.EULER_CEILING_DIV_3_NUM)
          (f := UALBF.Manifest.EULER_CEILING_DIV_3_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Unconditional Euler ceiling for any QPN `N`: `N / φ(N) < EULER_CEILING_DIV_3_NUM / EULER_CEILING_DIV_3_DEN`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_unconditional {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) := by
  by_cases h3 : 3 ∣ N
  · exact qpn_totient_bound_div_3 h_qpn h3
  · have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3).symm.gcd_eq_one
    have hc3 := qpn_totient_bound_coprime_3 h_qpn h_cop3
    have h_le :
        ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) ≤
        ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))]
      exact_mod_cast (by decide :
        UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM * UALBF.Manifest.EULER_CEILING_DIV_3_DEN ≤
          UALBF.Manifest.EULER_CEILING_DIV_3_NUM * UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN)
    exact lt_of_lt_of_le hc3 h_le


end UALBF.QPN.AbundancyBound
