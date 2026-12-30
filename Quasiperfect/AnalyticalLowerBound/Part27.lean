import Quasiperfect.AnalyticalLowerBound.Part26

/-!
# Analytical Lower Bound — Part 27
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

/-- **Mod-9 (`N % 9 ∈ {1, 7}`) analytical lower bound for `3 ∤ N ∧ 5 ∣ N`**:
    `N ≥ 1.41567 × 10^43` (`10^43.15`), parameterized on `OmegaBoundsHyp` and `improvedPrimeFloorTable`. -/
theorem qpn_lower_bound_div_5_coprime_3_mod_nine_one_or_seven_of_cert
    (h_bounds : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_cop3 : N.gcd 3 = 1) (h5 : 5 ∣ N)
    (hmod : N % 9 = 1 ∨ N % 9 = 7) :
    14156757337613863735623862681356158344643776 ≤ N := by
  haveI : FloorTableValid := ⟨h_floor⟩
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
  have h_omega : 10 ≤ N.primeFactors.card :=
    h_bounds.cop3_ge10 h_qpn h_cop3
  set S := N.primeFactors.erase 5
  have hS_card : W_div5_mod9_list.toFinset.card ≤ S.card := by
    rw [W_div5_mod9_card, Finset.card_erase_of_mem h5_mem]
    omega
  have hS_prime : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
    intro p hp
    have hmem := Finset.mem_erase.mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hmem.2).1
    have hp_dvd := (Nat.mem_primeFactors.mp hmem.2).2.1
    have hp_odd := qpn_prime_odd h_qpn hmem.2
    have hp_ne5 : p ≠ 5 := hmem.1
    have hp_ne3 : p ≠ 3 := by
      intro heq
      rw [heq] at hp_dvd
      have h3_dvd_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd hp_dvd (dvd_refl 3)
      rw [h_cop3] at h3_dvd_gcd
      omega
    have hp_two : 2 ≤ p := hp_prime.two_le
    exact ⟨hp_prime, by omega⟩
  obtain ⟨p₀, hp₀_pf, hp₀_mod1, _, hother, _⟩ :=
    UALBF.QPN.ValuationConservation.qpn_mod_nine_one_or_seven_unique_prime h_qpn hmod
  have hp₀_ne5 : p₀ ≠ 5 := by
    rintro rfl
    omega
  have hp₀_S : p₀ ∈ S := Finset.mem_erase.mpr ⟨hp₀_ne5, hp₀_pf⟩
  set E : Finset ℕ := {p₀}
  have hE_sub : E ⊆ S := Finset.singleton_subset_iff.mpr hp₀_S
  have hE_card : E.card ≤ 1 := by simp [E]
  have h_euler_S :
      ((8 : ℚ) / (5 : ℚ)) ≤ ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_euler := qpn_two_lt_euler_prod h_qpn
    have h_split :
        ((5 : ℚ) / ((5 : ℚ) - 1)) * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) =
          ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
      Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h5_mem
    rw [← h_split] at h_euler
    linarith
  have hW_props :
      ∀ p ∈ W_div5_mod9_list.toFinset,
        2 ≤ p ∧ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355 ≤ (100 : ℚ) := by
    intro p hp
    have ⟨hp2, hle⟩ := checkWinnerLeMod3_sound 355 100 W_div5_mod9_list W_div5_mod9_winner_le
      p (List.mem_toFinset.mp hp)
    exact ⟨hp2, lagrangian_le_of_nat hp2 hle⟩
  let w_act : ℕ → ℕ := fun p => p ^ N.factorization p
  let d : ℕ → ℚ := fun _ => (961 : ℚ) / (1 : ℚ)
  have hD_cap : ∏ p ∈ E, d p ≤ (961 : ℚ) / (1 : ℚ) :=
    prod_le_of_card_le_one (by norm_num) hE_card (fun _ _ => by norm_num [d])
      (fun _ _ => le_refl _)
  have h_lag :
      ((8 : ℚ) / (5 : ℚ)) ^ 355 *
        ∏ p ∈ W_div5_mod9_list.toFinset,
          ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355) ≤
      ((961 : ℚ) / (1 : ℚ)) * ∏ p ∈ S, (w_act p : ℚ) :=
    prod_weight_ge_of_euler_and_card_exempt hE_sub (by norm_num) (by norm_num) hS_card
      (fun p hp => (hS_prime p hp).1.two_le)
      (fun p hp => (hW_props p hp).1)
      h_euler_S
      (fun p hp => (hW_props p hp).2)
      (fun _ _ => by norm_num [d])
      hD_cap
      (fun p hpS _ hpE => by
        have hp_pf := (Finset.mem_erase.mp hpS).2
        have hne : p ≠ p₀ := fun h => hpE (by simp [E, h])
        exact minPrimePowerMod3_le_pow h_qpn hp_pf (fun h31 => hother p hp_pf hne h31))
      (fun p hpS hpW _ => by
        have hp_pf := (Finset.mem_erase.mp hpS).2
        have hp_list := List.mem_toFinset.mp hpW
        have h_nat := (checkDropBelow_sound 7 355 100 961 1 0 W_div5_mod9_list 84
          drop_div5_mod9 p (W_div5_mod9_lt p hp_list)
          (primeCand_of_prime (hS_prime p hpS).1 (by have := (hS_prime p hpS).2; omega))
          (hS_prime p hpS).2 (by have := (hS_prime p hpS).2; omega)).1 hp_list
        exact exempt_in_W_of_nat (by decide) h_nat (minPrimePower_false_le_pow h_qpn hp_pf))
      (fun p hpS hpW hpE => by
        have hp_pf := (Finset.mem_erase.mp hpS).2
        have hne : p ≠ p₀ := fun h => hpE (by simp [E, h])
        have h_hi_le : (minPrimePowerMod3 p : ℚ) ≤ (w_act p : ℚ) := by
          exact_mod_cast minPrimePowerMod3_le_pow h_qpn hp_pf
            (fun h31 => hother p hp_pf hne h31)
        have hfrac_nonneg : (0 : ℚ) ≤ (((p : ℚ) - 1) / (p : ℚ)) ^ 355 := by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS_prime p hpS).1.two_le
          exact pow_nonneg (div_nonneg (by linarith) (by linarith)) 355
        have hcut : (100 : ℚ) ≤ (minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355 :=
          lagrangian_ge_of_cutoff_mod3 (by decide) (by decide) cutoff_div5_mod9_lag
            small_div5_mod9_lag (hS_prime p hpS).1 (hS_prime p hpS).2 hpW
        exact le_trans hcut (mul_le_mul_of_nonneg_right h_hi_le hfrac_nonneg))
      (fun p hpS hpW _ => by
        have hp_pf := (Finset.mem_erase.mp hpS).2
        exact exempt_not_in_W_of_cutoff (w_act := w_act p) (by decide) (by decide) (by decide)
          (by decide) cutoff_div5_mod9_lag drop_div5_mod9 (hS_prime p hpS).1 (hS_prime p hpS).2
          (by have := (hS_prime p hpS).2; omega) hpW (minPrimePower_false_le_pow h_qpn hp_pf))
  have h_nat_finset :
      14156757337613863735623862681356158344643776 * 961 * 5 ^ 355 *
        (∏ p ∈ W_div5_mod9_list.toFinset, p ^ 355) ≤
      minPrimePower false 5 * 1 * 8 ^ 355 *
        (∏ p ∈ W_div5_mod9_list.toFinset, minPrimePowerMod3 p * (p - 1) ^ 355) := by
    rw [prod_toFinset_eq_list_map W_div5_mod9_nodup, prod_toFinset_eq_list_map W_div5_mod9_nodup]
    exact bound_div5_mod9_nat
  have h_q_lb := nat_le_lagrangian_prod_exempt (by decide) (by decide)
    (fun p hp => (hW_props p hp).1) h_nat_finset
  have h5_le : (minPrimePower false 5 : ℚ) ≤ (w_act 5 : ℚ) := by
    exact_mod_cast minPrimePower_false_le_pow h_qpn h5_mem
  have h_prod_split :
      (w_act 5 : ℚ) * ∏ p ∈ S, (w_act p : ℚ) = (N : ℚ) := by
    rw [← Nat.cast_prod, ← Nat.cast_mul, Finset.mul_prod_erase N.primeFactors w_act h5_mem]
    exact_mod_cast Nat.prod_factorization_pow_eq_self hN_ne
  have hS_prod_nonneg : (0 : ℚ) ≤ ∏ p ∈ S, (w_act p : ℚ) :=
    Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  have h_q_mul :
      (14156757337613863735623862681356158344643776 : ℚ) * ((961 : ℚ) / (1 : ℚ)) ≤
      ((961 : ℚ) / (1 : ℚ)) * (N : ℚ) := by
    calc _ ≤ (minPrimePower false 5 : ℚ) *
              (((8 : ℚ) / (5 : ℚ)) ^ 355 *
                ∏ p ∈ W_div5_mod9_list.toFinset,
                  ((minPrimePowerMod3 p : ℚ) * (((p : ℚ) - 1) / (p : ℚ)) ^ 355)) := h_q_lb
      _ ≤ (minPrimePower false 5 : ℚ) * (((961 : ℚ) / (1 : ℚ)) * ∏ p ∈ S, (w_act p : ℚ)) :=
            mul_le_mul_of_nonneg_left h_lag (Nat.cast_nonneg _)
      _ = ((961 : ℚ) / (1 : ℚ)) * ((minPrimePower false 5 : ℚ) * ∏ p ∈ S, (w_act p : ℚ)) := by
            ring
      _ ≤ ((961 : ℚ) / (1 : ℚ)) * ((w_act 5 : ℚ) * ∏ p ∈ S, (w_act p : ℚ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5_le hS_prod_nonneg)
              (by norm_num)
      _ = ((961 : ℚ) / (1 : ℚ)) * (N : ℚ) := by rw [h_prod_split]
  have h_q_le_N : (14156757337613863735623862681356158344643776 : ℚ) ≤ (N : ℚ) := by
    linarith
  exact_mod_cast h_q_le_N

/-! ### Exact-Prefix One- and Two-Prime Tail Closure `ω(N)` Lower Bound -/

/-- If `N` is a quasiperfect number with exact prefix `m₀ ^ 2 ‖ N` (`0 < m₀`,
    `σ(m₀ ^ 2) ≠ 2 * m₀ ^ 2 + 1`), and both one-prime and two-prime infinite tails
    above `m₀` are refuted, then the cofactor `N / m₀ ^ 2` has at least 3 distinct
    prime factors, forcing `ω(N) ≥ ω(m₀) + 3`. -/
@[ualbf_core_theorem]
theorem qpn_omega_ge_of_exact_prefix_one_two_prime_closed {m₀ N : ℕ}
    (h_qpn : IsQuasiperfect N) (hm₀ : 0 < m₀)
    (h_dvd : m₀ ^ 2 ∣ N) (h_cop : Nat.Coprime m₀ (N / m₀ ^ 2))
    (h_not_self : sigma (m₀ ^ 2) ≠ 2 * m₀ ^ 2 + 1)
    (h_one : ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime m₀ p →
      ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a)))
    (h_two : ∀ p q a b : ℕ, p.Prime → q.Prime → p < q → 1 ≤ a → 1 ≤ b →
      Nat.Coprime m₀ p → Nat.Coprime m₀ q →
      ¬ IsQuasiperfect (m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b))) :
    3 ≤ (N / m₀ ^ 2).primeFactors.card ∧ m₀.primeFactors.card + 3 ≤ N.primeFactors.card := by
  set K := N / m₀ ^ 2 with hK_def
  have hN_eq : N = m₀ ^ 2 * K := (Nat.mul_div_cancel' h_dvd).symm
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have hm₀_sq_ne : m₀ ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt hm₀)
  have hK_ne : K ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hN_eq; exact hN_ne hN_eq
  have hK_prime_info : ∀ p ∈ K.primeFactors,
      p.Prime ∧ Nat.Coprime m₀ p ∧ ∃ a : ℕ, 1 ≤ a ∧ K.factorization p = 2 * a := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd_K : p ∣ K := (Nat.mem_primeFactors.mp hp).2.1
    have hp_dvd_N : p ∣ N := dvd_trans hp_dvd_K (by rw [hN_eq]; exact dvd_mul_left K (m₀ ^ 2))
    have hp_N : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, hN_ne⟩
    have hcop_p : Nat.Coprime m₀ p := h_cop.coprime_dvd_right hp_dvd_K
    have hp_ndvd_m₀ : ¬ p ∣ m₀ := fun hd => by
      have h1 : p ∣ Nat.gcd m₀ p := Nat.dvd_gcd hd dvd_rfl
      rw [hcop_p.gcd_eq_one] at h1
      exact hp_prime.not_dvd_one h1
    have hfac_m₀ : (m₀ ^ 2).factorization p = 0 := by
      rw [Nat.factorization_pow]; simp [Nat.factorization_eq_zero_of_not_dvd hp_ndvd_m₀]
    have hfac_eq : K.factorization p = N.factorization p := by
      have hmul : N.factorization p = (m₀ ^ 2).factorization p + K.factorization p := by
        rw [hN_eq, Nat.factorization_mul hm₀_sq_ne hK_ne]; rfl
      omega
    obtain ⟨a, ha⟩ := qpn_factorization_even h_qpn p
    have hge2 := qpn_factorization_ge_two h_qpn hp_N
    exact ⟨hp_prime, hcop_p, a, by omega, by omega⟩
  have hK_card_ge3 : 3 ≤ K.primeFactors.card := by
    by_contra hlt
    have hlt' : K.primeFactors.card < 3 := Nat.lt_of_not_le hlt
    have hK_prod : ∏ p ∈ K.primeFactors, p ^ K.factorization p = K :=
      Nat.prod_factorization_pow_eq_self hK_ne
    interval_cases hcard : K.primeFactors.card
    · have h_empty : K.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
      rw [h_empty, Finset.prod_empty] at hK_prod
      have hN_m0 : N = m₀ ^ 2 := by rw [hN_eq, ← hK_prod, mul_one]
      have hsig := h_qpn.2
      rw [hN_m0] at hsig
      exact h_not_self hsig
    · obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hcard
      have hp_mem : p ∈ K.primeFactors := by rw [hp_set]; simp
      obtain ⟨hp_prime, hcop_p, a, ha1, hfac_p⟩ := hK_prime_info p hp_mem
      rw [hp_set, Finset.prod_singleton, hfac_p] at hK_prod
      have hN_form : N = m₀ ^ 2 * p ^ (2 * a) := by rw [hN_eq, ← hK_prod]
      exact h_one p a hp_prime ha1 hcop_p (hN_form ▸ h_qpn)
    · obtain ⟨p, q, hne, hpq_set⟩ := Finset.card_eq_two.mp hcard
      have hp_mem : p ∈ K.primeFactors := by rw [hpq_set]; simp
      have hq_mem : q ∈ K.primeFactors := by rw [hpq_set]; simp
      obtain ⟨hp_prime, hcop_p, a, ha1, hfac_p⟩ := hK_prime_info p hp_mem
      obtain ⟨hq_prime, hcop_q, b, hb1, hfac_q⟩ := hK_prime_info q hq_mem
      rw [hpq_set, Finset.prod_pair hne, hfac_p, hfac_q] at hK_prod
      rcases lt_or_gt_of_ne hne with hlt_pq | hgt_pq
      · have hN_form : N = m₀ ^ 2 * p ^ (2 * a) * q ^ (2 * b) := by
          rw [hN_eq, ← hK_prod, mul_assoc]
        exact h_two p q a b hp_prime hq_prime hlt_pq ha1 hb1 hcop_p hcop_q (hN_form ▸ h_qpn)
      · have hN_form : N = m₀ ^ 2 * q ^ (2 * b) * p ^ (2 * a) := by
          rw [hN_eq, ← hK_prod, mul_comm (p ^ (2 * a)), mul_assoc]
        exact h_two q p b a hq_prime hp_prime hgt_pq hb1 ha1 hcop_q hcop_p (hN_form ▸ h_qpn)
  refine ⟨hK_card_ge3, ?_⟩
  have hpf_eq : N.primeFactors = m₀.primeFactors ∪ K.primeFactors := by
    rw [hN_eq, Nat.primeFactors_mul hm₀_sq_ne hK_ne, Nat.primeFactors_pow m₀ (by decide)]
  have hdisj : Disjoint m₀.primeFactors K.primeFactors := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hprime := (Nat.mem_primeFactors.mp hp1).1
    have hd1 := (Nat.mem_primeFactors.mp hp1).2.1
    have hd2 := (Nat.mem_primeFactors.mp hp2).2.1
    have hgcd : p ∣ Nat.gcd m₀ K := Nat.dvd_gcd hd1 hd2
    rw [h_cop.gcd_eq_one] at hgcd
    exact hprime.not_dvd_one hgcd
  rw [hpf_eq, Finset.card_union_of_disjoint hdisj]
  omega

end UALBF.QPN.AnalyticalLowerBound
