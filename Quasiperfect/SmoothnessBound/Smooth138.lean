import Quasiperfect.SmoothnessBound.Buckets139

/-!
# Tail Rankin Assembly for `P^+(σ(N)) ≥ 139`
-/

namespace UALBF.QPN.SmoothnessBound

open UALBF
open NumberTheory.RationalBounds
open NumberTheory.Zsigmondy
open UALBF.Pure.DivisorSum
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.TouchardQPN
open UALBF.QPN.Valuation

lemma tail_sum_rankin_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 139)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, 65539 ≤ p) :
    (3 ∣ N → ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 159565 / (10 ^ 6)) ∧
    (¬ (3 ∣ N) → ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 184499 / (10 ^ 6)) := by
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  let RFin : Finset ℕ := {3, 5, 7, 11, 13, 17, 29, 41, 53}
  have hmaps : ∀ p ∈ T, rOf p ∈ RFin := by
    intro p hp
    have hred := prime_minFac_reduction_139 h_qpn h_smooth (hT_sub hp)
    have hr_mem : rOf p ∈ R139 := hred.2.2.1
    simp only [R139, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    simp only [RFin, Finset.mem_insert, Finset.mem_singleton]
    exact hr_mem
  have hfiber :
      ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) =
        ∑ r ∈ RFin, ∑ p ∈ T.filter (fun p => rOf p = r), (1 : ℚ) / ((p : ℚ) - 1) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hRFin_expand :
      ∑ r ∈ RFin, ∑ p ∈ T.filter (fun p => rOf p = r), (1 : ℚ) / ((p : ℚ) - 1) =
        (∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 5), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 7), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 11), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 13), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 17), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 29), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 41), (1 : ℚ) / ((p : ℚ) - 1)) +
        (∑ p ∈ T.filter (fun p => rOf p = 53), (1 : ℚ) / ((p : ℚ) - 1)) := by
    simp [RFin]
    ring
  have hprime_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), p.Prime :=
    fun _ p hp => Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1)
  have hge_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), 65539 ≤ p :=
    fun _ p hp => hT_ge p (Finset.mem_filter.mp hp).1
  have hcap_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
    intro r p hp
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_139 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.2
  have hsmooth_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r := by
    intro r p hp
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_139 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.1
  have hb5 : ∑ p ∈ T.filter (fun p => rOf p = 5), (1 : ℚ) / ((p : ℚ) - 1) ≤ 32246 / (10 ^ 6) :=
    bucket_r5_le (hprime_f 5) (hge_f 5)
      (fun p hp q hq => by
        have hmem := hsmooth_f 5 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmem)
      (hcap_f 5)
  have hb7 : ∑ p ∈ T.filter (fun p => rOf p = 7), (1 : ℚ) / ((p : ℚ) - 1) ≤ 9415 / (10 ^ 6) :=
    bucket_r7_le (hprime_f 7) (hge_f 7)
      (fun p hp q hq => by
        have hmem := hsmooth_f 7 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmem)
      (hcap_f 7)
  have hb11 : ∑ p ∈ T.filter (fun p => rOf p = 11), (1 : ℚ) / ((p : ℚ) - 1) ≤ 44764 / (10 ^ 6) :=
    bucket_r11_le (hprime_f 11) (hge_f 11)
      (fun p hp q hq => by
        have hmem := hsmooth_f 11 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmem)
      (hcap_f 11)
  have hb13 : ∑ p ∈ T.filter (fun p => rOf p = 13), (1 : ℚ) / ((p : ℚ) - 1) ≤ 2529 / (10 ^ 6) :=
    bucket_r13_le (hprime_f 13) (hge_f 13)
      (fun p hp q hq => by
        have hmem := hsmooth_f 13 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]
        exact hmem)
      (hcap_f 13)
  have hb17 : ∑ p ∈ T.filter (fun p => rOf p = 17), (1 : ℚ) / ((p : ℚ) - 1) ≤ 6457 / (10 ^ 6) :=
    bucket_r17_le (hprime_f 17) (hge_f 17)
      (fun p hp q hq => by
        have hmem := hsmooth_f 17 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmem)
      (hcap_f 17)
  have hb29 : ∑ p ∈ T.filter (fun p => rOf p = 29), (1 : ℚ) / ((p : ℚ) - 1) ≤ 6830 / (10 ^ 6) :=
    bucket_r29_le (hprime_f 29) (hge_f 29)
      (fun p hp q hq => by
        have hmem := hsmooth_f 29 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]
        exact hmem)
      (hcap_f 29)
  have hb41 : ∑ p ∈ T.filter (fun p => rOf p = 41), (1 : ℚ) / ((p : ℚ) - 1) ≤ 17727 / (10 ^ 6) :=
    bucket_r41_le (hprime_f 41) (hge_f 41)
      (fun p hp q hq => by
        have hmem := hsmooth_f 41 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hmem)
      (hcap_f 41)
  have hb53 : ∑ p ∈ T.filter (fun p => rOf p = 53), (1 : ℚ) / ((p : ℚ) - 1) ≤ 10993 / (10 ^ 6) :=
    bucket_r53_le (hprime_f 53) (hge_f 53)
      (fun p hp q hq => by
        have hmem := hsmooth_f 53 p hp q hq
        simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]
        exact hmem)
      (hcap_f 53)
  constructor
  · intro h3_dvd
    have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
      fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
    have hb3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 28604 / (10 ^ 6) :=
      bucket_r3_no3_le (hprime_f 3) (hge_f 3)
        (fun p hp q hq => by
          have hp' := Finset.mem_filter.mp hp
          have hred := prime_minFac_reduction_139 h_qpn h_smooth (hT_sub hp'.1)
          have hmem := hsmooth_f 3 p hp q hq
          have hq_ne_3 : q ≠ 3 := by
            rintro rfl
            have h3_dvd_p : 3 ∣ sigma (p ^ 2) := Nat.dvd_of_mem_primeFactors hq
            have hsig_dvd : sigma (p ^ 2) ∣ sigma N := by
              simpa [rOf, hp'.2] using hred.2.2.2.1
            exact h3_ndvd_sig (dvd_trans h3_dvd_p hsig_dvd)
          simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hmem with rfl | hrest
          · exact False.elim (hq_ne_3 rfl)
          · exact hrest)
        (hcap_f 3)
    rw [hfiber, hRFin_expand]
    linarith
  · intro _
    have hb3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 53538 / (10 ^ 6) :=
      bucket_r3_all_le (hprime_f 3) (hge_f 3)
        (fun p hp q hq => by
          have hmem := hsmooth_f 3 p hp q hq
          simp only [DForR, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hmem)
        (hcap_f 3)
    rw [hfiber, hRFin_expand]
    linarith

/-- Parameterized 138-smoothness exclusion given the small-prime classification below `65539`. -/
theorem qpn_sigma_not_138_smooth_of_small_primes
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < 65539 → r ∈ R139 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 139) := by
  intro h_smooth
  have hN_ne0 : N ≠ 0 := h_qpn.1.ne'
  have hN_pos_q : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
  have habund_gt2 : (2 : ℚ) < abundancy_index N := by
    have htarget : abundancy_index N = 2 + 1 / (N : ℚ) := by
      unfold abundancy_index
      rw [h_qpn.2]
      push_cast
      have hne : (N : ℚ) ≠ 0 := ne_of_gt hN_pos_q
      field_simp
    rw [htarget]
    have hinv : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hN_pos_q
    linarith
  let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
  have hfAb_nn : ∀ p, (0 : ℚ) ≤ fAb p := fun p => by dsimp only [fAb]; positivity
  by_cases h3_dvd : 3 ∣ N
  · -- Case 1: 3 ∣ N. By gcd(N, σ(N)) = 1, 3 ∤ σ(N), excluding (p = 7, r = 3).
    have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
      fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
    have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hN_ne0⟩
    set T := N.primeFactors.erase 3
    have hT_sub : T ⊆ N.primeFactors := Finset.erase_subset 3 N.primeFactors
    have hT_ge : ∀ p ∈ T, 65539 ≤ p := by
      intro p hp
      have hp_ne_3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_ge_3 : 3 ≤ p := by
        have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
        have hp_ne_2 : p ≠ 2 := by
          rintro rfl
          obtain ⟨k, hk⟩ := h_odd_N
          obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp_mem
          omega
        have := hp_prime.two_le
        omega
      by_contra hlt
      push Not at hlt
      have hred := prime_minFac_reduction_139 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt
        hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, hr3⟩ | ⟨rfl, _⟩
      · have hsig_dvd : sigma (7 ^ 2) ∣ sigma N := by simpa [hr3] using hred.2.2.2.1
        have h3_dvd_57 : 3 ∣ sigma (7 ^ 2) := by
          rw [sigma_pp_eq_geom (by decide : Nat.Prime 7)]
          decide
        exact h3_ndvd_sig (dvd_trans h3_dvd_57 hsig_dvd)
      · exact hp_ne_3 rfl
    have hsum_tight : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 159565 / (10 ^ 6) :=
      (tail_sum_rankin_le h_qpn h_smooth T hT_sub hT_ge).1 h3_dvd
    have h10_6 : ((10 : ℚ) ^ 6) = (1000 : ℚ) * 1000 := by
      have h10_3 : (10 : ℚ) ^ 3 = 1000 := by norm_num
      rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, h10_3]
    have hsum_le : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 4 / 25 := by
      have hfrac : (159565 : ℚ) / ((10 : ℚ) ^ 6) ≤ 4 / 25 := by
        rw [h10_6, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (159565 : ℚ) ≤ 160 * 1000 := by norm_num
        calc (159565 : ℚ) * 25 ≤ (160 * 1000) * 25 := by linarith
          _ = 4 * (1000 * 1000) := by ring
      exact le_trans hsum_tight hfrac
    have hinv_nn : ∀ p ∈ T, (0 : ℚ) ≤ (1 : ℚ) / ((p : ℚ) - 1) := by
      intro p hp
      have hp_ge := hT_ge p hp
      have : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (65539 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge
        linarith
      positivity
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 1 / (1 - 4 / 25) := by
      have hstep1 : ∏ p ∈ T, fAb p ≤ ∏ p ∈ T, (1 + (1 : ℚ) / ((p : ℚ) - 1)) := by
        apply Finset.prod_le_prod (fun p _ => hfAb_nn p)
        intro p hp
        exact sigma_pp_div_le_one_add_inv_pred (Nat.prime_of_mem_primeFactors (hT_sub hp))
      have hweier := prod_one_plus_le_inv T (fun p => (1 : ℚ) / ((p : ℚ) - 1)) hinv_nn (by linarith)
      have hden_pos : (0 : ℚ) < 1 - 4 / 25 := by norm_num
      have hinv_le : 1 / (1 - ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1)) ≤ 1 / (1 - 4 / 25) :=
        div_le_div_of_nonneg_left one_pos.le hden_pos (by linarith)
      exact le_trans hstep1 (le_trans hweier hinv_le)
    have hf3_le : fAb 3 ≤ 3 / 2 := by
      have h := sigma_pp_div_le_one_add_inv_pred (v := N.factorization 3) Nat.prime_three
      dsimp only [fAb]
      linarith
    have habund_le : abundancy_index N ≤ 25 / 14 := by
      rw [abundancy_index_eq_prod_primeFactors hN_ne0, ← Finset.mul_prod_erase _ fAb h3_mem]
      have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
      calc fAb 3 * ∏ p ∈ T, fAb p
          ≤ (3 / 2 : ℚ) * (1 / (1 - 4 / 25)) :=
            mul_le_mul hf3_le hprod_T_le hT_nn (by norm_num)
        _ ≤ 25 / 14 := by norm_num
    linarith
  · -- Case 2: 3 ∤ N. Then 3 ∉ N.primeFactors, excluding (p = 3, r = 5).
    set T := N.primeFactors.erase 7
    have hT_sub : T ⊆ N.primeFactors := Finset.erase_subset 7 N.primeFactors
    have hT_ge : ∀ p ∈ T, 65539 ≤ p := by
      intro p hp
      have hp_ne_7 : p ≠ 7 := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_ge_3 : 3 ≤ p := by
        have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
        have hp_ne_2 : p ≠ 2 := by
          rintro rfl
          obtain ⟨k, hk⟩ := h_odd_N
          obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp_mem
          omega
        have := hp_prime.two_le
        omega
      by_contra hlt
      push Not at hlt
      have hred := prime_minFac_reduction_139 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt
        hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hp_ne_7 rfl
      · exact h3_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
    have hsum_tight : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 184499 / (10 ^ 6) :=
      (tail_sum_rankin_le h_qpn h_smooth T hT_sub hT_ge).2 h3_dvd
    have h10_6 : ((10 : ℚ) ^ 6) = (1000 : ℚ) * 1000 := by
      have h10_3 : (10 : ℚ) ^ 3 = 1000 := by norm_num
      rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, h10_3]
    have hsum_le : ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 37 / 200 := by
      have hfrac : (184499 : ℚ) / ((10 : ℚ) ^ 6) ≤ 37 / 200 := by
        rw [h10_6, div_le_div_iff₀ (by positivity) (by norm_num)]
        have h1 : (184499 : ℚ) ≤ 185 * 1000 := by norm_num
        calc (184499 : ℚ) * 200 ≤ (185 * 1000) * 200 := by linarith
          _ = 37 * (1000 * 1000) := by ring
      exact le_trans hsum_tight hfrac
    have hinv_nn : ∀ p ∈ T, (0 : ℚ) ≤ (1 : ℚ) / ((p : ℚ) - 1) := by
      intro p hp
      have hp_ge := hT_ge p hp
      have : (0 : ℚ) < (p : ℚ) - 1 := by
        have : (65539 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_ge
        linarith
      positivity
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 1 / (1 - 37 / 200) := by
      have hstep1 : ∏ p ∈ T, fAb p ≤ ∏ p ∈ T, (1 + (1 : ℚ) / ((p : ℚ) - 1)) := by
        apply Finset.prod_le_prod (fun p _ => hfAb_nn p)
        intro p hp
        exact sigma_pp_div_le_one_add_inv_pred (Nat.prime_of_mem_primeFactors (hT_sub hp))
      have hweier := prod_one_plus_le_inv T (fun p => (1 : ℚ) / ((p : ℚ) - 1)) hinv_nn (by linarith)
      have hden_pos : (0 : ℚ) < 1 - 37 / 200 := by norm_num
      have hinv_le : 1 / (1 - ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1)) ≤ 1 / (1 - 37 / 200) :=
        div_le_div_of_nonneg_left one_pos.le hden_pos (by linarith)
      exact le_trans hstep1 (le_trans hweier hinv_le)
    have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
    have habund_le : abundancy_index N ≤ 1400 / 978 := by
      rw [abundancy_index_eq_prod_primeFactors hN_ne0]
      by_cases h7 : 7 ∈ N.primeFactors
      · rw [← Finset.mul_prod_erase _ fAb h7]
        have hf7_le : fAb 7 ≤ 7 / 6 := by
          have h := sigma_pp_div_le_one_add_inv_pred (v := N.factorization 7)
            (by decide : Nat.Prime 7)
          dsimp only [fAb]
          linarith
        calc fAb 7 * ∏ p ∈ T, fAb p
            ≤ (7 / 6 : ℚ) * (1 / (1 - 37 / 200)) :=
              mul_le_mul hf7_le hprod_T_le hT_nn (by norm_num)
          _ ≤ 1400 / 978 := by norm_num
      · have hTeq : T = N.primeFactors := Finset.erase_eq_of_notMem h7
        rw [← hTeq]
        calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
          _ ≤ (7 / 6 : ℚ) * (1 / (1 - 37 / 200)) :=
              mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
          _ ≤ 1400 / 978 := by norm_num
    linarith


end UALBF.QPN.SmoothnessBound
