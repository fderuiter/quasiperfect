import Quasiperfect.SmoothnessBound.Buckets281

/-!
# Fiber Weierstrass Assembly for `P^+(σ(N)) ≥ 281`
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

open UALBF.QPN.SigmaSmoothness281

private lemma fiber_prod_le_inv_weierstrass {N : ℕ} {S : Finset ℕ} {B : ℚ}
    (hS_sub : S ⊆ N.primeFactors)
    (hsum : ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ B) (hB : B < 1) :
    ∏ p ∈ S, ((sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)) ≤
      1 / (1 - B) := by
  have hf_nn : ∀ p ∈ S,
      (0 : ℚ) ≤ (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ) :=
    fun _ _ => by positivity
  have hinv_nn : ∀ p ∈ S, (0 : ℚ) ≤ (1 : ℚ) / ((p : ℚ) - 1) := by
    intro p hp
    have hp_gt1 : (1 : ℚ) < (p : ℚ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (hS_sub hp)).one_lt
    have : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    positivity
  have hstep1 :
      ∏ p ∈ S, ((sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)) ≤
        ∏ p ∈ S, (1 + (1 : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_le_prod hf_nn
    intro p hp
    exact sigma_pp_div_le_one_add_inv_pred (Nat.prime_of_mem_primeFactors (hS_sub hp))
  have hweier := prod_one_plus_le_inv S (fun p => (1 : ℚ) / ((p : ℚ) - 1)) hinv_nn (by linarith)
  have hden_pos : (0 : ℚ) < 1 - B := by linarith
  have hinv_le : 1 / (1 - ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1)) ≤ 1 / (1 - B) :=
    div_le_div_of_nonneg_left one_pos.le hden_pos (by linarith)
  exact le_trans hstep1 (le_trans hweier hinv_le)

/-- Per-fiber Weierstrass product bound over all 12 buckets `r ∈ R281` for a tail set `T ⊆ N.primeFactors`
    whose elements satisfy `P_cut_281 (rOf p) ≤ p`. -/
private lemma tail_prod_weierstrass_281_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 281)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p) :
    let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
    (3 ∣ N → ∏ p ∈ T, fAb p ≤ 1313 / 1000) ∧
    (¬ (3 ∣ N) → ∏ p ∈ T, fAb p ≤ 1364 / 1000) := by
  intro fAb
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  let RFin : Finset ℕ := {3, 5, 7, 11, 13, 17, 23, 29, 41, 53, 89, 113}
  have hmaps : ∀ p ∈ T, rOf p ∈ RFin := by
    intro p hp
    have hr_mem : rOf p ∈ R281 := (prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp)).2.2.1
    simp only [R281, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    simp only [RFin, Finset.mem_insert, Finset.mem_singleton]
    exact hr_mem
  have hfiber :
      ∏ p ∈ T, fAb p = ∏ r ∈ RFin, ∏ p ∈ T.filter (fun p => rOf p = r), fAb p :=
    (Finset.prod_fiberwise_of_maps_to hmaps _).symm
  have hprime_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), p.Prime :=
    fun _ p hp => Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1)
  have hsub_f : ∀ r, T.filter (fun p => rOf p = r) ⊆ N.primeFactors :=
    fun _ p hp => hT_sub (Finset.mem_filter.mp hp).1
  have hge_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), P_cut_281 r ≤ p := by
    intro r p hp
    have hp' := Finset.mem_filter.mp hp
    simpa [rOf, hp'.2] using hT_ge p hp'.1
  have hcap_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
    intro r p hp
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.2
  have hsmooth_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r := by
    intro r p hp
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.1
  have hsum_5 : ∑ p ∈ T.filter (fun p => rOf p = 5), (1 : ℚ) / ((p : ℚ) - 1) ≤ 123741 / (10 ^ 6) :=
    bucket281_r5_le (hprime_f 5) (hge_f 5)
      (fun p hp q hq => by
        have hmem := hsmooth_f 5 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 5)
  have hsum_7 : ∑ p ∈ T.filter (fun p => rOf p = 7), (1 : ℚ) / ((p : ℚ) - 1) ≤ 16747 / (10 ^ 6) :=
    bucket281_r7_le (hprime_f 7) (hge_f 7)
      (fun p hp q hq => by
        have hmem := hsmooth_f 7 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 7)
  have hsum_11 : ∑ p ∈ T.filter (fun p => rOf p = 11), (1 : ℚ) / ((p : ℚ) - 1) ≤ 13257 / (10 ^ 6) :=
    bucket281_r11_le (hprime_f 11) (hge_f 11)
      (fun p hp q hq => by
        have hmem := hsmooth_f 11 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 11)
  have hsum_13 : ∑ p ∈ T.filter (fun p => rOf p = 13), (1 : ℚ) / ((p : ℚ) - 1) ≤ 1807 / (10 ^ 6) :=
    bucket281_r13_le (hprime_f 13) (hge_f 13)
      (fun p hp q hq => by
        have hmem := hsmooth_f 13 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]; exact hmem)
      (hcap_f 13)
  have hsum_17 : ∑ p ∈ T.filter (fun p => rOf p = 17), (1 : ℚ) / ((p : ℚ) - 1) ≤ 4647 / (10 ^ 6) :=
    bucket281_r17_le (hprime_f 17) (hge_f 17)
      (fun p hp q hq => by
        have hmem := hsmooth_f 17 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 17)
  have hsum_23 : ∑ p ∈ T.filter (fun p => rOf p = 23), (1 : ℚ) / ((p : ℚ) - 1) ≤ 3215 / (10 ^ 6) :=
    bucket281_r23_le (hprime_f 23) (hge_f 23)
      (fun p hp q hq => by
        have hmem := hsmooth_f 23 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]; exact hmem)
      (hcap_f 23)
  have hsum_29 : ∑ p ∈ T.filter (fun p => rOf p = 29), (1 : ℚ) / ((p : ℚ) - 1) ≤ 14602 / (10 ^ 6) :=
    bucket281_r29_le (hprime_f 29) (hge_f 29)
      (fun p hp q hq => by
        have hmem := hsmooth_f 29 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 29)
  have hsum_41 : ∑ p ∈ T.filter (fun p => rOf p = 41), (1 : ℚ) / ((p : ℚ) - 1) ≤ 12788 / (10 ^ 6) :=
    bucket281_r41_le (hprime_f 41) (hge_f 41)
      (fun p hp q hq => by
        have hmem := hsmooth_f 41 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 41)
  have hsum_53 : ∑ p ∈ T.filter (fun p => rOf p = 53), (1 : ℚ) / ((p : ℚ) - 1) ≤ 7917 / (10 ^ 6) :=
    bucket281_r53_le (hprime_f 53) (hge_f 53)
      (fun p hp q hq => by
        have hmem := hsmooth_f 53 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_singleton]; exact hmem)
      (hcap_f 53)
  have hsum_89 : ∑ p ∈ T.filter (fun p => rOf p = 89), (1 : ℚ) / ((p : ℚ) - 1) ≤ 7980 / (10 ^ 6) :=
    bucket281_r89_le (hprime_f 89) (hge_f 89)
      (fun p hp q hq => by
        have hmem := hsmooth_f 89 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 89)
  have hsum_113 : ∑ p ∈ T.filter (fun p => rOf p = 113), (1 : ℚ) / ((p : ℚ) - 1) ≤ 9711 / (10 ^ 6) :=
    bucket281_r113_le (hprime_f 113) (hge_f 113)
      (fun p hp q hq => by
        have hmem := hsmooth_f 113 p hp q hq
        simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
      (hcap_f 113)
  let B_rest : ℕ → ℚ := fun r => match r with
    | 5 => 123741 / (10 ^ 6) | 7 => 16747 / (10 ^ 6) | 11 => 13257 / (10 ^ 6)
    | 13 => 1807 / (10 ^ 6) | 17 => 4647 / (10 ^ 6) | 23 => 3215 / (10 ^ 6)
    | 29 => 14602 / (10 ^ 6) | 41 => 12788 / (10 ^ 6) | 53 => 7917 / (10 ^ 6)
    | 89 => 7980 / (10 ^ 6) | 113 => 9711 / (10 ^ 6) | _ => 0
  have hprod_nn : ∀ r, (0 : ℚ) ≤ ∏ p ∈ T.filter (fun p => rOf p = r), fAb p :=
    fun _ => Finset.prod_nonneg (fun _ _ => by dsimp only [fAb]; positivity)
  constructor
  · intro h3_dvd
    have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
      fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
    have hsum_3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 45452 / (10 ^ 6) :=
      bucket281_r3_no3_le (hprime_f 3) (hge_f 3)
        (fun p hp q hq => by
          have hp' := Finset.mem_filter.mp hp
          have hred := prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp'.1)
          have hmem := hsmooth_f 3 p hp q hq
          have hq_ne_3 : q ≠ 3 := by
            rintro rfl
            have h3_dvd_p : 3 ∣ sigma (p ^ 2) := Nat.dvd_of_mem_primeFactors hq
            have hsig_dvd : sigma (p ^ 2) ∣ sigma N := by simpa [rOf, hp'.2] using hred.2.2.2.1
            exact h3_ndvd_sig (dvd_trans h3_dvd_p hsig_dvd)
          simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hmem with rfl | hrest
          · exact False.elim (hq_ne_3 rfl)
          · exact hrest)
        (hcap_f 3)
    let B : ℕ → ℚ := fun r => if r = 3 then 45452 / (10 ^ 6) else B_rest r
    have hstep : ∏ p ∈ T, fAb p ≤ ∏ r ∈ RFin, (1 / (1 - B r)) := by
      rw [hfiber]
      apply Finset.prod_le_prod (fun r _ => hprod_nn r)
      intro r hr
      fin_cases hr
      · exact fiber_prod_le_inv_weierstrass (hsub_f 3) hsum_3 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 5) hsum_5 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 7) hsum_7 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 11) hsum_11 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 13) hsum_13 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 17) hsum_17 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 23) hsum_23 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 29) hsum_29 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 41) hsum_41 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 53) hsum_53 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 89) hsum_89 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 113) hsum_113 (by norm_num [B, B_rest])
    have hnum : ∏ r ∈ RFin, (1 / (1 - B r)) ≤ 1313 / 1000 := by norm_num [RFin, B, B_rest]
    exact le_trans hstep hnum
  · intro _
    have hsum_3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 81370 / (10 ^ 6) :=
      bucket281_r3_all_le (hprime_f 3) (hge_f 3)
        (fun p hp q hq => by
          have hmem := hsmooth_f 3 p hp q hq
          simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
        (hcap_f 3)
    let B : ℕ → ℚ := fun r => if r = 3 then 81370 / (10 ^ 6) else B_rest r
    have hstep : ∏ p ∈ T, fAb p ≤ ∏ r ∈ RFin, (1 / (1 - B r)) := by
      rw [hfiber]
      apply Finset.prod_le_prod (fun r _ => hprod_nn r)
      intro r hr
      fin_cases hr
      · exact fiber_prod_le_inv_weierstrass (hsub_f 3) hsum_3 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 5) hsum_5 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 7) hsum_7 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 11) hsum_11 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 13) hsum_13 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 17) hsum_17 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 23) hsum_23 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 29) hsum_29 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 41) hsum_41 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 53) hsum_53 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 89) hsum_89 (by norm_num [B, B_rest])
      · exact fiber_prod_le_inv_weierstrass (hsub_f 113) hsum_113 (by norm_num [B, B_rest])
    have hnum : ∏ r ∈ RFin, (1 / (1 - B r)) ≤ 1364 / 1000 := by norm_num [RFin, B, B_rest]
    exact le_trans hstep hnum

/-- Parameterized 280-smoothness exclusion given the per-bucket small-prime classification
    below `P_cut_281 r`. -/
theorem qpn_sigma_not_280_smooth_of_small_primes
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < P_cut_281 r → r ∈ R281 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 281) := by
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
  · have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
      fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
    have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hN_ne0⟩
    set T := N.primeFactors.erase 3
    have hT_sub : T ⊆ N.primeFactors := Finset.erase_subset 3 N.primeFactors
    have hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p := by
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
      have hred := prime_minFac_reduction_281 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, hr3⟩ | ⟨rfl, _⟩
      · have hsig_dvd : sigma (7 ^ 2) ∣ sigma N := by simpa [hr3] using hred.2.2.2.1
        have h3_dvd_57 : 3 ∣ sigma (7 ^ 2) := by
          rw [sigma_pp_eq_geom (by decide : Nat.Prime 7)]
          decide
        exact h3_ndvd_sig (dvd_trans h3_dvd_57 hsig_dvd)
      · exact hp_ne_3 rfl
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 1313 / 1000 :=
      (tail_prod_weierstrass_281_le h_qpn h_smooth T hT_sub hT_ge).1 h3_dvd
    have hf3_le : fAb 3 ≤ 3 / 2 := by
      have h := sigma_pp_div_le_one_add_inv_pred (v := N.factorization 3) Nat.prime_three
      dsimp only [fAb]
      linarith
    have habund_le : abundancy_index N ≤ 197 / 100 := by
      rw [abundancy_index_eq_prod_primeFactors hN_ne0, ← Finset.mul_prod_erase _ fAb h3_mem]
      have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
      calc fAb 3 * ∏ p ∈ T, fAb p
          ≤ (3 / 2 : ℚ) * (1313 / 1000) := mul_le_mul hf3_le hprod_T_le hT_nn (by norm_num)
        _ ≤ 197 / 100 := by norm_num
    linarith
  · set T := N.primeFactors.erase 7
    have hT_sub : T ⊆ N.primeFactors := Finset.erase_subset 7 N.primeFactors
    have hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p := by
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
      have hred := prime_minFac_reduction_281 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hp_ne_7 rfl
      · exact h3_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 1364 / 1000 :=
      (tail_prod_weierstrass_281_le h_qpn h_smooth T hT_sub hT_ge).2 h3_dvd
    have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
    have habund_le : abundancy_index N ≤ 160 / 100 := by
      rw [abundancy_index_eq_prod_primeFactors hN_ne0]
      by_cases h7 : 7 ∈ N.primeFactors
      · rw [← Finset.mul_prod_erase _ fAb h7]
        have hf7_le : fAb 7 ≤ 7 / 6 := by
          have h := sigma_pp_div_le_one_add_inv_pred (v := N.factorization 7)
            (by decide : Nat.Prime 7)
          dsimp only [fAb]
          linarith
        calc fAb 7 * ∏ p ∈ T, fAb p
            ≤ (7 / 6 : ℚ) * (1364 / 1000) := mul_le_mul hf7_le hprod_T_le hT_nn (by norm_num)
          _ ≤ 160 / 100 := by norm_num
      · have hTeq : T = N.primeFactors := Finset.erase_eq_of_notMem h7
        rw [← hTeq]
        calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
          _ ≤ (7 / 6 : ℚ) * (1364 / 1000) := mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
          _ ≤ 160 / 100 := by norm_num
    linarith

end UALBF.QPN.SmoothnessBound
