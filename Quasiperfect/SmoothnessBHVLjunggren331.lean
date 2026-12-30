import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.QAdicConservation
import NumberTheory.RationalBounds.Weierstrass
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.SigmaSmoothnessCore
import Quasiperfect.Obstruction
import Quasiperfect.SmoothnessBHVLjunggren331Buckets
import Quasiperfect.SmoothnessBHVLjunggren331Reduction
import Quasiperfect.SmoothnessBound

/-!
# BHV and Ljunggren Smoothness Exclusion for `B = 331` (Layer 2)

Extends `Quasiperfect.SmoothnessBHVLjunggren` to the full `B = 331` frontier
(`|Q_{<331}| = 30`, 13 buckets, per-bucket cutoffs `P_cut_331`):

- `rankin_sum_331_non_square_div3_le`: proves `∑_{p ∈ T} 1 / (p - 1) ≤ 220934 / 10^6`.
- `tail_prod_weierstrass_331_non_square_le`: proves per-fiber Weierstrass tail
  product bounds `≤ 12542 / 10^4` (`3 ∣ N`) and `≤ 13153 / 10^4` (`3 ∤ N`).
- `qpn_abundancy_330_smooth_div3_le` and `qpn_sigma_not_330_smooth_bhv_ljunggren`:
  accounts for the `(17, 3)` exception factor `17 / 16` (`abundancy_index N ≤ 1999 / 1000 < 2`
  for `3 ∣ N` and `≤ 164 / 100 < 2` for `3 ∤ N`) to close the `B = 331` exclusion.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SmoothnessBHVLjunggren

open UALBF
open NumberTheory.RationalBounds
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.SigmaSmoothness281
open UALBF.QPN.SmoothnessBound

private lemma sigma_pp_div_le_one_add_inv_pred_331 {p e : ℕ} (hp : p.Prime) :
    (sigma (p ^ e) : ℚ) / (p ^ e : ℚ) ≤ 1 + (1 : ℚ) / ((p : ℚ) - 1) := by
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have hgeom : (sigma (p ^ e) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
    rw [sigma_pp_eq_geom_331 hp]
    push_cast
    exact geom_sum_mul (p : ℚ) (e + 1)
  have h1 : (sigma (p ^ e) : ℚ) * ((p : ℚ) - 1) ≤ (p : ℚ) ^ e * (p : ℚ) := by
    rw [hgeom, pow_succ]
    linarith
  have h2 : (sigma (p ^ e) : ℚ) / (p ^ e : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    rw [div_le_div_iff₀ hpow_pos hsub_pos]
    linarith
  have h3 : (p : ℚ) / ((p : ℚ) - 1) = 1 + (1 : ℚ) / ((p : ℚ) - 1) := by
    field_simp
    ring
  linarith

private lemma abundancy_index_eq_prod_primeFactors_331 {N : ℕ} (hN : N ≠ 0) :
    abundancy_index N =
      ∏ p ∈ N.primeFactors, ((sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)) := by
  unfold abundancy_index
  have hN_eq : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hN).symm
  have hsig_eq : sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) :=
    NumberTheory.QAdicConservation.sigma_eq_prod_primeFactors hN
  rw [Finset.prod_div_distrib, hsig_eq]
  conv_lhs => arg 2; rw [hN_eq]
  push_cast
  rfl

private lemma fiber_prod_le_inv_weierstrass_331 {N : ℕ} {S : Finset ℕ} {B : ℚ}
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
    exact sigma_pp_div_le_one_add_inv_pred_331 (Nat.prime_of_mem_primeFactors (hS_sub hp))
  have hweier := prod_one_plus_le_inv S (fun p => (1 : ℚ) / ((p : ℚ) - 1)) hinv_nn (by linarith)
  have hden_pos : (0 : ℚ) < 1 - B := by linarith
  have hinv_le : 1 / (1 - ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1)) ≤ 1 / (1 - B) :=
    div_le_div_of_nonneg_left one_pos.le hden_pos (by linarith)
  exact le_trans hstep1 (le_trans hweier hinv_le)

private def RFin331 : Finset ℕ := {3, 5, 7, 11, 13, 17, 23, 29, 41, 47, 53, 89, 113}

private def BRest331NS (r : ℕ) : ℚ :=
  match r with
  | 5 => 791829 / (10 ^ 7) | 7 => 255159 / (10 ^ 7) | 11 => 105594 / (10 ^ 7)
  | 13 => 44288 / (10 ^ 7) | 17 => 179686 / (10 ^ 7) | 23 => 10255 / (10 ^ 7)
  | 29 => 91161 / (10 ^ 7) | 41 => 62337 / (10 ^ 7) | 47 => 18750 / (10 ^ 7)
  | 53 => 25615 / (10 ^ 7) | 89 => 32911 / (10 ^ 7) | 113 => 40140 / (10 ^ 7) | _ => 0

private lemma fiber_sums_rest_331_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 331)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_331 ((N.factorization p + 1).minFac) ≤ p) :
    ∀ r ∈ RFin331.erase 3,
      ∑ p ∈ T.filter (fun p => (N.factorization p + 1).minFac = r),
        (1 : ℚ) / ((p : ℚ) - 1) ≤ BRest331NS r := by
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have hprime_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), p.Prime :=
    fun _ p hp => Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1)
  have hge_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), P_cut_331 r ≤ p := by
    intro r p hp; have hp' := Finset.mem_filter.mp hp; simpa [rOf, hp'.2] using hT_ge p hp'.1
  have hcap_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
    intro r p hp; have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_331 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.2
  have hsmooth_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r := by
    intro r p hp; have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_331 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.1
  intro r hr
  have hr' : r ∈ ({5, 7, 11, 13, 17, 23, 29, 41, 47, 53, 89, 113} : Finset ℕ) := by
    simpa [RFin331] using hr
  fin_cases hr'
  · exact bucket331_ns_r5_le (hprime_f 5) (hge_f 5)
      (fun p hp q hq => by have h := hsmooth_f 5 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 5)
  · exact bucket331_ns_r7_le (hprime_f 7) (hge_f 7)
      (fun p hp q hq => by have h := hsmooth_f 7 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 7)
  · exact bucket331_ns_r11_le (hprime_f 11) (hge_f 11)
      (fun p hp q hq => by have h := hsmooth_f 11 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 11)
  · exact bucket331_ns_r13_le (hprime_f 13) (hge_f 13)
      (fun p hp q hq => by have h := hsmooth_f 13 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 13)
  · exact bucket331_ns_r17_le (hprime_f 17) (hge_f 17)
      (fun p hp q hq => by have h := hsmooth_f 17 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 17)
  · exact bucket331_ns_r23_le (hprime_f 23) (hge_f 23)
      (fun p hp q hq => by have h := hsmooth_f 23 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 23)
  · exact bucket331_ns_r29_le (hprime_f 29) (hge_f 29)
      (fun p hp q hq => by have h := hsmooth_f 29 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 29)
  · exact bucket331_ns_r41_le (hprime_f 41) (hge_f 41)
      (fun p hp q hq => by have h := hsmooth_f 41 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 41)
  · exact bucket331_ns_r47_le (hprime_f 47) (hge_f 47)
      (fun p hp q hq => by have h := hsmooth_f 47 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 47)
  · exact bucket331_ns_r53_le (hprime_f 53) (hge_f 53)
      (fun p hp q hq => by have h := hsmooth_f 53 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 53)
  · exact bucket331_ns_r89_le (hprime_f 89) (hge_f 89)
      (fun p hp q hq => by have h := hsmooth_f 89 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 89)
  · exact bucket331_ns_r113_le (hprime_f 113) (hge_f 113)
      (fun p hp q hq => by have h := hsmooth_f 113 p hp q hq; simp [DForR331] at h; simpa using h) (hcap_f 113)

private lemma fiber_sum_r3_331_div3_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 331)
    (h3_dvd : 3 ∣ N)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_331 ((N.factorization p + 1).minFac) ≤ p) :
    ∑ p ∈ T.filter (fun p => (N.factorization p + 1).minFac = 3),
      (1 : ℚ) / ((p : ℚ) - 1) ≤ 551611 / (10 ^ 7) := by
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
    fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
  apply bucket331_ns_r3_no3_le
  · intro p hp; exact Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1)
  · intro p hp; have hp' := Finset.mem_filter.mp hp; simpa [rOf, hp'.2] using hT_ge p hp'.1
  · intro p hp q hq
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_331 h_qpn h_smooth (hT_sub hp'.1)
    have hmem : q ∈ DForR331 3 := by
      have h1 := hred.2.2.2.2.1
      rw [show (N.factorization p + 1).minFac = 3 from hp'.2] at h1
      exact h1 q hq
    have hq_ne_3 : q ≠ 3 := by
      rintro rfl
      have h3_dvd_p : 3 ∣ sigma (p ^ 2) := Nat.dvd_of_mem_primeFactors hq
      have hsig_dvd : sigma (p ^ 2) ∣ sigma N := by simpa [rOf, hp'.2] using hred.2.2.2.1
      exact h3_ndvd_sig (dvd_trans h3_dvd_p hsig_dvd)
    simp only [DForR331, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with rfl | hrest
    · exact False.elim (hq_ne_3 rfl)
    · exact hrest
  · intro p hp; have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_331 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.2

/-- Verified `3 ∣ N` total Rankin tail sum at `B = 331` with Ljunggren non-square
    exclusion: `∑_{p ∈ T} 1 / (p - 1) ≤ 220934 / 10^6`. -/
@[ualbf_core_theorem]
theorem rankin_sum_331_non_square_div3_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 331)
    (h3_dvd : 3 ∣ N)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_331 ((N.factorization p + 1).minFac) ≤ p) :
    ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 220934 / (10 ^ 6) := by
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have hmaps : ∀ p ∈ T, rOf p ∈ RFin331 := by
    intro p hp
    have hr_mem : rOf p ∈ R331 := (prime_minFac_reduction_331 h_qpn h_smooth (hT_sub hp)).2.2.1
    simp only [R331, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    simp only [RFin331, Finset.mem_insert, Finset.mem_singleton]
    exact hr_mem
  have hfiber :
      ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) =
        ∑ r ∈ RFin331, ∑ p ∈ T.filter (fun p => rOf p = r), (1 : ℚ) / ((p : ℚ) - 1) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  let B : ℕ → ℚ := fun r => if r = 3 then 551611 / (10 ^ 7) else BRest331NS r
  have hrest := fiber_sums_rest_331_le h_qpn h_smooth T hT_sub hT_ge
  have hr3 := fiber_sum_r3_331_div3_le h_qpn h_smooth h3_dvd T hT_sub hT_ge
  have hle :
      ∑ r ∈ RFin331, ∑ p ∈ T.filter (fun p => rOf p = r), (1 : ℚ) / ((p : ℚ) - 1) ≤
        ∑ r ∈ RFin331, B r := by
    apply Finset.sum_le_sum
    intro r hr
    by_cases h3 : r = 3
    · subst h3; simpa [B, rOf] using hr3
    · simpa [B, h3, rOf] using hrest r (Finset.mem_erase.mpr ⟨h3, hr⟩)
  have hnum : ∑ r ∈ RFin331, B r ≤ 220934 / (10 ^ 6) := by norm_num [RFin331, B, BRest331NS]
  rw [hfiber]
  exact le_trans hle hnum

/-- Per-fiber Weierstrass tail product bound at `B = 331` with Ljunggren non-square
    Rankin buckets: `≤ 12542 / 10^4` (`3 ∣ N`) and `≤ 13153 / 10^4` (`3 ∤ N`). -/
@[ualbf_core_theorem]
theorem tail_prod_weierstrass_331_non_square_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 331)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_331 ((N.factorization p + 1).minFac) ≤ p) :
    let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
    (3 ∣ N → ∏ p ∈ T, fAb p ≤ 12542 / (10 ^ 4)) ∧
    (¬ (3 ∣ N) → ∏ p ∈ T, fAb p ≤ 13153 / (10 ^ 4)) := by
  intro fAb
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have hmaps : ∀ p ∈ T, rOf p ∈ RFin331 := by
    intro p hp
    have hr_mem : rOf p ∈ R331 := (prime_minFac_reduction_331 h_qpn h_smooth (hT_sub hp)).2.2.1
    simp only [R331, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    simp only [RFin331, Finset.mem_insert, Finset.mem_singleton]
    exact hr_mem
  have hfiber :
      ∏ p ∈ T, fAb p = ∏ r ∈ RFin331, ∏ p ∈ T.filter (fun p => rOf p = r), fAb p :=
    (Finset.prod_fiberwise_of_maps_to hmaps _).symm
  have hsub_f : ∀ r, T.filter (fun p => rOf p = r) ⊆ N.primeFactors :=
    fun _ p hp => hT_sub (Finset.mem_filter.mp hp).1
  have hprod_nn : ∀ r, (0 : ℚ) ≤ ∏ p ∈ T.filter (fun p => rOf p = r), fAb p :=
    fun _ => Finset.prod_nonneg (fun _ _ => by dsimp only [fAb]; positivity)
  have hrest := fiber_sums_rest_331_le h_qpn h_smooth T hT_sub hT_ge
  have hBRest_lt : ∀ r ∈ RFin331.erase 3, BRest331NS r < 1 := by
    intro r hr
    have hr' : r ∈ ({5, 7, 11, 13, 17, 23, 29, 41, 47, 53, 89, 113} : Finset ℕ) := by
      simpa [RFin331] using hr
    fin_cases hr' <;> norm_num [BRest331NS]
  have hprod_of_r3 : ∀ {b3 : ℚ}, b3 < 1 →
      (∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ b3) →
      ∏ p ∈ T, fAb p ≤ ∏ r ∈ RFin331, (1 / (1 - (if r = 3 then b3 else BRest331NS r))) := by
    intro b3 hb3 hsum3
    rw [hfiber]
    apply Finset.prod_le_prod (fun r _ => hprod_nn r)
    intro r hr
    by_cases h3 : r = 3
    · subst h3
      exact fiber_prod_le_inv_weierstrass_331 (hsub_f 3) hsum3 (by simpa using hb3)
    · have hmem : r ∈ RFin331.erase 3 := Finset.mem_erase.mpr ⟨h3, hr⟩
      exact fiber_prod_le_inv_weierstrass_331 (hsub_f r)
        (by simpa [h3, rOf] using hrest r hmem) (by simpa [h3] using hBRest_lt r hmem)
  constructor
  · intro h3_dvd
    have hr3 := fiber_sum_r3_331_div3_le h_qpn h_smooth h3_dvd T hT_sub hT_ge
    have hstep := hprod_of_r3 (by norm_num : (551611 : ℚ) / (10 ^ 7) < 1) hr3
    have hnum : ∏ r ∈ RFin331, (1 / (1 - (if r = 3 then (551611 : ℚ) / (10 ^ 7) else BRest331NS r))) ≤
        12542 / (10 ^ 4) := by
      norm_num [RFin331, BRest331NS]
    exact le_trans hstep hnum
  · intro _
    have hr3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 990334 / (10 ^ 7) :=
      bucket331_ns_r3_all_le
        (fun p hp => Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1))
        (fun p hp => by have hp' := Finset.mem_filter.mp hp; simpa [rOf, hp'.2] using hT_ge p hp'.1)
        (fun p hp q hq => by
          have hp' := Finset.mem_filter.mp hp
          have hred := prime_minFac_reduction_331 h_qpn h_smooth (hT_sub hp'.1)
          have hmem : q ∈ DForR331 3 := by
            have h1 := hred.2.2.2.2.1
            rw [show (N.factorization p + 1).minFac = 3 from hp'.2] at h1
            exact h1 q hq
          simp only [DForR331, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
        (fun p hp => by
          have hp' := Finset.mem_filter.mp hp
          have hred := prime_minFac_reduction_331 h_qpn h_smooth (hT_sub hp'.1)
          simpa [rOf, hp'.2] using hred.2.2.2.2.2)
    have hstep := hprod_of_r3 (by norm_num : (990334 : ℚ) / (10 ^ 7) < 1) hr3
    have hnum : ∏ r ∈ RFin331, (1 / (1 - (if r = 3 then (990334 : ℚ) / (10 ^ 7) else BRest331NS r))) ≤
        13153 / (10 ^ 4) := by
      norm_num [RFin331, BRest331NS]
    exact le_trans hstep hnum

/-- Verified `3 ∣ N` abundancy upper bound under 330-smooth `σ(N)`:
    accounts for the `(17, 3)` exception factor `17 / 16` (`abundancy_index N ≤ 1999 / 1000 < 2`). -/
@[ualbf_core_theorem]
theorem qpn_abundancy_330_smooth_div3_le
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < P_cut_331 r → r ∈ R331 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r) →
      (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 331)
    (h3_dvd : 3 ∣ N) :
    abundancy_index N ≤ 1999 / 1000 := by
  have hN_ne0 : N ≠ 0 := h_qpn.1.ne'
  let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
  have hfAb_nn : ∀ p, (0 : ℚ) ≤ fAb p := fun p => by dsimp only [fAb]; positivity
  have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
    fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hN_ne0⟩
  set S3 := N.primeFactors.erase 3
  set T := S3.erase 17
  have hT_sub : T ⊆ N.primeFactors := Finset.Subset.trans (Finset.erase_subset 17 S3) (Finset.erase_subset 3 _)
  have hT_ge : ∀ p ∈ T, P_cut_331 ((N.factorization p + 1).minFac) ≤ p := by
    intro p hp
    have hp_ne_17 : p ≠ 17 := (Finset.mem_erase.mp hp).1
    have hp_S3 : p ∈ S3 := (Finset.mem_erase.mp hp).2
    have hp_ne_3 : p ≠ 3 := (Finset.mem_erase.mp hp_S3).1
    have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp_S3).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_ge_3 : 3 ≤ p := by
      have h_odd := (qpn_is_odd_square h_qpn).1
      have hp_ne_2 : p ≠ 2 := by
        rintro rfl; obtain ⟨k, hk⟩ := h_odd; obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp_mem; omega
      have := hp_prime.two_le; omega
    by_contra hlt
    push Not at hlt
    have hred := prime_minFac_reduction_331 h_qpn h_smooth hp_mem
    have hpair := h_small hp_prime hp_ge_3 hlt hred.2.2.1 hred.2.2.2.2.1
    rcases hpair with ⟨rfl, hr3⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · have hsig_dvd : sigma (7 ^ 2) ∣ sigma N := by simpa [hr3] using hred.2.2.2.1
      have h3_dvd_57 : 3 ∣ sigma (7 ^ 2) := by
        rw [sigma_pp_eq_geom_331 (by decide : Nat.Prime 7)]; decide
      exact h3_ndvd_sig (dvd_trans h3_dvd_57 hsig_dvd)
    · exact hp_ne_17 rfl
    · exact hp_ne_3 rfl
  have hprod_T_le : ∏ p ∈ T, fAb p ≤ 12542 / (10 ^ 4) :=
    (tail_prod_weierstrass_331_non_square_le h_qpn h_smooth T hT_sub hT_ge).1 h3_dvd
  have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
  have hf3_le : fAb 3 ≤ 3 / 2 := by
    have h := sigma_pp_div_le_one_add_inv_pred_331 (e := N.factorization 3) Nat.prime_three
    dsimp only [fAb]; linarith
  have hS3_le : ∏ p ∈ S3, fAb p ≤ (17 / 16 : ℚ) * (12542 / (10 ^ 4)) := by
    by_cases h17 : 17 ∈ S3
    · rw [← Finset.mul_prod_erase S3 fAb h17]
      have hf17_le : fAb 17 ≤ 17 / 16 := by
        have h := sigma_pp_div_le_one_add_inv_pred_331 (e := N.factorization 17) (by decide : Nat.Prime 17)
        dsimp only [fAb]; linarith
      exact mul_le_mul hf17_le hprod_T_le hT_nn (by norm_num)
    · have hTeq : T = S3 := Finset.erase_eq_of_notMem h17
      rw [← hTeq]
      calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
        _ ≤ (17 / 16 : ℚ) * (12542 / (10 ^ 4)) := mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
  have hS3_nn : (0 : ℚ) ≤ ∏ p ∈ S3, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
  rw [abundancy_index_eq_prod_primeFactors_331 hN_ne0, ← Finset.mul_prod_erase _ fAb h3_mem]
  calc fAb 3 * ∏ p ∈ S3, fAb p
      ≤ (3 / 2 : ℚ) * ((17 / 16 : ℚ) * (12542 / (10 ^ 4))) := mul_le_mul hf3_le hS3_le hS3_nn (by norm_num)
    _ ≤ 1999 / 1000 := by norm_num

/-- Parameterized 330-smoothness exclusion using Ljunggren non-square Rankin
    bounds (`3 ∣ N` abundancy `≤ 1999 / 1000` and `3 ∤ N` abundancy `≤ 164 / 100`). -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_330_smooth_bhv_ljunggren
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < P_cut_331 r → r ∈ R331 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR331 r) →
      (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 331) := by
  intro h_smooth
  have hN_ne0 : N ≠ 0 := h_qpn.1.ne'
  have hN_pos_q : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
  have habund_gt2 : (2 : ℚ) < abundancy_index N := by
    have htarget : abundancy_index N = 2 + 1 / (N : ℚ) := by
      unfold abundancy_index; rw [h_qpn.2]; push_cast
      have hne : (N : ℚ) ≠ 0 := ne_of_gt hN_pos_q; field_simp
    rw [htarget]
    have hinv : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hN_pos_q
    linarith
  by_cases h3_dvd : 3 ∣ N
  · have habund_le := qpn_abundancy_330_smooth_div3_le h_small h_qpn h_smooth h3_dvd
    linarith
  · let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
    have hfAb_nn : ∀ p, (0 : ℚ) ≤ fAb p := fun p => by dsimp only [fAb]; positivity
    set S7 := N.primeFactors.erase 7
    set T := S7.erase 17
    have hT_sub : T ⊆ N.primeFactors := Finset.Subset.trans (Finset.erase_subset 17 S7) (Finset.erase_subset 7 _)
    have hT_ge : ∀ p ∈ T, P_cut_331 ((N.factorization p + 1).minFac) ≤ p := by
      intro p hp
      have hp_ne_17 : p ≠ 17 := (Finset.mem_erase.mp hp).1
      have hp_S7 : p ∈ S7 := (Finset.mem_erase.mp hp).2
      have hp_ne_7 : p ≠ 7 := (Finset.mem_erase.mp hp_S7).1
      have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp_S7).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_ge_3 : 3 ≤ p := by
        have h_odd := (qpn_is_odd_square h_qpn).1
        have hp_ne_2 : p ≠ 2 := by
          rintro rfl; obtain ⟨k, hk⟩ := h_odd; obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp_mem; omega
        have := hp_prime.two_le; omega
      by_contra hlt
      push Not at hlt
      have hred := prime_minFac_reduction_331 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hp_ne_7 rfl
      · exact hp_ne_17 rfl
      · exact h3_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 13153 / (10 ^ 4) :=
      (tail_prod_weierstrass_331_non_square_le h_qpn h_smooth T hT_sub hT_ge).2 h3_dvd
    have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
    have hS7_le : ∏ p ∈ S7, fAb p ≤ (17 / 16 : ℚ) * (13153 / (10 ^ 4)) := by
      by_cases h17 : 17 ∈ S7
      · rw [← Finset.mul_prod_erase S7 fAb h17]
        have hf17_le : fAb 17 ≤ 17 / 16 := by
          have h := sigma_pp_div_le_one_add_inv_pred_331 (e := N.factorization 17) (by decide : Nat.Prime 17)
          dsimp only [fAb]; linarith
        exact mul_le_mul hf17_le hprod_T_le hT_nn (by norm_num)
      · have hTeq : T = S7 := Finset.erase_eq_of_notMem h17
        rw [← hTeq]
        calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
          _ ≤ (17 / 16 : ℚ) * (13153 / (10 ^ 4)) := mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
    have hS7_nn : (0 : ℚ) ≤ ∏ p ∈ S7, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
    have habund_le : abundancy_index N ≤ 164 / 100 := by
      rw [abundancy_index_eq_prod_primeFactors_331 hN_ne0]
      by_cases h7 : 7 ∈ N.primeFactors
      · rw [← Finset.mul_prod_erase _ fAb h7]
        have hf7_le : fAb 7 ≤ 7 / 6 := by
          have h := sigma_pp_div_le_one_add_inv_pred_331 (e := N.factorization 7) (by decide : Nat.Prime 7)
          dsimp only [fAb]; linarith
        calc fAb 7 * ∏ p ∈ S7, fAb p
            ≤ (7 / 6 : ℚ) * ((17 / 16 : ℚ) * (13153 / (10 ^ 4))) := mul_le_mul hf7_le hS7_le hS7_nn (by norm_num)
          _ ≤ 164 / 100 := by norm_num
      · have hS7eq : S7 = N.primeFactors := Finset.erase_eq_of_notMem h7
        rw [← hS7eq]
        calc ∏ p ∈ S7, fAb p = 1 * ∏ p ∈ S7, fAb p := (one_mul _).symm
          _ ≤ (7 / 6 : ℚ) * ((17 / 16 : ℚ) * (13153 / (10 ^ 4))) := mul_le_mul (by norm_num) hS7_le hS7_nn (by norm_num)
          _ ≤ 164 / 100 := by norm_num
    linarith

end UALBF.QPN.SmoothnessBHVLjunggren
