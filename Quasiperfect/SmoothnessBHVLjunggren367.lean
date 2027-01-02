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
import Quasiperfect.Kernel.SigmaSmoothness367Core
import Quasiperfect.Obstruction
import Quasiperfect.SmoothnessBHVLjunggren331Reduction
import Quasiperfect.SmoothnessBHVLjunggren367Buckets
import Quasiperfect.SmoothnessBHVLjunggren367Chi8
import Quasiperfect.SmoothnessBHVLjunggren367Reduction
import Quasiperfect.SmoothnessBound

/-!
# BHV, Ljunggren, `χ_8`, and Padé Smoothness Exclusion for `B = 367` (Layer 2)

Extends `Quasiperfect.SmoothnessBHVLjunggren331` to the `B = 367` frontier
(`|Q_{<367}| = 34`, 14 buckets, per-bucket cutoffs `P_cut_367`):

- `fiber_prod_le_pade_367`: replaces the Weierstrass bound `1 / (1 - B)` with the
  proved rational Padé bound `(2 + B) / (2 - B)` from `NumberTheory.RationalBounds.Weierstrass`.
- `tail_prod_pade_367_le`: proves per-fiber Padé tail product bounds
  `≤ 125946 / 10^5` (`3 ∣ N`) and `≤ 132025 / 10^5` (`3 ∤ N`) using `χ_8`-filtered
  Rankin buckets (`r = 53, 173` collapse to `0`).
- `qpn_abundancy_366_smooth_div3_le` and `qpn_sigma_not_366_smooth_bhv_ljunggren`:
  combines exact exception valuations `v_3(N) = 4` (`121 / 81`) and `v_17(N) = 2`
  (`307 / 289`) with the Padé tail bound to prove `abundancy_index N ≤ 1999 / 1000 < 2`
  (`3 ∣ N`) and `≤ 170 / 100 < 2` (`3 ∤ N`).

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SmoothnessBHVLjunggren

open UALBF
open NumberTheory.RationalBounds
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.SigmaSmoothness281
open UALBF.QPN.SmoothnessBound

private lemma sigma_pp_div_le_one_add_inv_pred_367 {p e : ℕ} (hp : p.Prime) :
    (sigma (p ^ e) : ℚ) / (p ^ e : ℚ) ≤ 1 + (1 : ℚ) / ((p : ℚ) - 1) := by
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have hgeom : (sigma (p ^ e) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
    rw [sigma_pp_eq_geom_331 hp]; push_cast; exact geom_sum_mul (p : ℚ) (e + 1)
  have h1 : (sigma (p ^ e) : ℚ) * ((p : ℚ) - 1) ≤ (p : ℚ) ^ e * (p : ℚ) := by
    rw [hgeom, pow_succ]; linarith
  have h2 : (sigma (p ^ e) : ℚ) / (p ^ e : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    rw [div_le_div_iff₀ hpow_pos hsub_pos]; linarith
  have h3 : (p : ℚ) / ((p : ℚ) - 1) = 1 + (1 : ℚ) / ((p : ℚ) - 1) := by field_simp; ring
  linarith

private lemma abundancy_index_eq_prod_primeFactors_367 {N : ℕ} (hN : N ≠ 0) :
    abundancy_index N =
      ∏ p ∈ N.primeFactors, ((sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)) := by
  unfold abundancy_index
  have hN_eq : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    simpa [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hN).symm
  have hsig_eq : sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) :=
    NumberTheory.QAdicConservation.sigma_eq_prod_primeFactors hN
  rw [Finset.prod_div_distrib, hsig_eq]
  conv_lhs => arg 2; rw [hN_eq]
  push_cast; rfl

/-- Per-fiber rational Padé product upper bound `(2 + B) / (2 - B)` replacing Weierstrass `1 / (1 - B)`. -/
private lemma fiber_prod_le_pade_367 {N : ℕ} {S : Finset ℕ} {B : ℚ}
    (hS_sub : S ⊆ N.primeFactors)
    (hsum : ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ B) (hB : B < 2) :
    ∏ p ∈ S, ((sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)) ≤
      (2 + B) / (2 - B) := by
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
    exact sigma_pp_div_le_one_add_inv_pred_367 (Nat.prime_of_mem_primeFactors (hS_sub hp))
  have hpade := prod_one_plus_le_pade S (fun p => (1 : ℚ) / ((p : ℚ) - 1)) hinv_nn (by linarith)
  have hmono := pade_le_pade_of_le hsum hB
  exact le_trans hstep1 (le_trans hpade hmono)

private def RFin367 : Finset ℕ := {3, 5, 7, 11, 13, 17, 23, 29, 41, 47, 53, 89, 113, 173}

private def BRest367NS (r : ℕ) : ℚ :=
  match r with
  | 5 => 729668 / (10 ^ 7) | 7 => 305461 / (10 ^ 7) | 11 => 501914 / (10 ^ 7)
  | 13 => 15050 / (10 ^ 7) | 17 => 42929 / (10 ^ 7) | 23 => 5463 / (10 ^ 7)
  | 29 => 53942 / (10 ^ 7) | 41 => 11112 / (10 ^ 7) | 47 => 9989 / (10 ^ 7)
  | 53 => 0 | 89 => 11032 / (10 ^ 7) | 113 => 13445 / (10 ^ 7) | 173 => 0 | _ => 0

private lemma fiber_sums_rest_367_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 367)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_367 ((N.factorization p + 1).minFac) ≤ p) :
    ∀ r ∈ RFin367.erase 3,
      ∑ p ∈ T.filter (fun p => (N.factorization p + 1).minFac = r),
        (1 : ℚ) / ((p : ℚ) - 1) ≤ BRest367NS r := by
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have hprime_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), p.Prime :=
    fun _ p hp => Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1)
  have hge_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), P_cut_367 r ≤ p := by
    intro r p hp; have hp' := Finset.mem_filter.mp hp; simpa [rOf, hp'.2] using hT_ge p hp'.1
  have hcap_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      (sigma (p ^ (r - 1))).factorization r ≤ 1 := by
    intro r p hp; have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_367 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.2
  have hsmooth_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r),
      ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r := by
    intro r p hp; have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_367 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.1
  intro r hr
  have hr' : r ∈ ({5, 7, 11, 13, 17, 23, 29, 41, 47, 53, 89, 113, 173} : Finset ℕ) := by
    simpa [RFin367] using hr
  fin_cases hr'
  · exact bucket367_ns_r5_le (hprime_f 5) (hge_f 5)
      (fun p hp q hq => by have h := hsmooth_f 5 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 5)
  · exact bucket367_ns_r7_le (hprime_f 7) (hge_f 7)
      (fun p hp q hq => by have h := hsmooth_f 7 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 7)
  · exact bucket367_ns_r11_le (hprime_f 11) (hge_f 11)
      (fun p hp q hq => by have h := hsmooth_f 11 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 11)
  · exact bucket367_ns_r13_le (hprime_f 13) (hge_f 13)
      (fun p hp q hq => by have h := hsmooth_f 13 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 13)
  · exact bucket367_ns_r17_le (hprime_f 17) (hge_f 17)
      (fun p hp q hq => by have h := hsmooth_f 17 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 17)
  · exact bucket367_ns_r23_le (hprime_f 23) (hge_f 23)
      (fun p hp q hq => by have h := hsmooth_f 23 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 23)
  · exact bucket367_ns_r29_le (hprime_f 29) (hge_f 29)
      (fun p hp q hq => by have h := hsmooth_f 29 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 29)
  · exact bucket367_ns_r41_le (hprime_f 41) (hge_f 41)
      (fun p hp q hq => by have h := hsmooth_f 41 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 41)
  · exact bucket367_ns_r47_le (hprime_f 47) (hge_f 47)
      (fun p hp q hq => by have h := hsmooth_f 47 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 47)
  · exact bucket367_ns_r53_le (hprime_f 53) (hge_f 53)
      (fun p hp q hq => by have h := hsmooth_f 53 p hp q hq; simp [DForR367] at h; simpa using h)
  · exact bucket367_ns_r89_le (hprime_f 89) (hge_f 89)
      (fun p hp q hq => by have h := hsmooth_f 89 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 89)
  · exact bucket367_ns_r113_le (hprime_f 113) (hge_f 113)
      (fun p hp q hq => by have h := hsmooth_f 113 p hp q hq; simp [DForR367] at h; simpa using h) (hcap_f 113)
  · exact bucket367_ns_r173_le (hprime_f 173) (hge_f 173)
      (fun p hp q hq => by have h := hsmooth_f 173 p hp q hq; simp [DForR367] at h; simpa using h)

private lemma fiber_sum_r3_367_div3_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 367)
    (h3_dvd : 3 ∣ N)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_367 ((N.factorization p + 1).minFac) ≤ p) :
    ∑ p ∈ T.filter (fun p => (N.factorization p + 1).minFac = 3),
      (1 : ℚ) / ((p : ℚ) - 1) ≤ 606169 / (10 ^ 7) := by
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
    fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
  apply bucket367_ns_r3_no3_le
  · intro p hp; exact Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1)
  · intro p hp; have hp' := Finset.mem_filter.mp hp; simpa [rOf, hp'.2] using hT_ge p hp'.1
  · intro p hp q hq
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_367 h_qpn h_smooth (hT_sub hp'.1)
    have hmem : q ∈ DForR367 3 := by
      have h1 := hred.2.2.2.2.1
      rw [show (N.factorization p + 1).minFac = 3 from hp'.2] at h1
      exact h1 q hq
    have hq_ne_3 : q ≠ 3 := by
      rintro rfl
      have h3_dvd_p : 3 ∣ sigma (p ^ 2) := Nat.dvd_of_mem_primeFactors hq
      have hsig_dvd : sigma (p ^ 2) ∣ sigma N := by simpa [rOf, hp'.2] using hred.2.2.2.1
      exact h3_ndvd_sig (dvd_trans h3_dvd_p hsig_dvd)
    simp only [DForR367, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with rfl | hrest
    · exact False.elim (hq_ne_3 rfl)
    · exact hrest
  · intro p hp; have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_367 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.2

/-- Per-fiber rational Padé tail product bound at `B = 367` with `χ_8`-filtered non-square
    Rankin buckets: `≤ 125946 / 10^5` (`3 ∣ N`) and `≤ 132025 / 10^5` (`3 ∤ N`). -/
@[ualbf_core_theorem]
theorem tail_prod_pade_367_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 367)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_367 ((N.factorization p + 1).minFac) ≤ p) :
    let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
    (3 ∣ N → ∏ p ∈ T, fAb p ≤ 125946 / (10 ^ 5)) ∧
    (¬ (3 ∣ N) → ∏ p ∈ T, fAb p ≤ 132025 / (10 ^ 5)) := by
  intro fAb
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have hmaps : ∀ p ∈ T, rOf p ∈ RFin367 := by
    intro p hp
    have hr_mem : rOf p ∈ R367 := (prime_minFac_reduction_367 h_qpn h_smooth (hT_sub hp)).2.2.1
    simp only [R367, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    simp only [RFin367, Finset.mem_insert, Finset.mem_singleton]
    exact hr_mem
  have hfiber :
      ∏ p ∈ T, fAb p = ∏ r ∈ RFin367, ∏ p ∈ T.filter (fun p => rOf p = r), fAb p :=
    (Finset.prod_fiberwise_of_maps_to hmaps _).symm
  have hsub_f : ∀ r, T.filter (fun p => rOf p = r) ⊆ N.primeFactors :=
    fun _ p hp => hT_sub (Finset.mem_filter.mp hp).1
  have hprod_nn : ∀ r, (0 : ℚ) ≤ ∏ p ∈ T.filter (fun p => rOf p = r), fAb p :=
    fun _ => Finset.prod_nonneg (fun _ _ => by dsimp only [fAb]; positivity)
  have hrest := fiber_sums_rest_367_le h_qpn h_smooth T hT_sub hT_ge
  have hBRest_lt : ∀ r ∈ RFin367.erase 3, BRest367NS r < 2 := by
    intro r hr
    have hr' : r ∈ ({5, 7, 11, 13, 17, 23, 29, 41, 47, 53, 89, 113, 173} : Finset ℕ) := by
      simpa [RFin367] using hr
    fin_cases hr' <;> norm_num [BRest367NS]
  have hprod_of_r3 : ∀ {b3 : ℚ}, b3 < 2 →
      (∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ b3) →
      ∏ p ∈ T, fAb p ≤
        ∏ r ∈ RFin367, ((2 + (if r = 3 then b3 else BRest367NS r)) /
          (2 - (if r = 3 then b3 else BRest367NS r))) := by
    intro b3 hb3 hsum3
    rw [hfiber]
    apply Finset.prod_le_prod (fun r _ => hprod_nn r)
    intro r hr
    by_cases h3 : r = 3
    · subst h3
      exact fiber_prod_le_pade_367 (hsub_f 3) hsum3 (by simpa using hb3)
    · have hmem : r ∈ RFin367.erase 3 := Finset.mem_erase.mpr ⟨h3, hr⟩
      exact fiber_prod_le_pade_367 (hsub_f r)
        (by simpa [h3, rOf] using hrest r hmem) (by simpa [h3] using hBRest_lt r hmem)
  constructor
  · intro h3_dvd
    have hr3 := fiber_sum_r3_367_div3_le h_qpn h_smooth h3_dvd T hT_sub hT_ge
    have hstep := hprod_of_r3 (by norm_num : (606169 : ℚ) / (10 ^ 7) < 2) hr3
    have hnum :
        ∏ r ∈ RFin367, ((2 + (if r = 3 then (606169 : ℚ) / (10 ^ 7) else BRest367NS r)) /
          (2 - (if r = 3 then (606169 : ℚ) / (10 ^ 7) else BRest367NS r))) ≤
          125946 / (10 ^ 5) := by
      norm_num [RFin367, BRest367NS]
    exact le_trans hstep hnum
  · intro _
    have hr3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 1076702 / (10 ^ 7) :=
      bucket367_ns_r3_all_le
        (fun p hp => Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1))
        (fun p hp => by have hp' := Finset.mem_filter.mp hp; simpa [rOf, hp'.2] using hT_ge p hp'.1)
        (fun p hp q hq => by
          have hp' := Finset.mem_filter.mp hp
          have hred := prime_minFac_reduction_367 h_qpn h_smooth (hT_sub hp'.1)
          have hmem : q ∈ DForR367 3 := by
            have h1 := hred.2.2.2.2.1
            rw [show (N.factorization p + 1).minFac = 3 from hp'.2] at h1
            exact h1 q hq
          simp only [DForR367, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
        (fun p hp => by
          have hp' := Finset.mem_filter.mp hp
          have hred := prime_minFac_reduction_367 h_qpn h_smooth (hT_sub hp'.1)
          simpa [rOf, hp'.2] using hred.2.2.2.2.2)
    have hstep := hprod_of_r3 (by norm_num : (1076702 : ℚ) / (10 ^ 7) < 2) hr3
    have hnum :
        ∏ r ∈ RFin367, ((2 + (if r = 3 then (1076702 : ℚ) / (10 ^ 7) else BRest367NS r)) /
          (2 - (if r = 3 then (1076702 : ℚ) / (10 ^ 7) else BRest367NS r))) ≤
          132025 / (10 ^ 5) := by
      norm_num [RFin367, BRest367NS]
    exact le_trans hstep hnum

/-- Verified `3 ∣ N` abundancy upper bound under 366-smooth `σ(N)`:
    uses exact `v_3(N) = 4` (`121 / 81`) and `v_17(N) = 2` (`307 / 289`) with the
    rational Padé tail product bound (`abundancy_index N ≤ 1999 / 1000 < 2`). -/
@[ualbf_core_theorem]
theorem qpn_abundancy_366_smooth_div3_le
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < P_cut_367 r → r ∈ R367 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) →
      (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 31 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 367)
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
  have hT_ge : ∀ p ∈ T, P_cut_367 ((N.factorization p + 1).minFac) ≤ p := by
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
    have hred := prime_minFac_reduction_367 h_qpn h_smooth hp_mem
    have hpair := h_small hp_prime hp_ge_3 hlt hred.2.2.1 hred.2.2.2.2.1
    rcases hpair with ⟨rfl, hr3⟩ | ⟨rfl, _⟩ | ⟨rfl, hr3⟩ | ⟨rfl, _⟩
    · have hsig_dvd : sigma (7 ^ 2) ∣ sigma N := by simpa [hr3] using hred.2.2.2.1
      have h3_dvd_57 : 3 ∣ sigma (7 ^ 2) := by
        rw [sigma_pp_eq_geom_331 (by norm_num : Nat.Prime 7)]; decide
      exact h3_ndvd_sig (dvd_trans h3_dvd_57 hsig_dvd)
    · exact hp_ne_17 rfl
    · have hsig_dvd : sigma (31 ^ 2) ∣ sigma N := by simpa [hr3] using hred.2.2.2.1
      have h3_dvd_993 : 3 ∣ sigma (31 ^ 2) := by
        rw [sigma_pp_eq_geom_331 (by norm_num : Nat.Prime 31)]; decide
      exact h3_ndvd_sig (dvd_trans h3_dvd_993 hsig_dvd)
    · exact hp_ne_3 rfl
  have hprod_T_le : ∏ p ∈ T, fAb p ≤ 125946 / (10 ^ 5) :=
    (tail_prod_pade_367_le h_qpn h_smooth T hT_sub hT_ge).1 h3_dvd
  have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
  have hf3_eq : fAb 3 = 121 / 81 := by
    have hv3 := qpn_val_three_eq_four_of_366_smooth h_small h_qpn h_smooth h3_dvd
    dsimp only [fAb]
    rw [hv3, sigma_pp_eq_geom_331 Nat.prime_three]
    norm_num [Finset.sum_range_succ]
  have hS3_le : ∏ p ∈ S3, fAb p ≤ (307 / 289 : ℚ) * (125946 / (10 ^ 5)) := by
    by_cases h17 : 17 ∈ S3
    · rw [← Finset.mul_prod_erase S3 fAb h17]
      have h17_dvd : 17 ∣ N := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase h17)
      have hv17 := qpn_val_seventeen_eq_two_of_366_smooth h_small h_qpn h_smooth h17_dvd
      have hf17_eq : fAb 17 = 307 / 289 := by
        dsimp only [fAb]
        rw [hv17, sigma_pp_eq_geom_331 (by norm_num : Nat.Prime 17)]
        norm_num [Finset.sum_range_succ]
      rw [hf17_eq]
      exact mul_le_mul_of_nonneg_left hprod_T_le (by norm_num)
    · have hTeq : T = S3 := Finset.erase_eq_of_notMem h17
      rw [← hTeq]
      calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
        _ ≤ (307 / 289 : ℚ) * (125946 / (10 ^ 5)) := mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
  have hS3_nn : (0 : ℚ) ≤ ∏ p ∈ S3, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
  rw [abundancy_index_eq_prod_primeFactors_367 hN_ne0, ← Finset.mul_prod_erase _ fAb h3_mem, hf3_eq]
  calc (121 / 81 : ℚ) * ∏ p ∈ S3, fAb p
      ≤ (121 / 81 : ℚ) * ((307 / 289 : ℚ) * (125946 / (10 ^ 5))) :=
        mul_le_mul_of_nonneg_left hS3_le (by norm_num)
    _ ≤ 1999 / 1000 := by norm_num

/-- Parameterized 366-smoothness exclusion using `χ_8`-filtered non-square Rankin
    bounds, rational Padé tail bounds, and exact `v_3 = 4`, `v_17 = 2` exception valuations. -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_366_smooth_bhv_ljunggren
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < P_cut_367 r → r ∈ R367 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) →
      (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 31 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ¬ (∀ q ∈ (sigma N).primeFactors, q < 367) := by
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
  · have habund_le := qpn_abundancy_366_smooth_div3_le h_small h_qpn h_smooth h3_dvd
    linarith
  · let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
    have hfAb_nn : ∀ p, (0 : ℚ) ≤ fAb p := fun p => by dsimp only [fAb]; positivity
    set S7 := N.primeFactors.erase 7
    set S17 := S7.erase 17
    set T := S17.erase 31
    have hT_sub : T ⊆ N.primeFactors :=
      Finset.Subset.trans (Finset.erase_subset 31 S17)
        (Finset.Subset.trans (Finset.erase_subset 17 S7) (Finset.erase_subset 7 _))
    have hT_ge : ∀ p ∈ T, P_cut_367 ((N.factorization p + 1).minFac) ≤ p := by
      intro p hp
      have hp_ne_31 : p ≠ 31 := (Finset.mem_erase.mp hp).1
      have hp_S17 : p ∈ S17 := (Finset.mem_erase.mp hp).2
      have hp_ne_17 : p ≠ 17 := (Finset.mem_erase.mp hp_S17).1
      have hp_S7 : p ∈ S7 := (Finset.mem_erase.mp hp_S17).2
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
      have hred := prime_minFac_reduction_367 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hp_ne_7 rfl
      · exact hp_ne_17 rfl
      · exact hp_ne_31 rfl
      · exact h3_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 132025 / (10 ^ 5) :=
      (tail_prod_pade_367_le h_qpn h_smooth T hT_sub hT_ge).2 h3_dvd
    have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
    have hS17_le : ∏ p ∈ S17, fAb p ≤ (31 / 30 : ℚ) * (132025 / (10 ^ 5)) := by
      by_cases h31 : 31 ∈ S17
      · rw [← Finset.mul_prod_erase S17 fAb h31]
        have hf31_le : fAb 31 ≤ 31 / 30 := by
          have h := sigma_pp_div_le_one_add_inv_pred_367 (e := N.factorization 31) (by norm_num : Nat.Prime 31)
          dsimp only [fAb]; linarith
        exact mul_le_mul hf31_le hprod_T_le hT_nn (by norm_num)
      · rw [← Finset.erase_eq_of_notMem h31]
        calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
          _ ≤ (31 / 30 : ℚ) * (132025 / (10 ^ 5)) := mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
    have hS17_nn : (0 : ℚ) ≤ ∏ p ∈ S17, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
    have hS7_le : ∏ p ∈ S7, fAb p ≤ (17 / 16 : ℚ) * ((31 / 30 : ℚ) * (132025 / (10 ^ 5))) := by
      by_cases h17 : 17 ∈ S7
      · rw [← Finset.mul_prod_erase S7 fAb h17]
        have hf17_le : fAb 17 ≤ 17 / 16 := by
          have h := sigma_pp_div_le_one_add_inv_pred_367 (e := N.factorization 17) (by norm_num : Nat.Prime 17)
          dsimp only [fAb]; linarith
        exact mul_le_mul hf17_le hS17_le hS17_nn (by norm_num)
      · rw [← Finset.erase_eq_of_notMem h17]
        calc ∏ p ∈ S17, fAb p = 1 * ∏ p ∈ S17, fAb p := (one_mul _).symm
          _ ≤ (17 / 16 : ℚ) * ((31 / 30 : ℚ) * (132025 / (10 ^ 5))) :=
            mul_le_mul (by norm_num) hS17_le hS17_nn (by norm_num)
    have hS7_nn : (0 : ℚ) ≤ ∏ p ∈ S7, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
    have habund_le : abundancy_index N ≤ 170 / 100 := by
      rw [abundancy_index_eq_prod_primeFactors_367 hN_ne0]
      by_cases h7 : 7 ∈ N.primeFactors
      · rw [← Finset.mul_prod_erase _ fAb h7]
        have hf7_le : fAb 7 ≤ 7 / 6 := by
          have h := sigma_pp_div_le_one_add_inv_pred_367 (e := N.factorization 7) (by norm_num : Nat.Prime 7)
          dsimp only [fAb]; linarith
        calc fAb 7 * ∏ p ∈ S7, fAb p
            ≤ (7 / 6 : ℚ) * ((17 / 16 : ℚ) * ((31 / 30 : ℚ) * (132025 / (10 ^ 5)))) :=
              mul_le_mul hf7_le hS7_le hS7_nn (by norm_num)
          _ ≤ 170 / 100 := by norm_num
      · rw [← Finset.erase_eq_of_notMem h7]
        calc ∏ p ∈ S7, fAb p = 1 * ∏ p ∈ S7, fAb p := (one_mul _).symm
          _ ≤ (7 / 6 : ℚ) * ((17 / 16 : ℚ) * ((31 / 30 : ℚ) * (132025 / (10 ^ 5)))) :=
            mul_le_mul (by norm_num) hS7_le hS7_nn (by norm_num)
          _ ≤ 170 / 100 := by norm_num
    linarith

end UALBF.QPN.SmoothnessBHVLjunggren
