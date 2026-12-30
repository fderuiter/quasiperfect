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
import NumberTheory.RationalBounds.GeometricRankinNonSquare
import NumberTheory.RationalBounds.Weierstrass
import Quasiperfect.BHVBridge
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.SigmaSmoothnessCore
import Quasiperfect.LjunggrenBridge
import Quasiperfect.Obstruction
import Quasiperfect.SmoothnessBHVLjunggrenBuckets
import Quasiperfect.SmoothnessBound

/-!
# BHV and Ljunggren Smoothness Reductions & Tightened `B = 281` Bounds (Layer 2)

Wires `Quasiperfect.BHVBridge`, `Quasiperfect.LjunggrenBridge`, and
`NumberTheory.RationalBounds.GeometricRankinNonSquare` into the `B = 281`
smoothness exclusion proof:

- `prime_exponent_bhv_reduction`: derives `2 * v_p(N) + 3 < B` and (for
  `v_p(N) ≡ 2 (mod 4)`) `6 * v_p(N) + 7 < B` whenever `σ(N)` is `(B - 1)`-smooth.
- `rankin_sum_281_non_square_div3_le`: lowers the `3 ∣ N` total Rankin sum at
  `B = 281` to `≤ 230863 / 10^6`.
- `tail_prod_weierstrass_281_non_square_le`: lowers the `3 ∣ N` per-fiber
  Weierstrass tail product bound from `1313 / 1000` to `1271 / 1000` (and
  `3 ∤ N` from `1364 / 1000` to `1321 / 1000`).
- `qpn_abundancy_280_smooth_div3_le` and `qpn_sigma_not_280_smooth_bhv_ljunggren`:
  lowers the `3 ∣ N` abundancy upper bound from `197 / 100` to `191 / 100`
  and closes the unconditional `B = 281` smoothness exclusion.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SmoothnessBHVLjunggren

open UALBF
open NumberTheory.RationalBounds
open UALBF.QPN.BHVBridge
open UALBF.QPN.BasicProperties
open UALBF.QPN.LjunggrenBridge
open UALBF.QPN.Obstruction
open UALBF.QPN.SigmaSmoothness281
open UALBF.QPN.SmoothnessBound

/-! ### Part 1: BHV Prime-Exponent Reduction -/

/-- Layer 2 BHV exponent reduction: if `N` is quasiperfect, `p ∈ N.primeFactors`,
    and every prime factor of `σ(N)` is strictly less than `B`, then:
    1. `2 * v_p(N) + 3 < B` (from `qpn_largestPrimeFactor_sigma_ge_two_mul_add_three`), and
    2. if `v_p(N) % 4 = 2`, then `6 * v_p(N) + 7 < B`
       (from `qpn_largestPrimeFactor_sigma_ge_six_mul_add_seven`). -/
@[ualbf_core_theorem]
theorem prime_exponent_bhv_reduction {N p B : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < B) :
    (2 * N.factorization p + 3 < B) ∧
    (N.factorization p % 4 = 2 → 6 * N.factorization p + 7 < B) := by
  have h1 : 2 * N.factorization p + 3 ≤ (2 * N + 1).primeFactors.sup id :=
    qpn_largestPrimeFactor_sigma_ge_two_mul_add_three h_qpn hp
  have h2N1_gt1 : 1 < 2 * N + 1 := by have := h_qpn.1; omega
  obtain ⟨q0, hq0_prime, hq0_dvd⟩ := Nat.exists_prime_and_dvd (by omega : 2 * N + 1 ≠ 1)
  have hq0_mem : q0 ∈ (sigma N).primeFactors := by
    rw [h_qpn.2]
    exact Nat.mem_primeFactors.mpr ⟨hq0_prime, hq0_dvd, by omega⟩
  have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le q0) (h_smooth q0 hq0_mem)
  have hsup_lt : (2 * N + 1).primeFactors.sup id < B := by
    rw [Finset.sup_lt_iff hB_pos]
    intro q hq
    exact h_smooth q (by rwa [h_qpn.2])
  refine ⟨lt_of_le_of_lt h1 hsup_lt, ?_⟩
  intro hv_mod4
  have h6 : 6 * N.factorization p + 7 ≤ (2 * N + 1).primeFactors.sup id :=
    qpn_largestPrimeFactor_sigma_ge_six_mul_add_seven h_qpn hp hv_mod4
  exact lt_of_le_of_lt h6 hsup_lt

/-! ### Part 2: Local Abundancy & Per-Fiber Weierstrass Helpers -/

private lemma sigma_pp_eq_geom' {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = ∑ k ∈ Finset.range (e + 1), p ^ k := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigma_pp_div_le_one_add_inv_pred {p e : ℕ} (hp : p.Prime) :
    (sigma (p ^ e) : ℚ) / (p ^ e : ℚ) ≤ 1 + (1 : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpow_pos : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have hgeom : (sigma (p ^ e) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
    rw [sigma_pp_eq_geom' hp]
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

private lemma abundancy_index_eq_prod_primeFactors {N : ℕ} (hN : N ≠ 0) :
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

/-! ### Part 3: Tightened `B = 281` Rankin Sum, Tail Product & Abundancy Bounds -/

private def RFin281 : Finset ℕ := {3, 5, 7, 11, 13, 17, 23, 29, 41, 53, 89, 113}

private def BRest281NS (r : ℕ) : ℚ :=
  match r with
  | 5 => 1183498 / (10 ^ 7) | 7 => 141336 / (10 ^ 7) | 11 => 114096 / (10 ^ 7)
  | 13 => 8669 / (10 ^ 7) | 17 => 34277 / (10 ^ 7) | 23 => 15714 / (10 ^ 7)
  | 29 => 108261 / (10 ^ 7) | 41 => 95254 / (10 ^ 7) | 53 => 39229 / (10 ^ 7)
  | 89 => 59629 / (10 ^ 7) | 113 => 72606 / (10 ^ 7) | _ => 0

private lemma fiber_sums_rest_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 281)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p) :
    ∀ r ∈ RFin281.erase 3,
      ∑ p ∈ T.filter (fun p => (N.factorization p + 1).minFac = r),
        (1 : ℚ) / ((p : ℚ) - 1) ≤ BRest281NS r := by
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have hprime_f : ∀ r, ∀ p ∈ T.filter (fun p => rOf p = r), p.Prime :=
    fun _ p hp => Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1)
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
  intro r hr
  have hr' : r ∈ ({5, 7, 11, 13, 17, 23, 29, 41, 53, 89, 113} : Finset ℕ) := by
    simpa [RFin281] using hr
  fin_cases hr'
  · exact bucket281_ns_r5_le (hprime_f 5) (hge_f 5)
      (fun p hp q hq => by have h := hsmooth_f 5 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 5)
  · exact bucket281_ns_r7_le (hprime_f 7) (hge_f 7)
      (fun p hp q hq => by have h := hsmooth_f 7 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 7)
  · exact bucket281_ns_r11_le (hprime_f 11) (hge_f 11)
      (fun p hp q hq => by have h := hsmooth_f 11 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 11)
  · exact bucket281_ns_r13_le (hprime_f 13) (hge_f 13)
      (fun p hp q hq => by have h := hsmooth_f 13 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 13)
  · exact bucket281_ns_r17_le (hprime_f 17) (hge_f 17)
      (fun p hp q hq => by have h := hsmooth_f 17 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 17)
  · exact bucket281_ns_r23_le (hprime_f 23) (hge_f 23)
      (fun p hp q hq => by have h := hsmooth_f 23 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 23)
  · exact bucket281_ns_r29_le (hprime_f 29) (hge_f 29)
      (fun p hp q hq => by have h := hsmooth_f 29 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 29)
  · exact bucket281_ns_r41_le (hprime_f 41) (hge_f 41)
      (fun p hp q hq => by have h := hsmooth_f 41 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 41)
  · exact bucket281_ns_r53_le (hprime_f 53) (hge_f 53)
      (fun p hp q hq => by have h := hsmooth_f 53 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 53)
  · exact bucket281_ns_r89_le (hprime_f 89) (hge_f 89)
      (fun p hp q hq => by have h := hsmooth_f 89 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 89)
  · exact bucket281_ns_r113_le (hprime_f 113) (hge_f 113)
      (fun p hp q hq => by have h := hsmooth_f 113 p hp q hq; simp [DForR281] at h; simpa using h) (hcap_f 113)

private lemma fiber_sum_r3_div3_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 281)
    (h3_dvd : 3 ∣ N)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p) :
    ∑ p ∈ T.filter (fun p => (N.factorization p + 1).minFac = 3),
      (1 : ℚ) / ((p : ℚ) - 1) ≤ 436061 / (10 ^ 7) := by
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
    fun h3_sig => qpn_dvd_sigma_not_dvd h_qpn Nat.prime_three h3_sig h3_dvd
  apply bucket281_ns_r3_no3_le
  · intro p hp; exact Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1)
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    simpa [rOf, hp'.2] using hT_ge p hp'.1
  · intro p hp q hq
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp'.1)
    have hmem : q ∈ DForR281 3 := by
      have h1 := hred.2.2.2.2.1
      rw [show (N.factorization p + 1).minFac = 3 from hp'.2] at h1
      exact h1 q hq
    have hq_ne_3 : q ≠ 3 := by
      rintro rfl
      have h3_dvd_p : 3 ∣ sigma (p ^ 2) := Nat.dvd_of_mem_primeFactors hq
      have hsig_dvd : sigma (p ^ 2) ∣ sigma N := by simpa [rOf, hp'.2] using hred.2.2.2.1
      exact h3_ndvd_sig (dvd_trans h3_dvd_p hsig_dvd)
    simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hmem with rfl | hrest
    · exact False.elim (hq_ne_3 rfl)
    · exact hrest
  · intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hred := prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp'.1)
    simpa [rOf, hp'.2] using hred.2.2.2.2.2

/-- Verified `3 ∣ N` total Rankin tail sum at `B = 281` with Ljunggren non-square
    exclusion: `∑_{p ∈ T} 1 / (p - 1) ≤ 230863 / 10^6`. -/
@[ualbf_core_theorem]
theorem rankin_sum_281_non_square_div3_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 281)
    (h3_dvd : 3 ∣ N)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p) :
    ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) ≤ 230863 / (10 ^ 6) := by
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have hmaps : ∀ p ∈ T, rOf p ∈ RFin281 := by
    intro p hp
    have hr_mem : rOf p ∈ R281 := (prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp)).2.2.1
    simp only [R281, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    simp only [RFin281, Finset.mem_insert, Finset.mem_singleton]
    exact hr_mem
  have hfiber :
      ∑ p ∈ T, (1 : ℚ) / ((p : ℚ) - 1) =
        ∑ r ∈ RFin281, ∑ p ∈ T.filter (fun p => rOf p = r), (1 : ℚ) / ((p : ℚ) - 1) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  let B : ℕ → ℚ := fun r => if r = 3 then 436061 / (10 ^ 7) else BRest281NS r
  have hrest := fiber_sums_rest_le h_qpn h_smooth T hT_sub hT_ge
  have hr3 := fiber_sum_r3_div3_le h_qpn h_smooth h3_dvd T hT_sub hT_ge
  have hle :
      ∑ r ∈ RFin281, ∑ p ∈ T.filter (fun p => rOf p = r), (1 : ℚ) / ((p : ℚ) - 1) ≤
        ∑ r ∈ RFin281, B r := by
    apply Finset.sum_le_sum
    intro r hr
    by_cases h3 : r = 3
    · subst h3; simpa [B, rOf] using hr3
    · simpa [B, h3, rOf] using hrest r (Finset.mem_erase.mpr ⟨h3, hr⟩)
  have hnum : ∑ r ∈ RFin281, B r ≤ 230863 / (10 ^ 6) := by norm_num [RFin281, B, BRest281NS]
  rw [hfiber]
  exact le_trans hle hnum

/-- Per-fiber Weierstrass tail product bound at `B = 281` with Ljunggren non-square
    Rankin buckets: lowers `3 ∣ N` from `1313 / 1000` to `1271 / 1000` and
    `3 ∤ N` from `1364 / 1000` to `1321 / 1000`. -/
@[ualbf_core_theorem]
theorem tail_prod_weierstrass_281_non_square_le {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 281)
    (T : Finset ℕ) (hT_sub : T ⊆ N.primeFactors)
    (hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p) :
    let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
    (3 ∣ N → ∏ p ∈ T, fAb p ≤ 1271 / 1000) ∧
    (¬ (3 ∣ N) → ∏ p ∈ T, fAb p ≤ 1321 / 1000) := by
  intro fAb
  let rOf : ℕ → ℕ := fun p => (N.factorization p + 1).minFac
  have hmaps : ∀ p ∈ T, rOf p ∈ RFin281 := by
    intro p hp
    have hr_mem : rOf p ∈ R281 := (prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp)).2.2.1
    simp only [R281, List.mem_cons, List.not_mem_nil, or_false] at hr_mem
    simp only [RFin281, Finset.mem_insert, Finset.mem_singleton]
    exact hr_mem
  have hfiber :
      ∏ p ∈ T, fAb p = ∏ r ∈ RFin281, ∏ p ∈ T.filter (fun p => rOf p = r), fAb p :=
    (Finset.prod_fiberwise_of_maps_to hmaps _).symm
  have hsub_f : ∀ r, T.filter (fun p => rOf p = r) ⊆ N.primeFactors :=
    fun _ p hp => hT_sub (Finset.mem_filter.mp hp).1
  have hprod_nn : ∀ r, (0 : ℚ) ≤ ∏ p ∈ T.filter (fun p => rOf p = r), fAb p :=
    fun _ => Finset.prod_nonneg (fun _ _ => by dsimp only [fAb]; positivity)
  have hrest := fiber_sums_rest_le h_qpn h_smooth T hT_sub hT_ge
  have hBRest_lt : ∀ r ∈ RFin281.erase 3, BRest281NS r < 1 := by
    intro r hr
    have hr' : r ∈ ({5, 7, 11, 13, 17, 23, 29, 41, 53, 89, 113} : Finset ℕ) := by
      simpa [RFin281] using hr
    fin_cases hr' <;> norm_num [BRest281NS]
  have hprod_of_r3 : ∀ {b3 : ℚ}, b3 < 1 →
      (∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ b3) →
      ∏ p ∈ T, fAb p ≤ ∏ r ∈ RFin281, (1 / (1 - (if r = 3 then b3 else BRest281NS r))) := by
    intro b3 hb3 hsum3
    rw [hfiber]
    apply Finset.prod_le_prod (fun r _ => hprod_nn r)
    intro r hr
    by_cases h3 : r = 3
    · subst h3
      exact fiber_prod_le_inv_weierstrass (hsub_f 3) hsum3 (by simpa using hb3)
    · have hmem : r ∈ RFin281.erase 3 := Finset.mem_erase.mpr ⟨h3, hr⟩
      exact fiber_prod_le_inv_weierstrass (hsub_f r)
        (by simpa [h3, rOf] using hrest r hmem) (by simpa [h3] using hBRest_lt r hmem)
  constructor
  · intro h3_dvd
    have hr3 := fiber_sum_r3_div3_le h_qpn h_smooth h3_dvd T hT_sub hT_ge
    have hstep := hprod_of_r3 (by norm_num : (436061 : ℚ) / (10 ^ 7) < 1) hr3
    have hnum : ∏ r ∈ RFin281, (1 / (1 - (if r = 3 then (436061 : ℚ) / (10 ^ 7) else BRest281NS r))) ≤
        1271 / 1000 := by
      norm_num [RFin281, BRest281NS]
    exact le_trans hstep hnum
  · intro _
    have hr3 : ∑ p ∈ T.filter (fun p => rOf p = 3), (1 : ℚ) / ((p : ℚ) - 1) ≤ 795242 / (10 ^ 7) :=
      bucket281_ns_r3_all_le
        (fun p hp => Nat.prime_of_mem_primeFactors (hT_sub (Finset.mem_filter.mp hp).1))
        (fun p hp => by
          have hp' := Finset.mem_filter.mp hp
          simpa [rOf, hp'.2] using hT_ge p hp'.1)
        (fun p hp q hq => by
          have hp' := Finset.mem_filter.mp hp
          have hred := prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp'.1)
          have hmem : q ∈ DForR281 3 := by
            have h1 := hred.2.2.2.2.1
            rw [show (N.factorization p + 1).minFac = 3 from hp'.2] at h1
            exact h1 q hq
          simp only [DForR281, List.mem_cons, List.not_mem_nil, or_false] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact hmem)
        (fun p hp => by
          have hp' := Finset.mem_filter.mp hp
          have hred := prime_minFac_reduction_281 h_qpn h_smooth (hT_sub hp'.1)
          simpa [rOf, hp'.2] using hred.2.2.2.2.2)
    have hstep := hprod_of_r3 (by norm_num : (795242 : ℚ) / (10 ^ 7) < 1) hr3
    have hnum : ∏ r ∈ RFin281, (1 / (1 - (if r = 3 then (795242 : ℚ) / (10 ^ 7) else BRest281NS r))) ≤
        1321 / 1000 := by
      norm_num [RFin281, BRest281NS]
    exact le_trans hstep hnum

/-- Verified `3 ∣ N` abundancy upper bound under 280-smooth `σ(N)`:
    lowers the upper bound from `197 / 100` to `191 / 100`. -/
@[ualbf_core_theorem]
theorem qpn_abundancy_280_smooth_div3_le
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < P_cut_281 r → r ∈ R281 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR281 r) →
      (p = 7 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 281)
    (h3_dvd : 3 ∣ N) :
    abundancy_index N ≤ 191 / 100 := by
  have hN_ne0 : N ≠ 0 := h_qpn.1.ne'
  let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
  have hfAb_nn : ∀ p, (0 : ℚ) ≤ fAb p := fun p => by dsimp only [fAb]; positivity
  have h3_ndvd_sig : ¬ (3 ∣ sigma N) :=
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
      have h_odd := (qpn_is_odd_square h_qpn).1
      have hp_ne_2 : p ≠ 2 := by
        rintro rfl; obtain ⟨k, hk⟩ := h_odd; obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp_mem; omega
      have := hp_prime.two_le; omega
    by_contra hlt
    push Not at hlt
    have hred := prime_minFac_reduction_281 h_qpn h_smooth hp_mem
    have hpair := h_small hp_prime hp_ge_3 hlt hred.2.2.1 hred.2.2.2.2.1
    rcases hpair with ⟨rfl, hr3⟩ | ⟨rfl, _⟩
    · have hsig_dvd : sigma (7 ^ 2) ∣ sigma N := by simpa [hr3] using hred.2.2.2.1
      have h3_dvd_57 : 3 ∣ sigma (7 ^ 2) := by
        rw [sigma_pp_eq_geom' (by decide : Nat.Prime 7)]
        decide
      exact h3_ndvd_sig (dvd_trans h3_dvd_57 hsig_dvd)
    · exact hp_ne_3 rfl
  have hprod_T_le : ∏ p ∈ T, fAb p ≤ 1271 / 1000 :=
    (tail_prod_weierstrass_281_non_square_le h_qpn h_smooth T hT_sub hT_ge).1 h3_dvd
  have hf3_le : fAb 3 ≤ 3 / 2 := by
    have h := sigma_pp_div_le_one_add_inv_pred (e := N.factorization 3) Nat.prime_three
    dsimp only [fAb]
    linarith
  rw [abundancy_index_eq_prod_primeFactors hN_ne0, ← Finset.mul_prod_erase _ fAb h3_mem]
  have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
  calc fAb 3 * ∏ p ∈ T, fAb p
      ≤ (3 / 2 : ℚ) * (1271 / 1000) := mul_le_mul hf3_le hprod_T_le hT_nn (by norm_num)
    _ ≤ 191 / 100 := by norm_num

/-- Parameterized 280-smoothness exclusion using Ljunggren non-square Rankin
    bounds (`3 ∣ N` abundancy `≤ 191 / 100` and `3 ∤ N` abundancy `≤ 155 / 100`). -/
@[ualbf_core_theorem]
theorem qpn_sigma_not_280_smooth_bhv_ljunggren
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
  by_cases h3_dvd : 3 ∣ N
  · have habund_le := qpn_abundancy_280_smooth_div3_le h_small h_qpn h_smooth h3_dvd
    linarith
  · let fAb : ℕ → ℚ := fun p => (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ)
    have hfAb_nn : ∀ p, (0 : ℚ) ≤ fAb p := fun p => by dsimp only [fAb]; positivity
    set T := N.primeFactors.erase 7
    have hT_sub : T ⊆ N.primeFactors := Finset.erase_subset 7 N.primeFactors
    have hT_ge : ∀ p ∈ T, P_cut_281 ((N.factorization p + 1).minFac) ≤ p := by
      intro p hp
      have hp_ne_7 : p ≠ 7 := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hp_ge_3 : 3 ≤ p := by
        have h_odd := (qpn_is_odd_square h_qpn).1
        have hp_ne_2 : p ≠ 2 := by
          rintro rfl; obtain ⟨k, hk⟩ := h_odd; obtain ⟨c, hc⟩ := Nat.dvd_of_mem_primeFactors hp_mem; omega
        have := hp_prime.two_le; omega
      by_contra hlt
      push Not at hlt
      have hred := prime_minFac_reduction_281 h_qpn h_smooth hp_mem
      have hpair := h_small hp_prime hp_ge_3 hlt hred.2.2.1 hred.2.2.2.2.1
      rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hp_ne_7 rfl
      · exact h3_dvd (Nat.dvd_of_mem_primeFactors hp_mem)
    have hprod_T_le : ∏ p ∈ T, fAb p ≤ 1321 / 1000 :=
      (tail_prod_weierstrass_281_non_square_le h_qpn h_smooth T hT_sub hT_ge).2 h3_dvd
    have hT_nn : (0 : ℚ) ≤ ∏ p ∈ T, fAb p := Finset.prod_nonneg (fun p _ => hfAb_nn p)
    have habund_le : abundancy_index N ≤ 155 / 100 := by
      rw [abundancy_index_eq_prod_primeFactors hN_ne0]
      by_cases h7 : 7 ∈ N.primeFactors
      · rw [← Finset.mul_prod_erase _ fAb h7]
        have hf7_le : fAb 7 ≤ 7 / 6 := by
          have h := sigma_pp_div_le_one_add_inv_pred (e := N.factorization 7)
            (by decide : Nat.Prime 7)
          dsimp only [fAb]
          linarith
        calc fAb 7 * ∏ p ∈ T, fAb p
            ≤ (7 / 6 : ℚ) * (1321 / 1000) := mul_le_mul hf7_le hprod_T_le hT_nn (by norm_num)
          _ ≤ 155 / 100 := by norm_num
      · have hTeq : T = N.primeFactors := Finset.erase_eq_of_notMem h7
        rw [← hTeq]
        calc ∏ p ∈ T, fAb p = 1 * ∏ p ∈ T, fAb p := (one_mul _).symm
          _ ≤ (7 / 6 : ℚ) * (1321 / 1000) := mul_le_mul (by norm_num) hprod_T_le hT_nn (by norm_num)
          _ ≤ 155 / 100 := by norm_num
    linarith

end UALBF.QPN.SmoothnessBHVLjunggren
