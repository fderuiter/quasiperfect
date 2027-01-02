import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.DivisorSum
import NumberTheory.Ljunggren.OddExponent
import NumberTheory.QAdicConservation
import NumberTheory.RationalBounds.GeometricRankinChi8
import NumberTheory.RationalBounds.GeometricRankinGen
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.SigmaSmoothness367Core
import Quasiperfect.SmoothnessBHVLjunggren331Reduction
import Quasiperfect.SmoothnessBHVLjunggren367Reduction

/-!
# `χ_8` Rankin Filter & Exact Exception Valuations (`v_3 = 4`, `v_17 = 2`) for `B = 367`

Proves:
- `chi8` and `sigma_pp_chi8_prod_eq_one`: pure-kernel `χ_8` character filter
  (`σ(p^(r - 1)) ≡ 1 (mod 8)`) on `r ≡ 1 (mod 4)` smooth divisor sums.
- `rankin_bucket_sum_le_non_square_chi8`: Layer 2 `χ_8`-filtered non-square Rankin bound.
- `rankin_bucket_sum_eq_zero_of_singleton_mod8_3`: exact collapse to `0` for `r = 53, 173`.
- `qpn_val_three_eq_four_of_366_smooth` (`121 / 81` via `Φ_25(3) = 8951 * 391151`).
- `qpn_val_seventeen_eq_two_of_366_smooth` (`307 / 289` via `Φ_9(17) = 19 * 1270657`).

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SmoothnessBHVLjunggren

open UALBF
open NumberTheory.Ljunggren
open NumberTheory.RationalBounds
open UALBF.Pure.DivisorSum
open UALBF.QPN.BasicProperties
open UALBF.QPN.SigmaSmoothness281

/-! ### `χ_8` Character Filter on `r ≡ 1 (mod 4)` Non-Square Rankin Sums -/

/-- Multiplicative `{±1}` character `χ_8` on primes `q ≡ 1 or 3 (mod 8)`:
    `chi8 q = 1` if `q % 8 = 1`, and `-1` otherwise (`q % 8 = 3`). -/
def chi8 (q : ℕ) : ℚ := if q % 8 = 1 then 1 else -1

private lemma sigma_pp_mod_8_of_r_mod_4_eq_1 {p r : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1)
    (hr : r % 4 = 1) :
    sigma (p ^ (r - 1)) % 8 = 1 ∨ sigma (p ^ (r - 1)) % 8 = 5 := by
  rw [sigma_pp_eq_geom hp]
  have hr_eq : r = 4 * (r / 4) + 1 := by omega
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r), hr_eq]
  generalize r / 4 = k
  induction k with
  | zero => simp
  | succ k ih =>
    have h4 : 4 * (k + 1) + 1 = (4 * k + 1) + 4 := by ring
    rw [h4, Finset.sum_range_add]
    have hblock :
        (∑ x ∈ Finset.range 4, p ^ (4 * k + 1 + x)) % 8 = 0 ∨
        (∑ x ∈ Finset.range 4, p ^ (4 * k + 1 + x)) % 8 = 4 := by
      have hsum4 : ∑ x ∈ Finset.range 4, p ^ (4 * k + 1 + x) =
          p ^ (4 * k + 1) * (1 + p + p ^ 2 + p ^ 3) := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        ring
      rw [hsum4, Nat.mul_mod]
      have h123 : (1 + p + p ^ 2 + p ^ 3) % 8 = 0 ∨ (1 + p + p ^ 2 + p ^ 3) % 8 = 4 := by
        have hfact : 1 + p + p ^ 2 + p ^ 3 = (1 + p) * (1 + p * p) := by ring
        rw [hfact, Nat.mul_mod]
        have hpm : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases hpm with h | h | h | h <;>
          (have h1 : (1 + p) % 8 = (1 + p % 8) % 8 := by omega
           have h2 : (1 + p * p) % 8 = (1 + (p % 8) * (p % 8)) % 8 := by
             rw [Nat.add_mod, Nat.mul_mod, h]
           rw [h1, h2, h]; decide)
      rcases h123 with h0 | h4'
      · left; rw [h0, mul_zero, Nat.zero_mod]
      · rw [h4']
        have hp_pow_odd : p ^ (4 * k + 1) % 2 = 1 := by
          rw [Nat.pow_mod, hp_odd]; norm_num
        omega
    omega

private lemma prod_mod_8_and_chi8 (D : Finset ℕ) (f : ℕ → ℕ)
    (hD : ∀ q ∈ D, q % 8 = 1 ∨ q % 8 = 3) :
    ((∏ q ∈ D, q ^ f q) % 8 = 1 ∧ ∏ q ∈ D, (chi8 q) ^ f q = 1) ∨
    ((∏ q ∈ D, q ^ f q) % 8 = 3 ∧ ∏ q ∈ D, (chi8 q) ^ f q = -1) := by
  induction D using Finset.induction with
  | empty => left; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_mod := hD a (Finset.mem_insert_self a s)
    have hs_ih := ih (fun q hq => hD q (Finset.mem_insert_of_mem hq))
    have ha_pow :
        (a ^ f a % 8 = 1 ∧ (chi8 a) ^ f a = 1) ∨
        (a ^ f a % 8 = 3 ∧ (chi8 a) ^ f a = -1) := by
      rcases ha_mod with h1 | h3
      · left
        refine ⟨?_, ?_⟩
        · rw [Nat.pow_mod, h1]; norm_num
        · simp [chi8, h1]
      · have hchi : chi8 a = -1 := by simp [chi8, h3]
        rw [hchi]
        have hpow_mod : a ^ f a % 8 = 3 ^ f a % 8 := by rw [Nat.pow_mod, h3]
        rw [hpow_mod]
        have h3pow : ∀ n : ℕ, (3 ^ n % 8 = 1 ∧ ((-1 : ℚ) ^ n = 1)) ∨
            (3 ^ n % 8 = 3 ∧ ((-1 : ℚ) ^ n = -1)) := by
          intro n
          induction n with
          | zero => left; simp
          | succ n ihn =>
            rw [pow_succ, pow_succ]
            rcases ihn with ⟨hm, hc⟩ | ⟨hm, hc⟩
            · right; refine ⟨by omega, by rw [hc]; ring⟩
            · left; refine ⟨by omega, by rw [hc]; ring⟩
        exact h3pow (f a)
    rcases ha_pow with ⟨hm1, hc1⟩ | ⟨hm1, hc1⟩ <;> rcases hs_ih with ⟨hm2, hc2⟩ | ⟨hm2, hc2⟩
    · left; refine ⟨by rw [Nat.mul_mod, hm1, hm2], by rw [hc1, hc2]; ring⟩
    · right; refine ⟨by rw [Nat.mul_mod, hm1, hm2], by rw [hc1, hc2]; ring⟩
    · right; refine ⟨by rw [Nat.mul_mod, hm1, hm2], by rw [hc1, hc2]; ring⟩
    · left; refine ⟨by rw [Nat.mul_mod, hm1, hm2], by rw [hc1, hc2]; ring⟩

/-- Pure-kernel `χ_8` character filter on `σ(p^(r - 1))` for `r ≡ 1 (mod 4)`:
    for any odd prime `p`, `r ≡ 1 (mod 4)`, and `D`-smooth `σ(p^(r - 1))` with
    all `q ∈ D` satisfying `q ≡ 1 or 3 (mod 8)`, we have
    `∏ q ∈ D, (chi8 q) ^ (v_q(σ(p^(r - 1)))) = 1`. -/
@[ualbf_core_theorem]
theorem sigma_pp_chi8_prod_eq_one {p r : ℕ} {D : Finset ℕ}
    (hp : p.Prime) (hp_ge : 3 ≤ p) (hr_mod4 : r % 4 = 1)
    (hD_mod8 : ∀ q ∈ D, q % 8 = 1 ∨ q % 8 = 3)
    (hs_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ D) :
    ∏ q ∈ D, (chi8 q) ^ ((sigma (p ^ (r - 1))).factorization q) = 1 := by
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hne2
    omega
  have h15 := sigma_pp_mod_8_of_r_mod_4_eq_1 hp hp_odd hr_mod4
  have hsig_eq : sigma (p ^ (r - 1)) = ∏ q ∈ D, q ^ ((sigma (p ^ (r - 1))).factorization q) :=
    sigma_pp_eq_prod_of_smooth hp hs_smooth
  have h13 := prod_mod_8_and_chi8 D (fun q => (sigma (p ^ (r - 1))).factorization q) hD_mod8
  rw [← hsig_eq] at h13
  rcases h13 with ⟨_, hchi1⟩ | ⟨hm3, _⟩
  · exact hchi1
  · omega

/-- Layer 2 `χ_8`-filtered non-square Rankin bucket sum bound for `r ≡ 1 (mod 4)`. -/
@[ualbf_core_theorem]
theorem rankin_bucket_sum_le_non_square_chi8 {r a b P_cut C_num C_den : ℕ} {D S : Finset ℕ}
    {ρ : ℕ → ℚ}
    (ha : 1 ≤ a) (hab : a < b) (hP_ge : 5 ≤ P_cut) (hr_mod4 : r % 4 = 1) (hr : 3 ≤ r)
    (hC_num : 0 < C_num) (hC_den : 0 < C_den)
    (hC_spec : C_den ^ b * (P_cut + 1) ^ a ≤ C_num ^ b * (P_cut - 1) ^ b)
    (hD_mod8 : ∀ q ∈ D, q % 8 = 1 ∨ q % 8 = 3)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_ge : ∀ p ∈ S, P_cut ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ D)
    (hS_cap : ∀ p ∈ S, (sigma (p ^ (r - 1))).factorization r ≤ 1)
    (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1)
    (hρ_spec : ∀ q ∈ D, (1 : ℚ) ≤ (q : ℚ) ^ a * (ρ q) ^ (b * (r - 1))) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤
      ((C_num : ℚ) / (C_den : ℚ)) *
        ((1 / 2 : ℚ) *
          ((∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q))) +
           (∏ q ∈ D, (if q = r then 1 + chi8 q * ρ q else 1 / (1 - chi8 q * ρ q)))) -
          (∏ q ∈ D, (if q = r then 1 else 1 / (1 - (ρ q) ^ 2)))) := by
  let e : ℕ → ℕ → ℕ := fun p q => (sigma (p ^ (r - 1))).factorization q
  have hterm : ∀ p ∈ S,
      (1 : ℚ) / ((p : ℚ) - 1) ≤ ((C_num : ℚ) / (C_den : ℚ)) * ∏ q ∈ D, (ρ q) ^ (e p q) := by
    intro p hp
    have hp_prime := hS_prime p hp
    have hp_ge := hS_ge p hp
    have hsig_pos : 0 < sigma (p ^ (r - 1)) := by
      rw [sigma_pp_eq_geom hp_prime]
      exact Finset.sum_pos (fun k _ => pow_pos hp_prime.pos k)
        ⟨0, Finset.mem_range.mpr (by omega)⟩
    have hsig_lt : sigma (p ^ (r - 1)) < (p + 1) ^ (r - 1) := by
      rw [sigma_pp_eq_geom hp_prime]
      exact geom_sum_succ_lt_succ_pow hp_prime.one_lt.le (by omega)
    have hsig_eq : sigma (p ^ (r - 1)) = ∏ q ∈ D, q ^ (e p q) :=
      sigma_pp_eq_prod_of_smooth hp_prime (hS_smooth p hp)
    exact inv_pred_le_rankin_prod_gen ha hab (by omega) hp_ge hr hC_num hC_den hC_spec
      hsig_pos hsig_lt hsig_eq hρ0 hρ_spec
  have he_inj : ∀ p₁ ∈ S, ∀ p₂ ∈ S, (∀ q ∈ D, e p₁ q = e p₂ q) → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hEq
    dsimp only [e] at hEq
    have hs1 := sigma_pp_eq_prod_of_smooth (hS_prime p₁ hp₁) (hS_smooth p₁ hp₁)
    have hs2 := sigma_pp_eq_prod_of_smooth (hS_prime p₂ hp₂) (hS_smooth p₂ hp₂)
    have hsig_eq : sigma (p₁ ^ (r - 1)) = sigma (p₂ ^ (r - 1)) := by
      rw [hs1, hs2]
      exact Finset.prod_congr rfl (fun q hq => by rw [hEq q hq])
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hsig_eq (ne_of_lt (sigma_pp_strictMono (hS_prime p₁ hp₁) (hS_prime p₂ hp₂) hr hlt))
    · exact absurd hsig_eq (ne_of_gt (sigma_pp_strictMono (hS_prime p₂ hp₂) (hS_prime p₁ hp₁) hr hgt))
  have he_odd : ∀ p ∈ S, ∃ q ∈ D, e p q % 2 = 1 := by
    intro p hp
    have hp_prime := hS_prime p hp
    have hp_ge := hS_ge p hp
    have hs_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by
      rw [sigma_pp_eq_geom hp_prime]
      exact (Finset.sum_pos (fun k _ => pow_pos hp_prime.pos k)
        ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩).ne'
    have hr_even : r - 1 = 2 * ((r - 1) / 2) := by omega
    have hnsq : ¬ IsSquare (sigma (p ^ (r - 1))) := by
      rw [hr_even, ljunggren_sigma_prime_pow_isSquare_iff hp_prime (by omega)]
      rintro ⟨hp3, _⟩; omega
    by_contra hall
    push Not at hall
    have hsq : IsSquare (sigma (p ^ (r - 1))) := by
      refine ⟨∏ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ^ (e p q / 2), ?_⟩
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs_ne0, Finsupp.prod, Nat.support_factorization]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hmod : e p q % 2 ≠ 1 := hall q (hS_smooth p hp q hq)
      have heq : e p q / 2 + e p q / 2 = e p q := by omega
      rw [← pow_add, heq]
    exact hnsq hsq
  have hχ : ∀ q ∈ D, chi8 q = 1 ∨ chi8 q = -1 := by
    intro q _; unfold chi8; split_ifs <;> [left; right] <;> rfl
  have he_chi : ∀ p ∈ S, ∏ q ∈ D, (chi8 q) ^ (e p q) = 1 := by
    intro p hp
    have hp_ge := hS_ge p hp
    exact sigma_pp_chi8_prod_eq_one (hS_prime p hp) (by omega) hr_mod4 hD_mod8 (hS_smooth p hp)
  have hgeom := sum_prod_pow_le_prod_geom_cap_one_chi8_non_all_even_of_injOn
    D r S e he_inj hS_cap he_odd chi8 hχ he_chi ρ hρ0 hρ1
  calc ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1)
      ≤ ∑ p ∈ S, (((C_num : ℚ) / (C_den : ℚ)) * ∏ q ∈ D, (ρ q) ^ (e p q)) := Finset.sum_le_sum hterm
    _ = ((C_num : ℚ) / (C_den : ℚ)) * ∑ p ∈ S, ∏ q ∈ D, (ρ q) ^ (e p q) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((C_num : ℚ) / (C_den : ℚ)) * _ := mul_le_mul_of_nonneg_left hgeom (by positivity)

/-- Collapse to `0` when `r ≡ 1 (mod 4)` and `D = {q₀}` with `q₀ ≡ 3 (mod 8)` (used for
    `r = 53` with `D = {107}` and `r = 173` with `D = {347}`): `χ_8` forces `v_{q₀}` even
    while Ljunggren forces `v_{q₀}` odd, so `S = ∅`. -/
@[ualbf_core_theorem]
theorem rankin_bucket_sum_eq_zero_of_singleton_mod8_3 {r q₀ : ℕ} {S : Finset ℕ}
    (hr_mod4 : r % 4 = 1) (hr : 3 ≤ r) (hq₀ : q₀ % 8 = 3)
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 5 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ ({q₀} : Finset ℕ)) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 0 := by
  have hS_empty : S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hp_prime := hS_prime p hp
    have hp_ge := hS_ge p hp
    have hchi := sigma_pp_chi8_prod_eq_one (D := {q₀}) hp_prime (by omega) hr_mod4
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact Or.inr hq₀) (hS_smooth p hp)
    rw [Finset.prod_singleton] at hchi
    have hchi_q : chi8 q₀ = -1 := by simp [chi8, hq₀]
    rw [hchi_q] at hchi
    set k := (sigma (p ^ (r - 1))).factorization q₀
    have heven : k % 2 = 0 := by
      by_contra hodd
      have h1 : ((-1 : ℚ) ^ k) = -1 := Odd.neg_one_pow ⟨k / 2, by omega⟩
      rw [h1] at hchi
      norm_num at hchi
    have hsq : IsSquare (sigma (p ^ (r - 1))) := by
      refine ⟨q₀ ^ (k / 2), ?_⟩
      have hprod := sigma_pp_eq_prod_of_smooth (D := {q₀}) hp_prime (hS_smooth p hp)
      rw [Finset.prod_singleton] at hprod
      rw [← pow_add, show k / 2 + k / 2 = k from by omega]
      exact hprod
    have hr_even : r - 1 = 2 * ((r - 1) / 2) := by omega
    rw [hr_even, ljunggren_sigma_prime_pow_isSquare_iff hp_prime (by omega)] at hsq
    omega
  rw [hS_empty]
  simp

/-! ### Exact Exception Valuations `v_3(N) = 4` and `v_17(N) = 2` Under 366-Smooth `σ(N)` -/

/-- Under 366-smooth `σ(N)` and the small-prime classification `h_small`, `3 ∣ N` forces
    `v_3(N) = 4` (via `Φ_25(3) = 8951 * 391151`), giving exact local abundancy `121 / 81`. -/
@[ualbf_core_theorem]
theorem qpn_val_three_eq_four_of_366_smooth
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < P_cut_367 r → r ∈ R367 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) →
      (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 31 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 367)
    (h3_dvd : 3 ∣ N) :
    N.factorization 3 = 4 := by
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, h_qpn.1.ne'⟩
  have he_ge2 : 2 ≤ N.factorization 3 := qpn_factorization_ge_two h_qpn h3_mem
  have hall_r5 : ∀ r ∈ (N.factorization 3 + 1).primeFactors, r = 5 := by
    intro r hr
    have hr_prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd := Nat.dvd_of_mem_primeFactors hr
    have hred := prime_dvd_succ_reduction_367 h_qpn h_smooth h3_mem hr_prime hr_dvd
    have h3_lt : 3 < P_cut_367 r := by
      have hdec : ∀ x ∈ R367, 3 < P_cut_367 x := by decide
      exact hdec r hred.2.1
    have hpair := h_small Nat.prime_three (le_refl 3) h3_lt hred.2.1 hred.2.2.2.1
    rcases hpair with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hr5⟩ <;> [omega; omega; omega; exact hr5]
  have h5_dvd : 5 ∣ N.factorization 3 + 1 := by
    have hmin_prime : (N.factorization 3 + 1).minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_dvd : (N.factorization 3 + 1).minFac ∣ N.factorization 3 + 1 := Nat.minFac_dvd _
    have hmin_eq : (N.factorization 3 + 1).minFac = 5 :=
      hall_r5 _ (Nat.mem_primeFactors.mpr ⟨hmin_prime, hmin_dvd, by omega⟩)
    rwa [← hmin_eq]
  have h25_ndvd : ¬ (25 ∣ N.factorization 3 + 1) := by
    intro h25
    have hsig24_dvd_e : sigma (3 ^ 24) ∣ sigma (3 ^ N.factorization 3) := by
      have h := sigma_pp_dvd_sigma_pp_of_dvd Nat.prime_three (a := 25) (b := N.factorization 3 + 1)
        (by decide) (by omega) h25
      rwa [Nat.add_sub_cancel] at h
    have hsig_e_dvd_N : sigma (3 ^ N.factorization 3) ∣ sigma N := by
      rw [NumberTheory.QAdicConservation.sigma_eq_prod_primeFactors h_qpn.1.ne']
      exact Finset.dvd_prod_of_mem _ h3_mem
    have h8951_dvd : 8951 ∣ sigma (3 ^ 24) := by
      rw [sigma_pp_eq_geom_331 Nat.prime_three]; decide
    have h8951_prime : Nat.Prime 8951 := by norm_num
    have hsig_ne0 : sigma N ≠ 0 := by rw [h_qpn.2]; omega
    have h8951_mem : 8951 ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨h8951_prime, dvd_trans h8951_dvd (dvd_trans hsig24_dvd_e hsig_e_dvd_N), hsig_ne0⟩
    have hlt := h_smooth 8951 h8951_mem
    omega
  have hsucc_eq : N.factorization 3 + 1 = 5 := by
    have hprod := (Nat.prod_factorization_pow_eq_self (by omega : N.factorization 3 + 1 ≠ 0)).symm
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    have hpf_eq : (N.factorization 3 + 1).primeFactors = {5} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · exact hall_r5 r
      · rintro rfl; exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5_dvd, by omega⟩
    rw [hpf_eq, Finset.prod_singleton] at hprod
    have hv_ge1 : 1 ≤ (N.factorization 3 + 1).factorization 5 :=
      Nat.Prime.factorization_pos_of_dvd (by norm_num) (by omega) h5_dvd
    have hv_lt2 : (N.factorization 3 + 1).factorization 5 < 2 := by
      by_contra hge2
      push Not at hge2
      have h52 : 5 ^ 2 ∣ N.factorization 3 + 1 :=
        dvd_trans (Nat.pow_dvd_pow 5 hge2) (Nat.ordProj_dvd _ 5)
      exact h25_ndvd h52
    have hv_eq1 : (N.factorization 3 + 1).factorization 5 = 1 := by omega
    rw [hv_eq1, pow_one] at hprod
    exact hprod
  omega

set_option maxRecDepth 2000 in
private lemma no_small_dvd_1270657 : ∀ d < 367, 2 ≤ d → ¬ (d ∣ 1270657) := by decide

/-- Under 366-smooth `σ(N)` and the small-prime classification `h_small`, `17 ∣ N` forces
    `v_17(N) = 2` (via `Φ_9(17) = 19 * 1270657`), giving exact local abundancy `307 / 289`. -/
@[ualbf_core_theorem]
theorem qpn_val_seventeen_eq_two_of_366_smooth
    (h_small : ∀ {p r : ℕ}, p.Prime → 3 ≤ p → p < P_cut_367 r → r ∈ R367 →
      (∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ DForR367 r) →
      (p = 7 ∧ r = 3) ∨ (p = 17 ∧ r = 3) ∨ (p = 31 ∧ r = 3) ∨ (p = 3 ∧ r = 5))
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_smooth : ∀ q ∈ (sigma N).primeFactors, q < 367)
    (h17_dvd : 17 ∣ N) :
    N.factorization 17 = 2 := by
  have h17_prime : Nat.Prime 17 := by norm_num
  have h17_mem : 17 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨h17_prime, h17_dvd, h_qpn.1.ne'⟩
  have he_ge2 : 2 ≤ N.factorization 17 := qpn_factorization_ge_two h_qpn h17_mem
  have hall_r3 : ∀ r ∈ (N.factorization 17 + 1).primeFactors, r = 3 := by
    intro r hr
    have hr_prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd := Nat.dvd_of_mem_primeFactors hr
    have hred := prime_dvd_succ_reduction_367 h_qpn h_smooth h17_mem hr_prime hr_dvd
    have h17_lt : 17 < P_cut_367 r := by
      have hdec : ∀ x ∈ R367, 17 < P_cut_367 x := by decide
      exact hdec r hred.2.1
    have hpair := h_small h17_prime (by decide) h17_lt hred.2.1 hred.2.2.2.1
    rcases hpair with ⟨h, _⟩ | ⟨_, hr3⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> [omega; exact hr3; omega; omega]
  have h3_dvd : 3 ∣ N.factorization 17 + 1 := by
    have hmin_prime : (N.factorization 17 + 1).minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_dvd : (N.factorization 17 + 1).minFac ∣ N.factorization 17 + 1 := Nat.minFac_dvd _
    have hmin_eq : (N.factorization 17 + 1).minFac = 3 :=
      hall_r3 _ (Nat.mem_primeFactors.mpr ⟨hmin_prime, hmin_dvd, by omega⟩)
    rwa [← hmin_eq]
  have h9_ndvd : ¬ (9 ∣ N.factorization 17 + 1) := by
    intro h9
    have hsig8_dvd_e : sigma (17 ^ 8) ∣ sigma (17 ^ N.factorization 17) := by
      have h := sigma_pp_dvd_sigma_pp_of_dvd h17_prime (a := 9) (b := N.factorization 17 + 1)
        (by decide) (by omega) h9
      rwa [Nat.add_sub_cancel] at h
    have hsig_e_dvd_N : sigma (17 ^ N.factorization 17) ∣ sigma N := by
      rw [NumberTheory.QAdicConservation.sigma_eq_prod_primeFactors h_qpn.1.ne']
      exact Finset.dvd_prod_of_mem _ h17_mem
    have hbig_dvd : 1270657 ∣ sigma (17 ^ 8) := by
      rw [sigma_pp_eq_geom_331 h17_prime]; decide
    set q := (1270657 : ℕ).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by decide)
    have hq_dvd : q ∣ 1270657 := Nat.minFac_dvd 1270657
    have hsig_ne0 : sigma N ≠ 0 := by rw [h_qpn.2]; omega
    have hq_mem : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, dvd_trans hq_dvd (dvd_trans hbig_dvd (dvd_trans hsig8_dvd_e hsig_e_dvd_N)), hsig_ne0⟩
    exact no_small_dvd_1270657 q (h_smooth q hq_mem) hq_prime.two_le hq_dvd
  have hsucc_eq : N.factorization 17 + 1 = 3 := by
    have hprod := (Nat.prod_factorization_pow_eq_self (by omega : N.factorization 17 + 1 ≠ 0)).symm
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    have hpf_eq : (N.factorization 17 + 1).primeFactors = {3} := by
      ext r
      simp only [Finset.mem_singleton]
      constructor
      · exact hall_r3 r
      · rintro rfl; exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, by omega⟩
    rw [hpf_eq, Finset.prod_singleton] at hprod
    have hv_ge1 : 1 ≤ (N.factorization 17 + 1).factorization 3 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_three (by omega) h3_dvd
    have hv_lt2 : (N.factorization 17 + 1).factorization 3 < 2 := by
      by_contra hge2
      push Not at hge2
      have h32 : 3 ^ 2 ∣ N.factorization 17 + 1 :=
        dvd_trans (Nat.pow_dvd_pow 3 hge2) (Nat.ordProj_dvd _ 3)
      exact h9_ndvd h32
    have hv_eq1 : (N.factorization 17 + 1).factorization 3 = 1 := by omega
    rw [hv_eq1, pow_one] at hprod
    exact hprod
  omega

end UALBF.QPN.SmoothnessBHVLjunggren
