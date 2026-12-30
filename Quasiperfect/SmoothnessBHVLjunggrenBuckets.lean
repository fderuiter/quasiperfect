import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import NumberTheory.Attributes
import NumberTheory.Ljunggren.OddExponent
import NumberTheory.RationalBounds.GeometricRankinGen
import NumberTheory.RationalBounds.GeometricRankinNonSquare
import Quasiperfect.Basic
import Quasiperfect.LjunggrenBridge

/-!
# Ljunggren Non-Square Rankin Bucket Bounds for `B = 281` (Layer 2 Helper)

Proves the parameterized Layer 2 non-square Rankin bucket theorem
`rankin_bucket_sum_le_non_square` using
`NumberTheory.Ljunggren.ljunggren_sigma_prime_pow_isSquare_iff` (and
`qpn_sigma_prime_pow_isSquare_iff` when `v_p(N) = r - 1`) to exclude all-even
exponent vectors for every prime `p ≥ 5`, then instantiates all 12 `B = 281`
Rankin buckets (`r ∈ {3, 5, 7, 11, 13, 17, 23, 29, 41, 53, 89, 113}`).

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SmoothnessBHVLjunggren

open UALBF
open NumberTheory.Ljunggren
open NumberTheory.RationalBounds
open UALBF.QPN.LjunggrenBridge

private lemma sigma_pp_eq_geom {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = ∑ k ∈ Finset.range (e + 1), p ^ k := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigma_pp_eq_prod_of_smooth {p e : ℕ} {D : Finset ℕ}
    (hp : p.Prime) (h_smooth : ∀ q ∈ (sigma (p ^ e)).primeFactors, q ∈ D) :
    sigma (p ^ e) = ∏ q ∈ D, q ^ ((sigma (p ^ e)).factorization q) := by
  have hpos : 0 < sigma (p ^ e) := by
    rw [sigma_pp_eq_geom hp]
    exact Finset.sum_pos (fun k _ => pow_pos hp.pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩
  have h1 : sigma (p ^ e) =
      ∏ q ∈ (sigma (p ^ e)).primeFactors, q ^ ((sigma (p ^ e)).factorization q) := by
    have hprod := Nat.prod_factorization_pow_eq_self hpos.ne'
    simpa [Finsupp.prod, Nat.support_factorization] using hprod.symm
  conv_lhs => rw [h1]
  exact Finset.prod_subset h_smooth (fun q _ hq_not => by
    have hz : (sigma (p ^ e)).factorization q = 0 := by
      rw [← Nat.support_factorization] at hq_not
      exact Finsupp.notMem_support_iff.mp hq_not
    rw [hz, pow_zero])

private lemma sigma_pp_strictMono {p₁ p₂ r : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hr : 3 ≤ r) (hlt : p₁ < p₂) :
    sigma (p₁ ^ (r - 1)) < sigma (p₂ ^ (r - 1)) := by
  rw [sigma_pp_eq_geom hp₁, sigma_pp_eq_geom hp₂]
  apply Finset.sum_lt_sum
  · intro k _
    exact Nat.pow_le_pow_left hlt.le k
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hlt⟩

private lemma exists_odd_val_in_D_of_not_isSquare {s : ℕ} {D : Finset ℕ}
    (hs_ne0 : s ≠ 0) (hs_smooth : ∀ q ∈ s.primeFactors, q ∈ D) (hnsq : ¬ IsSquare s) :
    ∃ q ∈ D, s.factorization q % 2 = 1 := by
  by_contra hall
  push Not at hall
  have hsq : IsSquare s := by
    refine ⟨∏ q ∈ s.primeFactors, q ^ (s.factorization q / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs_ne0, Finsupp.prod, Nat.support_factorization]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q hq => ?_
    have hmod : s.factorization q % 2 ≠ 1 := hall q (hs_smooth q hq)
    have heq : s.factorization q / 2 + s.factorization q / 2 = s.factorization q := by omega
    rw [← pow_add, heq]
  exact hnsq hsq

/-- For any prime factor `p ≥ 5` of a quasiperfect number `N` with `v_p(N) = r - 1`
    whose divisor sum `σ(p^(r - 1))` is `D`-smooth, `qpn_sigma_prime_pow_isSquare_iff`
    excludes all-even exponent vectors in `D`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_prime_pow_non_all_even_of_val_eq {N p r : ℕ} {D : Finset ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) (hp5 : 5 ≤ p)
    (hval : N.factorization p = r - 1)
    (hs_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ D) :
    ∃ q ∈ D, (sigma (p ^ (r - 1))).factorization q % 2 = 1 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hs_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by
    rw [sigma_pp_eq_geom hp_prime]
    exact (Finset.sum_pos (fun k _ => pow_pos hp_prime.pos k)
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩).ne'
  have hnsq : ¬ IsSquare (sigma (p ^ (r - 1))) := by
    rw [← hval, qpn_sigma_prime_pow_isSquare_iff h_qpn hp]
    rintro ⟨hp3, _⟩
    omega
  exact exists_odd_val_in_D_of_not_isSquare hs_ne0 hs_smooth hnsq

/-- Parameterized Layer 2 Ljunggren non-square Rankin bucket sum bound:
    for an odd prime `r ≥ 3`, cutoff `P_cut ≥ 5`, and prime set `S` with `p ≥ P_cut`,
    `NumberTheory.Ljunggren.ljunggren_sigma_prime_pow_isSquare_iff` rules out all-even
    exponent vectors for every `p ∈ S`, subtracting the square subseries
    `∏ q ∈ D, (if q = r then 1 else 1 / (1 - (ρ q)^2))` from the geometric product. -/
@[ualbf_core_theorem]
theorem rankin_bucket_sum_le_non_square {r a b P_cut C_num C_den : ℕ} {D S : Finset ℕ} {ρ : ℕ → ℚ}
    (ha : 1 ≤ a) (hab : a < b) (hP_ge : 5 ≤ P_cut) (hr_odd : r % 2 = 1) (hr : 3 ≤ r)
    (hC_num : 0 < C_num) (hC_den : 0 < C_den)
    (hC_spec : C_den ^ b * (P_cut + 1) ^ a ≤ C_num ^ b * (P_cut - 1) ^ b)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_ge : ∀ p ∈ S, P_cut ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ D)
    (hS_cap : ∀ p ∈ S, (sigma (p ^ (r - 1))).factorization r ≤ 1)
    (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1)
    (hρ_spec : ∀ q ∈ D, (1 : ℚ) ≤ (q : ℚ) ^ a * (ρ q) ^ (b * (r - 1))) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤
      ((C_num : ℚ) / (C_den : ℚ)) *
        ((∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q))) -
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
      rintro ⟨hp3, _⟩
      omega
    exact exists_odd_val_in_D_of_not_isSquare hs_ne0 (hS_smooth p hp) hnsq
  have hgeom := sum_prod_pow_le_prod_geom_cap_one_non_all_even_of_injOn
    D r S e he_inj hS_cap he_odd ρ hρ0 hρ1
  calc ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1)
      ≤ ∑ p ∈ S, (((C_num : ℚ) / (C_den : ℚ)) * ∏ q ∈ D, (ρ q) ^ (e p q)) := Finset.sum_le_sum hterm
    _ = ((C_num : ℚ) / (C_den : ℚ)) * ∑ p ∈ S, ∏ q ∈ D, (ρ q) ^ (e p q) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((C_num : ℚ) / (C_den : ℚ)) *
          ((∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q))) -
            (∏ q ∈ D, (if q = r then 1 else 1 / (1 - (ρ q) ^ 2)))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)

private lemma rho_spec_of_nat_pow_ns {q a num d : ℕ}
    (h : 100000 ^ d ≤ q ^ a * num ^ d) :
    (1 : ℚ) ≤ (q : ℚ) ^ a * ((num : ℚ) / 100000) ^ d := by
  rw [div_pow, mul_div_assoc', one_le_div (by positivity : (0 : ℚ) < (100000 : ℚ) ^ d)]
  exact_mod_cast h

lemma bucket281_ns_r3_no3_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 1048579 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors,
      q ∈ ({19, 43, 67, 73, 97, 139, 163, 193, 211, 241} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 436061 / (10 ^ 7) := by
  let D : Finset ℕ := {19, 43, 67, 73, 97, 139, 163, 193, 211, 241}
  let ρ : ℕ → ℚ := fun q => match q with
    | 19 => 53209 / 100000 | 43 => 44666 / 100000 | 67 => 40617 / 100000
    | 73 => 39877 / 100000 | 97 => 37521 / 100000 | 139 => 34737 / 100000
    | 163 => 33571 / 100000 | 193 => 32378 / 100000 | 211 => 31765 / 100000
    | 241 => 30873 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 3) (a := 3) (b := 7) (P_cut := 1048579)
    (C_num := 363) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 7 * (1048579 + 1) ^ 3 ≤ 363 ^ 7 * (1048579 - 1) ^ 7)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 19 ^ 3 * 53209 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ (42 + 1) ^ 3 * 44666 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 67 ^ 3 * 40617 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 73 ^ 3 * 39877 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 97 ^ 3 * 37521 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 139 ^ 3 * 34737 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 163 ^ 3 * 33571 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 193 ^ 3 * 32378 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 211 ^ 3 * 31765 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 241 ^ 3 * 30873 ^ 14))
  have hnum : ((363 : ℚ) / (10 ^ 6 : ℕ)) *
      ((∏ q ∈ D, (if q = 3 then 1 + ρ q else 1 / (1 - ρ q))) -
        (∏ q ∈ D, (if q = 3 then 1 else 1 / (1 - (ρ q) ^ 2)))) ≤ 436061 / (10 ^ 7) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket281_ns_r3_all_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 1048579 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors,
      q ∈ ({3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 795242 / (10 ^ 7) := by
  let D : Finset ℕ := {3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241}
  let ρ : ℕ → ℚ := fun q => match q with
    | 3 => 79025 / 100000 | 19 => 53209 / 100000 | 43 => 44666 / 100000
    | 67 => 40617 / 100000 | 73 => 39877 / 100000 | 97 => 37521 / 100000
    | 139 => 34737 / 100000 | 163 => 33571 / 100000 | 193 => 32378 / 100000
    | 211 => 31765 / 100000 | 241 => 30873 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 3) (a := 3) (b := 7) (P_cut := 1048579)
    (C_num := 363) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 7 * (1048579 + 1) ^ 3 ≤ 363 ^ 7 * (1048579 - 1) ^ 7)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 3 ^ 3 * 79025 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 19 ^ 3 * 53209 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ (42 + 1) ^ 3 * 44666 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 67 ^ 3 * 40617 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 73 ^ 3 * 39877 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 97 ^ 3 * 37521 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 139 ^ 3 * 34737 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 163 ^ 3 * 33571 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 193 ^ 3 * 32378 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 211 ^ 3 * 31765 ^ 14)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 14 ≤ 241 ^ 3 * 30873 ^ 14))
  have hnum : ((363 : ℚ) / (10 ^ 6 : ℕ)) *
      ((∏ q ∈ D, (if q = 3 then 1 + ρ q else 1 / (1 - ρ q))) -
        (∏ q ∈ D, (if q = 3 then 1 else 1 / (1 - (ρ q) ^ 2)))) ≤ 795242 / (10 ^ 7) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket281_ns_r5_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 1048579 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 4)).primeFactors,
      q ∈ ({11, 41, 131, 211, 241, 251} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 4)).factorization 5 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 1183498 / (10 ^ 7) := by
  let D : Finset ℕ := {11, 41, 131, 211, 241, 251}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 81888 / 100000 | 41 => 73384 / 100000 | 131 => 66614 / 100000
    | 211 => 64020 / 100000 | 241 => 63314 / 100000 | 251 => 63100 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 5) (a := 1) (b := 3) (P_cut := 1048579)
    (C_num := 97) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 3 * (1048579 + 1) ^ 1 ≤ 97 ^ 3 * (1048579 - 1) ^ 3)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 12 ≤ 11 ^ 1 * 81888 ^ 12)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 12 ≤ 41 ^ 1 * 73384 ^ 12)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 12 ≤ 131 ^ 1 * 66614 ^ 12)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 12 ≤ 211 ^ 1 * 64020 ^ 12)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 12 ≤ 241 ^ 1 * 63314 ^ 12)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 12 ≤ 251 ^ 1 * 63100 ^ 12))
  have hnum : ((97 : ℚ) / (10 ^ 6 : ℕ)) *
      ((∏ q ∈ D, (if q = 5 then 1 + ρ q else 1 / (1 - ρ q))) -
        (∏ q ∈ D, (if q = 5 then 1 else 1 / (1 - (ρ q) ^ 2)))) ≤ 1183498 / (10 ^ 7) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket281_ns_r7_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 6)).primeFactors, q ∈ ({43, 113, 211} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 6)).factorization 7 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 141336 / (10 ^ 7) := by
  let D : Finset ℕ := {43, 113, 211}
  let ρ : ℕ → ℚ := fun q => match q with
    | 43 => 88217 / 100000 | 113 => 85421 / 100000 | 211 => 83662 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 7) (a := 1) (b := 5) (P_cut := 262147)
    (C_num := 47) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (262147 + 1) ^ 1 ≤ 47 ^ 5 * (262147 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 30 ≤ (42 + 1) ^ 1 * 88217 ^ 30)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 30 ≤ 113 ^ 1 * 85421 ^ 30)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 30 ≤ 211 ^ 1 * 83662 ^ 30))
  have hnum : ((47 : ℚ) / (10 ^ 6 : ℕ)) *
      ((∏ q ∈ D, (if q = 7 then 1 + ρ q else 1 / (1 - ρ q))) -
        (∏ q ∈ D, (if q = 7 then 1 else 1 / (1 - (ρ q) ^ 2)))) ≤ 141336 / (10 ^ 7) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket281_ns_r11_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 10)).primeFactors, q ∈ ({11, 67, 89} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 10)).factorization 11 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 114096 / (10 ^ 7) := by
  let D : Finset ℕ := {11, 67, 89}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 95318 / 100000 | 67 => 91935 / 100000 | 89 => 91414 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 11) (a := 1) (b := 5) (P_cut := 262147)
    (C_num := 47) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (262147 + 1) ^ 1 ≤ 47 ^ 5 * (262147 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 50 ≤ 11 ^ 1 * 95318 ^ 50)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 50 ≤ 67 ^ 1 * 91935 ^ 50)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 50 ≤ 89 ^ 1 * 91414 ^ 50))
  have hnum : ((47 : ℚ) / (10 ^ 6 : ℕ)) *
      ((∏ q ∈ D, (if q = 11 then 1 + ρ q else 1 / (1 - ρ q))) -
        (∏ q ∈ D, (if q = 11 then 1 else 1 / (1 - (ρ q) ^ 2)))) ≤ 114096 / (10 ^ 7) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket281_ns_r13_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 12)).primeFactors, q ∈ ({131} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 12)).factorization 13 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 8669 / (10 ^ 7) := by
  let D : Finset ℕ := {131}
  let ρ : ℕ → ℚ := fun q => match q with | 131 => 92197 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 13) (a := 1) (b := 5) (P_cut := 65539)
    (C_num := 141) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (65539 + 1) ^ 1 ≤ 141 ^ 5 * (65539 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 60 ≤ 131 ^ 1 * 92197 ^ 60))
  exact le_trans h (by norm_num [D, ρ])

lemma bucket281_ns_r17_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 16)).primeFactors, q ∈ ({17, 137} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 16)).factorization 17 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 34277 / (10 ^ 7) := by
  let D : Finset ℕ := {17, 137}
  let ρ : ℕ → ℚ := fun q => match q with
    | 17 => 96521 / 100000 | 137 => 94036 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 17) (a := 1) (b := 5) (P_cut := 65539)
    (C_num := 141) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (65539 + 1) ^ 1 ≤ 141 ^ 5 * (65539 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 80 ≤ 17 ^ 1 * 96521 ^ 80)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 80 ≤ 137 ^ 1 * 94036 ^ 80))
  exact le_trans h (by norm_num [D, ρ])

lemma bucket281_ns_r23_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 22)).primeFactors, q ∈ ({139} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 22)).factorization 23 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 15714 / (10 ^ 7) := by
  let D : Finset ℕ := {139}
  let ρ : ℕ → ℚ := fun q => match q with | 139 => 95614 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 23) (a := 1) (b := 5) (P_cut := 65539)
    (C_num := 141) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (65539 + 1) ^ 1 ≤ 141 ^ 5 * (65539 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 110 ≤ 139 ^ 1 * 95614 ^ 110))
  exact le_trans h (by norm_num [D, ρ])

lemma bucket281_ns_r29_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 1048579 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 28)).primeFactors, q ∈ ({59, 233} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 28)).factorization 29 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 108261 / (10 ^ 7) := by
  let D : Finset ℕ := {59, 233}
  let ρ : ℕ → ℚ := fun q => match q with
    | 59 => 97130 / 100000 | 233 => 96182 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 29) (a := 1) (b := 5) (P_cut := 1048579)
    (C_num := 16) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (1048579 + 1) ^ 1 ≤ 16 ^ 5 * (1048579 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 140 ≤ 59 ^ 1 * 97130 ^ 140)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 140 ≤ 233 ^ 1 * 96182 ^ 140))
  exact le_trans h (by norm_num [D, ρ])

lemma bucket281_ns_r41_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 40)).primeFactors, q ∈ ({41, 83} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 40)).factorization 41 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 95254 / (10 ^ 7) := by
  let D : Finset ℕ := {41, 83}
  let ρ : ℕ → ℚ := fun q => match q with
    | 41 => 98161 / 100000 | 83 => 97815 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 41) (a := 1) (b := 5) (P_cut := 65539)
    (C_num := 141) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (65539 + 1) ^ 1 ≤ 141 ^ 5 * (65539 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 200 ≤ 41 ^ 1 * 98161 ^ 200)
      · exact rho_spec_of_nat_pow_ns (by decide : 100000 ^ 200 ≤ 83 ^ 1 * 97815 ^ 200))
  exact le_trans h (by norm_num [D, ρ])

lemma bucket281_ns_r53_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 52)).primeFactors, q ∈ ({107} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 52)).factorization 53 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 39229 / (10 ^ 7) := by
  let D : Finset ℕ := {107}
  let ρ : ℕ → ℚ := fun q => match q with | 107 => 98219 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 53) (a := 1) (b := 5) (P_cut := 65539)
    (C_num := 141) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (65539 + 1) ^ 1 ≤ 141 ^ 5 * (65539 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      apply rho_spec_of_nat_pow_ns
      rw [show (5 * (53 - 1) : ℕ) = 130 * 2 by rfl, pow_mul, pow_mul]; decide)
  exact le_trans h (by norm_num [D, ρ])

lemma bucket281_ns_r89_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 88)).primeFactors, q ∈ ({89, 179} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 88)).factorization 89 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 59629 / (10 ^ 7) := by
  let D : Finset ℕ := {89, 179}
  let ρ : ℕ → ℚ := fun q => match q with
    | 89 => 98986 / 100000 | 179 => 98828 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 89) (a := 1) (b := 5) (P_cut := 262147)
    (C_num := 47) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (262147 + 1) ^ 1 ≤ 47 ^ 5 * (262147 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_of_nat_pow_ns
        rw [show (5 * (89 - 1) : ℕ) = 110 * 4 by rfl, pow_mul, pow_mul]; decide
      · apply rho_spec_of_nat_pow_ns
        rw [show (5 * (89 - 1) : ℕ) = 110 * 4 by rfl, pow_mul, pow_mul]; decide)
  exact le_trans h (by norm_num [D, ρ])

lemma bucket281_ns_r113_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 112)).primeFactors, q ∈ ({113, 227} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 112)).factorization 113 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 72606 / (10 ^ 7) := by
  let D : Finset ℕ := {113, 227}
  let ρ : ℕ → ℚ := fun q => match q with
    | 113 => 99160 / 100000 | 227 => 99036 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 113) (a := 1) (b := 5) (P_cut := 262147)
    (C_num := 47) (C_den := 10 ^ 6) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 6) ^ 5 * (262147 + 1) ^ 1 ≤ 47 ^ 5 * (262147 - 1) ^ 5)
    hS_prime hS_ge hS_smooth hS_cap (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_of_nat_pow_ns
        rw [show (5 * (113 - 1) : ℕ) = 140 * 4 by rfl, pow_mul, pow_mul]; decide
      · apply rho_spec_of_nat_pow_ns
        rw [show (5 * (113 - 1) : ℕ) = 140 * 4 by rfl, pow_mul, pow_mul]; decide)
  exact le_trans h (by norm_num [D, ρ])

end UALBF.QPN.SmoothnessBHVLjunggren
