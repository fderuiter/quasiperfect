import Quasiperfect.SmoothnessBound.Reduction139

/-!
# Rankin Bucket Bounds for `P^+(σ(N)) ≥ 139`
-/

namespace UALBF.QPN.SmoothnessBound

open UALBF
open NumberTheory.RationalBounds
open NumberTheory.Zsigmondy
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.TouchardQPN
open UALBF.QPN.Valuation

lemma sigma_pp_strictMono {p₁ p₂ r : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hr : 3 ≤ r) (hlt : p₁ < p₂) : sigma (p₁ ^ (r - 1)) < sigma (p₂ ^ (r - 1)) := by
  rw [sigma_pp_eq_geom hp₁, sigma_pp_eq_geom hp₂, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  apply Finset.sum_lt_sum
  · intro k _
    exact Nat.pow_le_pow_left hlt.le k
  · exact ⟨1, Finset.mem_range.mpr (by omega), by simpa using hlt⟩

lemma sigma_pp_eq_prod_of_smooth {p r : ℕ} {D : Finset ℕ}
    (hp : p.Prime)
    (h_smooth : ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ D) :
    sigma (p ^ (r - 1)) = ∏ q ∈ D, q ^ ((sigma (p ^ (r - 1))).factorization q) := by
  have hsig_ne0 : sigma (p ^ (r - 1)) ≠ 0 := by
    rw [sigma_pp_eq_geom hp]
    have hpos : 0 < ∑ k ∈ Finset.range (r - 1 + 1), p ^ k :=
      Finset.sum_pos (fun k _ => pow_pos hp.pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩
    omega
  have hprod : (∏ q ∈ (sigma (p ^ (r - 1))).primeFactors,
      q ^ ((sigma (p ^ (r - 1))).factorization q)) = sigma (p ^ (r - 1)) :=
    Nat.prod_factorization_pow_eq_self hsig_ne0
  conv_lhs => rw [← hprod]
  apply Finset.prod_subset h_smooth
  intro q _ hq_not
  have h0 : (sigma (p ^ (r - 1))).factorization q = 0 := by
    by_contra hne
    exact hq_not (Finsupp.mem_support_iff.mpr hne)
  rw [h0, pow_zero]

/-- Generic Rankin bucket sum bound for a single odd prime `r ≥ 3` and allowed prime set `D`. -/
lemma rankin_bucket_sum_le {r : ℕ} {D S : Finset ℕ} {ρ : ℕ → ℚ}
    (hr : 3 ≤ r)
    (hS_prime : ∀ p ∈ S, p.Prime)
    (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ (r - 1))).primeFactors, q ∈ D)
    (hS_cap : ∀ p ∈ S, (sigma (p ^ (r - 1))).factorization r ≤ 1)
    (hρ0 : ∀ q ∈ D, 0 ≤ ρ q) (hρ1 : ∀ q ∈ D, ρ q < 1)
    (hρ_spec : ∀ q ∈ D, (1 : ℚ) ≤ (q : ℚ) * (ρ q) ^ (4 * (r - 1))) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤
      (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) := by
  let e : ℕ → ℕ → ℕ := fun p q => (sigma (p ^ (r - 1))).factorization q
  have hterm : ∀ p ∈ S,
      (1 : ℚ) / ((p : ℚ) - 1) ≤ (1 / 4096 : ℚ) * ∏ q ∈ D, (ρ q) ^ (e p q) := by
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
    exact inv_pred_le_rankin_prod hp_ge hr hsig_pos hsig_lt hsig_eq hρ0 hρ_spec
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
  have hgeom := sum_prod_pow_le_prod_geom_cap_one_of_injOn D r S e he_inj hS_cap ρ hρ0 hρ1
  calc ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1)
      ≤ ∑ p ∈ S, ((1 / 4096 : ℚ) * ∏ q ∈ D, (ρ q) ^ (e p q)) := Finset.sum_le_sum hterm
    _ = (1 / 4096 : ℚ) * ∑ p ∈ S, ∏ q ∈ D, (ρ q) ^ (e p q) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = r then 1 + ρ q else 1 / (1 - ρ q)) :=
        mul_le_mul_of_nonneg_left hgeom (by norm_num)

lemma rho_spec_of_nat_pow {q num d : ℕ}
    (h : 100000 ^ d ≤ q * num ^ d) :
    (1 : ℚ) ≤ (q : ℚ) * ((num : ℚ) / 100000) ^ d := by
  rw [div_pow, mul_div_assoc', one_le_div (by positivity : (0 : ℚ) < (100000 : ℚ) ^ d)]
  exact_mod_cast h

lemma bucket_r3_no3_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ ({19, 43, 67, 73, 97} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 28604 / (10 ^ 6) := by
  let D : Finset ℕ := {19, 43, 67, 73, 97}
  let ρ : ℕ → ℚ := fun q => match q with
    | 19 => 69208 / 100000 | 43 => 62491 / 100000 | 67 => 59121 / 100000
    | 73 => 58491 / 100000 | 97 => 56449 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 3) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 19 * 69208 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ (42 + 1) * 62491 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 67 * 59121 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 73 * 58491 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 97 * 56449 ^ 8))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 3 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      28604 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket_r3_all_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ ({3, 19, 43, 67, 73, 97} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 53538 / (10 ^ 6) := by
  let D : Finset ℕ := {3, 19, 43, 67, 73, 97}
  let ρ : ℕ → ℚ := fun q => match q with
    | 3 => 87169 / 100000 | 19 => 69208 / 100000 | 43 => 62491 / 100000
    | 67 => 59121 / 100000 | 73 => 58491 / 100000 | 97 => 56449 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 3) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 3 * 87169 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 19 * 69208 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ (42 + 1) * 62491 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 67 * 59121 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 73 * 58491 ^ 8)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 8 ≤ 97 * 56449 ^ 8))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 3 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      53538 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket_r5_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 4)).primeFactors, q ∈ ({11, 41, 131} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 4)).factorization 5 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 32246 / (10 ^ 6) := by
  let D : Finset ℕ := {11, 41, 131}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 86083 / 100000 | 41 => 79287 / 100000 | 131 => 73735 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 5) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 16 ≤ 11 * 86083 ^ 16)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 16 ≤ 41 * 79287 ^ 16)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 16 ≤ 131 * 73735 ^ 16))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 5 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      32246 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket_r7_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 6)).primeFactors, q ∈ ({43, 113} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 6)).factorization 7 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 9415 / (10 ^ 6) := by
  let D : Finset ℕ := {43, 113}
  let ρ : ℕ → ℚ := fun q => match q with
    | 43 => 85495 / 100000 | 113 => 82122 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 7) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 24 ≤ (42 + 1) * 85495 ^ 24)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 24 ≤ 113 * 82122 ^ 24))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 7 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      9415 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket_r11_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 10)).primeFactors, q ∈ ({11, 67, 89} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 10)).factorization 11 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 44764 / (10 ^ 6) := by
  let D : Finset ℕ := {11, 67, 89}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 94182 / 100000 | 67 => 90022 / 100000 | 89 => 89386 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 11) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 40 ≤ 11 * 94182 ^ 40)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 40 ≤ 67 * 90022 ^ 40)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 40 ≤ 89 * 89386 ^ 40))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 11 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      44764 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket_r13_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 12)).primeFactors, q ∈ ({131} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 12)).factorization 13 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 2529 / (10 ^ 6) := by
  let D : Finset ℕ := {131}
  let ρ : ℕ → ℚ := fun q => match q with | 131 => 90343 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 13) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      exact rho_spec_of_nat_pow (by decide : 100000 ^ 48 ≤ 131 * 90343 ^ 48))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 13 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      2529 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket_r17_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 16)).primeFactors, q ∈ ({17, 137} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 16)).factorization 17 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 6457 / (10 ^ 6) := by
  let D : Finset ℕ := {17, 137}
  let ρ : ℕ → ℚ := fun q => match q with
    | 17 => 95670 / 100000 | 137 => 92601 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 17) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 64 ≤ 17 * 95670 ^ 64)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 64 ≤ 137 * 92601 ^ 64))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 17 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      6457 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket_r29_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 28)).primeFactors, q ∈ ({59} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 28)).factorization 29 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 6830 / (10 ^ 6) := by
  let D : Finset ℕ := {59}
  let ρ : ℕ → ℚ := fun q => match q with | 59 => 96425 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 29) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      exact rho_spec_of_nat_pow (by decide : 100000 ^ 112 ≤ 59 * 96425 ^ 112))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 29 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      6830 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket_r41_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 40)).primeFactors, q ∈ ({41, 83} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 40)).factorization 41 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 17727 / (10 ^ 6) := by
  let D : Finset ℕ := {41, 83}
  let ρ : ℕ → ℚ := fun q => match q with
    | 41 => 97706 / 100000 | 83 => 97277 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 41) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 160 ≤ 41 * 97706 ^ 160)
      · exact rho_spec_of_nat_pow (by decide : 100000 ^ 160 ≤ 83 * 97277 ^ 160))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 41 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      17727 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma bucket_r53_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 52)).primeFactors, q ∈ ({107} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 52)).factorization 53 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 10993 / (10 ^ 6) := by
  let D : Finset ℕ := {107}
  let ρ : ℕ → ℚ := fun q => match q with | 107 => 97779 / 100000 | _ => 0
  have h := rankin_bucket_sum_le (r := 53) (D := D) (S := S) (ρ := ρ) (by decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      exact rho_spec_of_nat_pow (by decide : 100000 ^ 208 ≤ 107 * 97779 ^ 208))
  have hnum : (1 / 4096 : ℚ) * ∏ q ∈ D, (if q = 53 then 1 + ρ q else 1 / (1 - ρ q)) ≤
      10993 / (10 ^ 6) := by
    norm_num [D, ρ]
  exact le_trans h hnum

lemma sigma_pp_div_le_one_add_inv_pred' {p e : ℕ} (hp : p.Prime) :
    (sigma (p ^ e) : ℚ) / (p ^ e : ℚ) ≤ 1 + (1 : ℚ) / ((p : ℚ) - 1) := by
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hp_sub_pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hpe_pos : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have hmul : (sigma (p ^ e) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ (e + 1) - 1 := by
    have hnat := sigma_pp_mul_sub_one' (e := e) hp
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpow1 : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ hp1
    have hcast : ((sigma (p ^ e) * (p - 1) : ℕ) : ℚ) = ((p ^ (e + 1) - 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_sub hpow1, Nat.cast_pow, Nat.cast_one] at hcast
    exact hcast
  have h1 : (sigma (p ^ e) : ℚ) / (p ^ e : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
    rw [div_le_div_iff₀ hpe_pos hp_sub_pos, hmul, pow_succ]
    linarith
  have h2 : (p : ℚ) / ((p : ℚ) - 1) = 1 + (1 : ℚ) / ((p : ℚ) - 1) := by
    field_simp
    ring
  linarith

lemma abundancy_index_eq_prod_primeFactors' {N : ℕ} (hN : N ≠ 0) :
    abundancy_index N =
      ∏ p ∈ N.primeFactors, (sigma (p ^ N.factorization p) : ℚ) / (p ^ N.factorization p : ℚ) := by
  unfold abundancy_index
  have hprod_N : (N : ℚ) = ∏ p ∈ N.primeFactors, ((p ^ N.factorization p : ℕ) : ℚ) := by
    have h := Nat.prod_factorization_pow_eq_self hN
    conv_lhs => rw [← h]
    push_cast
    rfl
  have hprod_sig : (sigma N : ℚ) = ∏ p ∈ N.primeFactors, (sigma (p ^ N.factorization p) : ℚ) := by
    rw [sigma_eq_prod_primeFactors hN]
    push_cast
    rfl
  rw [hprod_sig, hprod_N, Finset.prod_div_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro p _
  push_cast
  rfl

end UALBF.QPN.SmoothnessBound
