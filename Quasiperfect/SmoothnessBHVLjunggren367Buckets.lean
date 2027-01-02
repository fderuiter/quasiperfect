import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import NumberTheory.Attributes
import Quasiperfect.SmoothnessBHVLjunggren367Chi8
import Quasiperfect.SmoothnessBHVLjunggrenBuckets

/-!
# `χ_8`-Filtered Ljunggren Non-Square Rankin Bucket Bounds for `B = 367` (Layer 2 Helper)

Instantiates all 14 `B = 367` Rankin buckets:
- `r ∈ {5, 13, 17, 29, 41, 89, 113}` via `rankin_bucket_sum_le_non_square_chi8`
- `r ∈ {53, 173}` collapse to `0` via `rankin_bucket_sum_eq_zero_of_singleton_mod8_3`
- `r ∈ {3, 7, 11, 23, 47}` via `rankin_bucket_sum_le_non_square`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SmoothnessBHVLjunggren

open UALBF

private lemma rho_spec_367_1e5 {q a num d : ℕ}
    (h : 100000 ^ d ≤ q ^ a * num ^ d) :
    (1 : ℚ) ≤ (q : ℚ) ^ a * ((num : ℚ) / 100000) ^ d := by
  rw [div_pow, mul_div_assoc', one_le_div (by positivity : (0 : ℚ) < (100000 : ℚ) ^ d)]
  exact_mod_cast h

private lemma rho_spec_367_1e6 {q a num d : ℕ}
    (h : (10 ^ 6) ^ d ≤ q ^ a * num ^ d) :
    (1 : ℚ) ≤ (q : ℚ) ^ a * ((num : ℚ) / (10 ^ 6)) ^ d := by
  rw [div_pow, mul_div_assoc', one_le_div (by positivity : (0 : ℚ) < ((10 ^ 6 : ℚ)) ^ d)]
  exact_mod_cast h

lemma bucket367_ns_r3_no3_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 10859730 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ ({19, 43, 67, 73, 97, 139, 163, 193, 211, 241, 283, 307, 313, 331, 337} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 606169 / (10 ^ 7) := by
  let D : Finset ℕ := {19, 43, 67, 73, 97, 139, 163, 193, 211, 241, 283, 307, 313, 331, 337}
  let ρ : ℕ → ℚ := fun q => match q with
    | 19 => 478974 / (10 ^ 6) | 43 => 390511 / (10 ^ 6) | 67 => 349528 / (10 ^ 6) | 73 => 342113 / (10 ^ 6) | 97 => 318645 / (10 ^ 6) | 139 => 291237 / (10 ^ 6) | 163 => 279868 / (10 ^ 6) | 193 => 268294 / (10 ^ 6) | 211 => 262380 / (10 ^ 6) | 241 => 253803 / (10 ^ 6) | 283 => 243812 / (10 ^ 6) | 307 => 238900 / (10 ^ 6) | 313 => 237747 / (10 ^ 6) | 331 => 234447 / (10 ^ 6) | 337 => 233396 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 3) (a := 1) (b := 2) (P_cut := 10859730)
    (C_num := 30346) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 2 * (10859730 + 1) ^ 1 ≤ 30346 ^ 2 * (10859730 - 1) ^ 2)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 19 ^ 1 * 478974 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 43 ^ 1 * 390511 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 67 ^ 1 * 349528 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 73 ^ 1 * 342113 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 97 ^ 1 * 318645 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 139 ^ 1 * 291237 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 163 ^ 1 * 279868 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 193 ^ 1 * 268294 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 211 ^ 1 * 262380 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 241 ^ 1 * 253803 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 283 ^ 1 * 243812 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 307 ^ 1 * 238900 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 313 ^ 1 * 237747 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 331 ^ 1 * 234447 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 337 ^ 1 * 233396 ^ 4)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket367_ns_r3_all_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 10859730 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ ({3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241, 283, 307, 313, 331, 337} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 1076702 / (10 ^ 7) := by
  let D : Finset ℕ := {3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241, 283, 307, 313, 331, 337}
  let ρ : ℕ → ℚ := fun q => match q with
    | 3 => 759836 / (10 ^ 6) | 19 => 478974 / (10 ^ 6) | 43 => 390511 / (10 ^ 6) | 67 => 349528 / (10 ^ 6) | 73 => 342113 / (10 ^ 6) | 97 => 318645 / (10 ^ 6) | 139 => 291237 / (10 ^ 6) | 163 => 279868 / (10 ^ 6) | 193 => 268294 / (10 ^ 6) | 211 => 262380 / (10 ^ 6) | 241 => 253803 / (10 ^ 6) | 283 => 243812 / (10 ^ 6) | 307 => 238900 / (10 ^ 6) | 313 => 237747 / (10 ^ 6) | 331 => 234447 / (10 ^ 6) | 337 => 233396 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 3) (a := 1) (b := 2) (P_cut := 10859730)
    (C_num := 30346) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 2 * (10859730 + 1) ^ 1 ≤ 30346 ^ 2 * (10859730 - 1) ^ 2)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 3 ^ 1 * 759836 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 19 ^ 1 * 478974 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 43 ^ 1 * 390511 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 67 ^ 1 * 349528 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 73 ^ 1 * 342113 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 97 ^ 1 * 318645 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 139 ^ 1 * 291237 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 163 ^ 1 * 279868 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 193 ^ 1 * 268294 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 211 ^ 1 * 262380 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 241 ^ 1 * 253803 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 283 ^ 1 * 243812 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 307 ^ 1 * 238900 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 313 ^ 1 * 237747 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 331 ^ 1 * 234447 ^ 4)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 4 ≤ 337 ^ 1 * 233396 ^ 4)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket367_ns_r5_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 12580050 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 4)).primeFactors, q ∈ ({11, 41, 131, 211, 241, 251, 281, 331} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 4)).factorization 5 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 729668 / (10 ^ 7) := by
  let D : Finset ℕ := {11, 41, 131, 211, 241, 251, 281, 331}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 794084 / (10 ^ 6) | 41 => 699721 / (10 ^ 6) | 131 => 625773 / (10 ^ 6) | 211 => 597739 / (10 ^ 6) | 241 => 590147 / (10 ^ 6) | 251 => 587845 / (10 ^ 6) | 281 => 581497 / (10 ^ 6) | 331 => 572413 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square_chi8 (r := 5) (a := 5) (b := 13) (P_cut := 12580050)
    (C_num := 4276) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 13 * (12580050 + 1) ^ 5 ≤ 4276 ^ 13 * (12580050 - 1) ^ 13)
    (fun q hq => by fin_cases hq <;> decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 52 ≤ 11 ^ 5 * 794084 ^ 52)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 52 ≤ 41 ^ 5 * 699721 ^ 52)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 52 ≤ 131 ^ 5 * 625773 ^ 52)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 52 ≤ 211 ^ 5 * 597739 ^ 52)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 52 ≤ 241 ^ 5 * 590147 ^ 52)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 52 ≤ 251 ^ 5 * 587845 ^ 52)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 52 ≤ 281 ^ 5 * 581497 ^ 52)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 52 ≤ 331 ^ 5 * 572413 ^ 52)
    )
  exact le_trans h (by norm_num [D, ρ, chi8])

lemma bucket367_ns_r7_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 6436050 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 6)).primeFactors, q ∈ ({43, 113, 211, 281, 337} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 6)).factorization 7 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 305461 / (10 ^ 7) := by
  let D : Finset ℕ := {43, 113, 211, 281, 337}
  let ρ : ℕ → ℚ := fun q => match q with
    | 43 => 836019 / (10 ^ 6) | 113 => 798426 / (10 ^ 6) | 211 => 775033 / (10 ^ 6) | 281 => 764531 / (10 ^ 6) | 337 => 757944 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 7) (a := 2) (b := 7) (P_cut := 6436050)
    (C_num := 1370) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 7 * (6436050 + 1) ^ 2 ≤ 1370 ^ 7 * (6436050 - 1) ^ 7)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 42 ≤ 43 ^ 2 * 836019 ^ 42)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 42 ≤ 113 ^ 2 * 798426 ^ 42)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 42 ≤ 211 ^ 2 * 775033 ^ 42)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 42 ≤ 281 ^ 2 * 764531 ^ 42)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 42 ≤ 337 ^ 2 * 757944 ^ 42)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket367_ns_r11_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 10859730 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 10)).primeFactors, q ∈ ({11, 67, 89, 331, 353} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 10)).factorization 11 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 501914 / (10 ^ 7) := by
  let D : Finset ℕ := {11, 67, 89, 331, 353}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 946168 / (10 ^ 6) | 67 => 907528 / (10 ^ 6) | 89 => 901601 / (10 ^ 6) | 331 => 874682 / (10 ^ 6) | 353 => 873384 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 11) (a := 3) (b := 13) (P_cut := 10859730)
    (C_num := 388) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 13 * (10859730 + 1) ^ 3 ≤ 388 ^ 13 * (10859730 - 1) ^ 13)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 130 ≤ 11 ^ 3 * 946168 ^ 130)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 130 ≤ 67 ^ 3 * 907528 ^ 130)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 130 ≤ 89 ^ 3 * 901601 ^ 130)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 130 ≤ 331 ^ 3 * 874682 ^ 130)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 130 ≤ 353 ^ 3 * 873384 ^ 130)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket367_ns_r13_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 261330 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 12)).primeFactors, q ∈ ({131, 313} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 12)).factorization 13 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 15050 / (10 ^ 7) := by
  let D : Finset ℕ := {131, 313}
  let ρ : ℕ → ℚ := fun q => match q with
    | 131 => 939411 / (10 ^ 6) | 313 => 928979 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square_chi8 (r := 13) (a := 2) (b := 13) (P_cut := 261330)
    (C_num := 2608) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 13 * (261330 + 1) ^ 2 ≤ 2608 ^ 13 * (261330 - 1) ^ 13)
    (fun q hq => by fin_cases hq <;> decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 156 ≤ 131 ^ 2 * 939411 ^ 156)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 156 ≤ 313 ^ 2 * 928979 ^ 156)
    )
  exact le_trans h (by norm_num [D, ρ, chi8])

lemma bucket367_ns_r17_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 537810 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 16)).primeFactors, q ∈ ({17, 137, 307} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 16)).factorization 17 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 42929 / (10 ^ 7) := by
  let D : Finset ℕ := {17, 137, 307}
  let ρ : ℕ → ℚ := fun q => match q with
    | 17 => 975021 / (10 ^ 6) | 137 => 957023 / (10 ^ 6) | 307 => 950153 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square_chi8 (r := 17) (a := 1) (b := 7) (P_cut := 537810)
    (C_num := 1225) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 7 * (537810 + 1) ^ 1 ≤ 1225 ^ 7 * (537810 - 1) ^ 7)
    (fun q hq => by fin_cases hq <;> decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 112 ≤ 17 ^ 1 * 975021 ^ 112)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 112 ≤ 137 ^ 1 * 957023 ^ 112)
      · exact rho_spec_367_1e6 (by decide : (10 ^ 6) ^ 112 ≤ 307 ^ 1 * 950153 ^ 112)
    )
  exact le_trans h (by norm_num [D, ρ, chi8])

lemma bucket367_ns_r23_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 130770 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 22)).primeFactors, q ∈ ({139} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 22)).factorization 23 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 5463 / (10 ^ 7) := by
  let D : Finset ℕ := {139}
  let ρ : ℕ → ℚ := fun q => match q with
    | 139 => 981483 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 23) (a := 1) (b := 12) (P_cut := 130770)
    (C_num := 2042) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 12 * (130770 + 1) ^ 1 ≤ 2042 ^ 12 * (130770 - 1) ^ 12)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq ; norm_num [ρ])
    (fun q hq => by fin_cases hq ; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_367_1e6; rw [show (12 * (23 - 1) : ℕ) = 22 * 12 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket367_ns_r29_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 537810 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 28)).primeFactors, q ∈ ({59, 233} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 28)).factorization 29 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 53942 / (10 ^ 7) := by
  let D : Finset ℕ := {59, 233}
  let ρ : ℕ → ℚ := fun q => match q with
    | 59 => 977846 / (10 ^ 6) | 233 => 970494 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square_chi8 (r := 29) (a := 2) (b := 13) (P_cut := 537810)
    (C_num := 1416) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 13 * (537810 + 1) ^ 2 ≤ 1416 ^ 13 * (537810 - 1) ^ 13)
    (fun q hq => by fin_cases hq <;> decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_367_1e6; rw [show (13 * (29 - 1) : ℕ) = 28 * 13 by rfl, pow_mul, pow_mul]; decide
      · apply rho_spec_367_1e6; rw [show (13 * (29 - 1) : ℕ) = 28 * 13 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ, chi8])

lemma bucket367_ns_r41_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 130770 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 40)).primeFactors, q ∈ ({41, 83} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 40)).factorization 41 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 11112 / (10 ^ 7) := by
  let D : Finset ℕ := {41, 83}
  let ρ : ℕ → ℚ := fun q => match q with
    | 41 => 99230 / 100000 | 83 => 99084 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square_chi8 (r := 41) (a := 1) (b := 12) (P_cut := 130770)
    (C_num := 2042) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 12 * (130770 + 1) ^ 1 ≤ 2042 ^ 12 * (130770 - 1) ^ 12)
    (fun q hq => by fin_cases hq <;> decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_367_1e5; rw [show (12 * (41 - 1) : ℕ) = 40 * 12 by rfl, pow_mul, pow_mul]; decide
      · apply rho_spec_367_1e5; rw [show (12 * (41 - 1) : ℕ) = 40 * 12 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ, chi8])

lemma bucket367_ns_r47_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 130770 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 46)).primeFactors, q ∈ ({283} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 46)).factorization 47 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 9989 / (10 ^ 7) := by
  let D : Finset ℕ := {283}
  let ρ : ℕ → ℚ := fun q => match q with
    | 283 => 98983 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 47) (a := 1) (b := 12) (P_cut := 130770)
    (C_num := 2042) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 12 * (130770 + 1) ^ 1 ≤ 2042 ^ 12 * (130770 - 1) ^ 12)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq ; norm_num [ρ])
    (fun q hq => by fin_cases hq ; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_367_1e5; rw [show (12 * (47 - 1) : ℕ) = 46 * 12 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket367_ns_r53_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 210 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 52)).primeFactors, q ∈ ({107} : Finset ℕ)) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 0 :=
  rankin_bucket_sum_eq_zero_of_singleton_mod8_3 (r := 53) (q₀ := 107)
    (by decide) (by decide) (by decide) hS_prime (fun p hp => le_trans (by decide) (hS_ge p hp)) hS_smooth

lemma bucket367_ns_r89_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 261330 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 88)).primeFactors, q ∈ ({89, 179} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 88)).factorization 89 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 11032 / (10 ^ 7) := by
  let D : Finset ℕ := {89, 179}
  let ρ : ℕ → ℚ := fun q => match q with
    | 89 => 99576 / 100000 | 179 => 99510 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square_chi8 (r := 89) (a := 1) (b := 12) (P_cut := 261330)
    (C_num := 1083) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 12 * (261330 + 1) ^ 1 ≤ 1083 ^ 12 * (261330 - 1) ^ 12)
    (fun q hq => by fin_cases hq <;> decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_367_1e5; rw [show (12 * (89 - 1) : ℕ) = 88 * 12 by rfl, pow_mul, pow_mul]; decide
      · apply rho_spec_367_1e5; rw [show (12 * (89 - 1) : ℕ) = 88 * 12 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ, chi8])

lemma bucket367_ns_r113_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 261330 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 112)).primeFactors, q ∈ ({113, 227} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 112)).factorization 113 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 13445 / (10 ^ 7) := by
  let D : Finset ℕ := {113, 227}
  let ρ : ℕ → ℚ := fun q => match q with
    | 113 => 99676 / 100000 | 227 => 99629 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square_chi8 (r := 113) (a := 1) (b := 13) (P_cut := 261330)
    (C_num := 999) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 13 * (261330 + 1) ^ 1 ≤ 999 ^ 13 * (261330 - 1) ^ 13)
    (fun q hq => by fin_cases hq <;> decide)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_367_1e5; rw [show (13 * (113 - 1) : ℕ) = 112 * 13 by rfl, pow_mul, pow_mul]; decide
      · apply rho_spec_367_1e5; rw [show (13 * (113 - 1) : ℕ) = 112 * 13 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ, chi8])

lemma bucket367_ns_r173_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 210 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 172)).primeFactors, q ∈ ({347} : Finset ℕ)) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 0 :=
  rankin_bucket_sum_eq_zero_of_singleton_mod8_3 (r := 173) (q₀ := 347)
    (by decide) (by decide) (by decide) hS_prime (fun p hp => le_trans (by decide) (hS_ge p hp)) hS_smooth

end UALBF.QPN.SmoothnessBHVLjunggren
