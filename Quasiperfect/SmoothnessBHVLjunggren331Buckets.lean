import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import NumberTheory.Attributes
import Quasiperfect.SmoothnessBHVLjunggrenBuckets

/-!
# Ljunggren Non-Square Rankin Bucket Bounds for `B = 331` (Layer 2 Helper)

Instantiates all 13 `B = 331` non-square Rankin buckets
(`r ∈ {3, 5, 7, 11, 13, 17, 23, 29, 41, 47, 53, 89, 113}`) via
`rankin_bucket_sum_le_non_square` in `Quasiperfect.SmoothnessBHVLjunggrenBuckets`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.SmoothnessBHVLjunggren

open UALBF

private lemma rho_spec_of_nat_pow_1e5 {q a num d : ℕ}
    (h : 100000 ^ d ≤ q ^ a * num ^ d) :
    (1 : ℚ) ≤ (q : ℚ) ^ a * ((num : ℚ) / 100000) ^ d := by
  rw [div_pow, mul_div_assoc', one_le_div (by positivity : (0 : ℚ) < (100000 : ℚ) ^ d)]
  exact_mod_cast h

private lemma rho_spec_of_nat_pow_1e6 {q a num d : ℕ}
    (h : (10 ^ 6) ^ d ≤ q ^ a * num ^ d) :
    (1 : ℚ) ≤ (q : ℚ) ^ a * ((num : ℚ) / (10 ^ 6)) ^ d := by
  rw [div_pow, mul_div_assoc', one_le_div (by positivity : (0 : ℚ) < ((10 ^ 6 : ℚ)) ^ d)]
  exact_mod_cast h

lemma bucket331_ns_r3_no3_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 4194307 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ ({19, 43, 67, 73, 97, 139, 163, 193, 211, 241, 283, 307, 313} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 551611 / (10 ^ 7) := by
  let D : Finset ℕ := {19, 43, 67, 73, 97, 139, 163, 193, 211, 241, 283, 307, 313}
  let ρ : ℕ → ℚ := fun q => match q with
    | 19 => 506878 / (10 ^ 6) | 43 => 419804 / (10 ^ 6) | 67 => 378965 / (10 ^ 6) | 73 => 371538 / (10 ^ 6) | 97 => 347948 / (10 ^ 6) | 139 => 320228 / (10 ^ 6) | 163 => 308671 / (10 ^ 6) | 193 => 296869 / (10 ^ 6) | 211 => 290822 / (10 ^ 6) | 241 => 282036 / (10 ^ 6) | 283 => 271772 / (10 ^ 6) | 307 => 266714 / (10 ^ 6) | 313 => 265525 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 3) (a := 6) (b := 13) (P_cut := 4194307)
    (C_num := 27162) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 13 * (4194307 + 1) ^ 6 ≤ 27162 ^ 13 * (4194307 - 1) ^ 13)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 19 ^ 6 * 506878 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ (42 + 1) ^ 6 * 419804 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 67 ^ 6 * 378965 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 73 ^ 6 * 371538 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 97 ^ 6 * 347948 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 139 ^ 6 * 320228 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 163 ^ 6 * 308671 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 193 ^ 6 * 296869 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 211 ^ 6 * 290822 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 241 ^ 6 * 282036 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 283 ^ 6 * 271772 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 307 ^ 6 * 266714 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 313 ^ 6 * 265525 ^ 26)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r3_all_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 4194307 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 2)).primeFactors, q ∈ ({3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241, 283, 307, 313} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 2)).factorization 3 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 990334 / (10 ^ 7) := by
  let D : Finset ℕ := {3, 19, 43, 67, 73, 97, 139, 163, 193, 211, 241, 283, 307, 313}
  let ρ : ℕ → ℚ := fun q => match q with
    | 3 => 776060 / (10 ^ 6) | 19 => 506878 / (10 ^ 6) | 43 => 419804 / (10 ^ 6) | 67 => 378965 / (10 ^ 6) | 73 => 371538 / (10 ^ 6) | 97 => 347948 / (10 ^ 6) | 139 => 320228 / (10 ^ 6) | 163 => 308671 / (10 ^ 6) | 193 => 296869 / (10 ^ 6) | 211 => 290822 / (10 ^ 6) | 241 => 282036 / (10 ^ 6) | 283 => 271772 / (10 ^ 6) | 307 => 266714 / (10 ^ 6) | 313 => 265525 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 3) (a := 6) (b := 13) (P_cut := 4194307)
    (C_num := 27162) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 13 * (4194307 + 1) ^ 6 ≤ 27162 ^ 13 * (4194307 - 1) ^ 13)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 3 ^ 6 * 776060 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 19 ^ 6 * 506878 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ (42 + 1) ^ 6 * 419804 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 67 ^ 6 * 378965 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 73 ^ 6 * 371538 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 97 ^ 6 * 347948 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 139 ^ 6 * 320228 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 163 ^ 6 * 308671 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 193 ^ 6 * 296869 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 211 ^ 6 * 290822 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 241 ^ 6 * 282036 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 283 ^ 6 * 271772 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 307 ^ 6 * 266714 ^ 26)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 26 ≤ 313 ^ 6 * 265525 ^ 26)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r5_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 8388611 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 4)).primeFactors, q ∈ ({11, 41, 131, 211, 241, 251, 281} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 4)).factorization 5 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 791829 / (10 ^ 7) := by
  let D : Finset ℕ := {11, 41, 131, 211, 241, 251, 281}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 804134 / (10 ^ 6) | 41 => 713483 / (10 ^ 6) | 131 => 641979 / (10 ^ 6) | 211 => 614755 / (10 ^ 6) | 241 => 607370 / (10 ^ 6) | 251 => 605129 / (10 ^ 6) | 281 => 598950 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 5) (a := 4) (b := 11) (P_cut := 8388611)
    (C_num := 3927) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 11 * (8388611 + 1) ^ 4 ≤ 3927 ^ 11 * (8388611 - 1) ^ 11)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 44 ≤ 11 ^ 4 * 804134 ^ 44)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 44 ≤ 41 ^ 4 * 713483 ^ 44)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 44 ≤ 131 ^ 4 * 641979 ^ 44)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 44 ≤ 211 ^ 4 * 614755 ^ 44)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 44 ≤ 241 ^ 4 * 607370 ^ 44)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 44 ≤ 251 ^ 4 * 605129 ^ 44)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 44 ≤ 281 ^ 4 * 598950 ^ 44)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r7_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 1048579 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 6)).primeFactors, q ∈ ({43, 113, 211, 281} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 6)).factorization 7 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 255159 / (10 ^ 7) := by
  let D : Finset ℕ := {43, 113, 211, 281}
  let ρ : ℕ → ℚ := fun q => match q with
    | 43 => 842853 / (10 ^ 6) | 113 => 806638 / (10 ^ 6) | 211 => 784063 / (10 ^ 6) | 281 => 773919 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 7) (a := 3) (b := 11) (P_cut := 1048579)
    (C_num := 4182) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 11 * (1048579 + 1) ^ 3 ≤ 4182 ^ 11 * (1048579 - 1) ^ 11)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 66 ≤ (42 + 1) ^ 3 * 842853 ^ 66)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 66 ≤ 113 ^ 3 * 806638 ^ 66)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 66 ≤ 211 ^ 3 * 784063 ^ 66)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 66 ≤ 281 ^ 3 * 773919 ^ 66)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r11_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 10)).primeFactors, q ∈ ({11, 67, 89} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 10)).factorization 11 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 105594 / (10 ^ 7) := by
  let D : Finset ℕ := {11, 67, 89}
  let ρ : ℕ → ℚ := fun q => match q with
    | 11 => 963782 / (10 ^ 6) | 67 => 937361 / (10 ^ 6) | 89 => 933275 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 11) (a := 2) (b := 13) (P_cut := 262147)
    (C_num := 2601) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 13 * (262147 + 1) ^ 2 ≤ 2601 ^ 13 * (262147 - 1) ^ 13)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 130 ≤ 11 ^ 2 * 963782 ^ 130)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 130 ≤ 67 ^ 2 * 937361 ^ 130)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 130 ≤ 89 ^ 2 * 933275 ^ 130)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r13_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 12)).primeFactors, q ∈ ({131, 313} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 12)).factorization 13 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 44288 / (10 ^ 7) := by
  let D : Finset ℕ := {131, 313}
  let ρ : ℕ → ℚ := fun q => match q with
    | 131 => 939411 / (10 ^ 6) | 313 => 928979 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 13) (a := 2) (b := 13) (P_cut := 262147)
    (C_num := 2601) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 13 * (262147 + 1) ^ 2 ≤ 2601 ^ 13 * (262147 - 1) ^ 13)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 156 ≤ 131 ^ 2 * 939411 ^ 156)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 156 ≤ 313 ^ 2 * 928979 ^ 156)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r17_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 16)).primeFactors, q ∈ ({17, 137, 307} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 16)).factorization 17 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 179686 / (10 ^ 7) := by
  let D : Finset ℕ := {17, 137, 307}
  let ρ : ℕ → ℚ := fun q => match q with
    | 17 => 973126 / (10 ^ 6) | 137 => 953795 / (10 ^ 6) | 307 => 946423 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 17) (a := 2) (b := 13) (P_cut := 262147)
    (C_num := 2601) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 13 * (262147 + 1) ^ 2 ≤ 2601 ^ 13 * (262147 - 1) ^ 13)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 208 ≤ 17 ^ 2 * 973126 ^ 208)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 208 ≤ 137 ^ 2 * 953795 ^ 208)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 208 ≤ 307 ^ 2 * 946423 ^ 208)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r23_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 22)).primeFactors, q ∈ ({139} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 22)).factorization 23 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 10255 / (10 ^ 7) := by
  let D : Finset ℕ := {139}
  let ρ : ℕ → ℚ := fun q => match q with
    | 139 => 979817 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 23) (a := 1) (b := 11) (P_cut := 65539)
    (C_num := 4182) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 11 * (65539 + 1) ^ 1 ≤ 4182 ^ 11 * (65539 - 1) ^ 11)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 242 ≤ 139 ^ 1 * 979817 ^ 242)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r29_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 1048579 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 28)).primeFactors, q ∈ ({59, 233} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 28)).factorization 29 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 91161 / (10 ^ 7) := by
  let D : Finset ℕ := {59, 233}
  let ρ : ℕ → ℚ := fun q => match q with
    | 59 => 979412 / (10 ^ 6) | 233 => 972572 / (10 ^ 6) | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 29) (a := 1) (b := 7) (P_cut := 1048579)
    (C_num := 692) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 7 * (1048579 + 1) ^ 1 ≤ 692 ^ 7 * (1048579 - 1) ^ 7)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 196 ≤ 59 ^ 1 * 979412 ^ 196)
      · exact rho_spec_of_nat_pow_1e6 (by decide : (10 ^ 6) ^ 196 ≤ 233 ^ 1 * 972572 ^ 196)
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r41_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 40)).primeFactors, q ∈ ({41, 83} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 40)).factorization 41 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 62337 / (10 ^ 7) := by
  let D : Finset ℕ := {41, 83}
  let ρ : ℕ → ℚ := fun q => match q with
    | 41 => 99160 / 100000 | 83 => 99001 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 41) (a := 1) (b := 11) (P_cut := 65539)
    (C_num := 4182) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 11 * (65539 + 1) ^ 1 ≤ 4182 ^ 11 * (65539 - 1) ^ 11)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_of_nat_pow_1e5
        rw [show (11 * (41 - 1) : ℕ) = 40 * 11 by rfl, pow_mul, pow_mul]; decide
      · apply rho_spec_of_nat_pow_1e5
        rw [show (11 * (41 - 1) : ℕ) = 40 * 11 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r47_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 46)).primeFactors, q ∈ ({283} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 46)).factorization 47 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 18750 / (10 ^ 7) := by
  let D : Finset ℕ := {283}
  let ρ : ℕ → ℚ := fun q => match q with
    | 283 => 98891 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 47) (a := 1) (b := 11) (P_cut := 65539)
    (C_num := 4182) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 11 * (65539 + 1) ^ 1 ≤ 4182 ^ 11 * (65539 - 1) ^ 11)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      apply rho_spec_of_nat_pow_1e5
      rw [show (11 * (47 - 1) : ℕ) = 46 * 11 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r53_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 65539 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 52)).primeFactors, q ∈ ({107} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 52)).factorization 53 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 25615 / (10 ^ 7) := by
  let D : Finset ℕ := {107}
  let ρ : ℕ → ℚ := fun q => match q with
    | 107 => 99187 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 53) (a := 1) (b := 11) (P_cut := 65539)
    (C_num := 4182) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 11 * (65539 + 1) ^ 1 ≤ 4182 ^ 11 * (65539 - 1) ^ 11)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by fin_cases hq; norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      apply rho_spec_of_nat_pow_1e5
      rw [show (11 * (53 - 1) : ℕ) = 52 * 11 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r89_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 88)).primeFactors, q ∈ ({89, 179} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 88)).factorization 89 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 32911 / (10 ^ 7) := by
  let D : Finset ℕ := {89, 179}
  let ρ : ℕ → ℚ := fun q => match q with
    | 89 => 99576 / 100000 | 179 => 99510 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 89) (a := 1) (b := 12) (P_cut := 262147)
    (C_num := 1079) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 12 * (262147 + 1) ^ 1 ≤ 1079 ^ 12 * (262147 - 1) ^ 12)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_of_nat_pow_1e5
        rw [show (12 * (89 - 1) : ℕ) = 88 * 12 by rfl, pow_mul, pow_mul]; decide
      · apply rho_spec_of_nat_pow_1e5
        rw [show (12 * (89 - 1) : ℕ) = 88 * 12 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ])

lemma bucket331_ns_r113_le {S : Finset ℕ}
    (hS_prime : ∀ p ∈ S, p.Prime) (hS_ge : ∀ p ∈ S, 262147 ≤ p)
    (hS_smooth : ∀ p ∈ S, ∀ q ∈ (sigma (p ^ 112)).primeFactors, q ∈ ({113, 227} : Finset ℕ))
    (hS_cap : ∀ p ∈ S, (sigma (p ^ 112)).factorization 113 ≤ 1) :
    ∑ p ∈ S, (1 : ℚ) / ((p : ℚ) - 1) ≤ 40140 / (10 ^ 7) := by
  let D : Finset ℕ := {113, 227}
  let ρ : ℕ → ℚ := fun q => match q with
    | 113 => 99649 / 100000 | 227 => 99598 / 100000 | _ => 0
  have h := rankin_bucket_sum_le_non_square (r := 113) (a := 1) (b := 12) (P_cut := 262147)
    (C_num := 1079) (C_den := 10 ^ 8) (D := D) (S := S) (ρ := ρ)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide : (10 ^ 8) ^ 12 * (262147 + 1) ^ 1 ≤ 1079 ^ 12 * (262147 - 1) ^ 12)
    hS_prime hS_ge hS_smooth hS_cap
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by fin_cases hq <;> norm_num [ρ])
    (fun q hq => by
      fin_cases hq
      · apply rho_spec_of_nat_pow_1e5
        rw [show (12 * (113 - 1) : ℕ) = 112 * 12 by rfl, pow_mul, pow_mul]; decide
      · apply rho_spec_of_nat_pow_1e5
        rw [show (12 * (113 - 1) : ℕ) = 112 * 12 by rfl, pow_mul, pow_mul]; decide
    )
  exact le_trans h (by norm_num [D, ρ])

end UALBF.QPN.SmoothnessBHVLjunggren
