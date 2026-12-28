import Quasiperfect.PeriodicValuation.SmallPrimes

/-!
# Periodic Valuation Congruences (`d ≤ 31`) for Primes `p ∈ {23, 29, 31, 37, 41, 43}`

Completes the `d ≤ 31` periodic exponent-congruence screen across all 13 odd
primes `p ≤ 43`, proving exact CRT survival-cardinality theorems for each prime
and the combined 13-prime reduction (`≈ 62,345.39×` over Cattaneo mod-8 base,
`≈ 818.29×` tighter than the 6-prime `d ≤ 13` screen).
-/

namespace UALBF.QPN.PeriodicValuation

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation

/-- Periodic congruence rule (`d ≤ 31`) for `p = 23` modulo `9048522`:
    `2 ∣ v_23(N)` and `(v_23(N) + 1) % d ≠ 0` for `d ∈ [3, 7, 17, 19, 23, 29]`. -/
@[ualbf_core_theorem]
theorem val_23_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 23 ∈ N.primeFactors) :
    N.factorization 23 % 2 = 0 ∧
      ∀ d ∈ ([3, 7, 17, 19, 23, 29] : List ℕ), (N.factorization 23 + 1) % d ≠ 0 := by
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 23
  refine ⟨by omega, ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 7)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 29)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 103)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 63877469)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 461)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 1741)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_23_d31`: `2128896` of `9048522` classes. -/
@[ualbf_core_theorem]
theorem val_23_d31_survival_card :
    ((Finset.range 9048522).filter (fun r =>
      r % 2 = 0 ∧ ∀ d ∈ ([3, 7, 17, 19, 23, 29] : List ℕ), (r + 1) % d ≠ 0)).card =
      2128896 := by
  have h := card_crt_list_succ_ne_zero [3, 7, 17, 19, 23, 29] 2 (by decide)
    (fun r => r % 2 = 0) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 2 * ([3, 7, 17, 19, 23, 29] : List ℕ).prod = 9048522 := by decide
  have h2 : ((Finset.range 2).filter (fun r => r % 2 = 0)).card *
      (([3, 7, 17, 19, 23, 29] : List ℕ).map (fun d => d - 1)).prod = 2128896 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 29` modulo `34880085240`:
    `v_29(N) % 8 ∈ {0, 6}` and `(v_29(N) + 1) % d ≠ 0` for
    `d ∈ [3, 5, 7, 11, 13, 17, 19, 29, 31]`. -/
@[ualbf_core_theorem]
theorem val_29_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 29 ∈ N.primeFactors) :
    (N.factorization 29 % 8 = 0 ∨ N.factorization 29 % 8 = 6) ∧
      ∀ d ∈ ([3, 5, 7, 11, 13, 17, 19, 29, 31] : List ℕ), (N.factorization 29 + 1) % d ≠ 0 := by
  refine ⟨qpn_exp_mod8_5 h_qpn hp (by decide), ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 13)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 732541)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_dvd_sub_one_mod h_qpn hp (q := 7)
      (by norm_num) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 23)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 4748492087)
      prime_p29_d13 (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 3911)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 157193380600163813309)
      prime_p29_d19 (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 58320973)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 36767)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_29_d31`: `2786918400` of `34880085240` classes. -/
@[ualbf_core_theorem]
theorem val_29_d31_survival_card :
    ((Finset.range 34880085240).filter (fun r =>
      (r % 8 = 0 ∨ r % 8 = 6) ∧
        ∀ d ∈ ([3, 5, 7, 11, 13, 17, 19, 29, 31] : List ℕ), (r + 1) % d ≠ 0)).card =
      2786918400 := by
  have h := card_crt_list_succ_ne_zero [3, 5, 7, 11, 13, 17, 19, 29, 31] 8 (by decide)
    (fun r => r % 8 = 0 ∨ r % 8 = 6) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 8 * ([3, 5, 7, 11, 13, 17, 19, 29, 31] : List ℕ).prod = 34880085240 := by decide
  have h2 : ((Finset.range 8).filter (fun r => r % 8 = 0 ∨ r % 8 = 6)).card *
      (([3, 5, 7, 11, 13, 17, 19, 29, 31] : List ℕ).map (fun d => d - 1)).prod =
      2786918400 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 31` modulo `953810`:
    `2 ∣ v_31(N)` and `(v_31(N) + 1) % d ≠ 0` for `d ∈ [5, 11, 13, 23, 29]`. -/
@[ualbf_core_theorem]
theorem val_31_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 31 ∈ N.primeFactors) :
    N.factorization 31 % 2 = 0 ∧
      ∀ d ∈ ([5, 11, 13, 23, 29] : List ℕ), (N.factorization 31 + 1) % d ≠ 0 := by
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 31
  refine ⟨by omega, ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_dvd_sub_one_mod h_qpn hp (q := 5)
      (by norm_num) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 23)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 42407)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 1509997)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 349)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_31_d31`: `295680` of `953810` classes. -/
@[ualbf_core_theorem]
theorem val_31_d31_survival_card :
    ((Finset.range 953810).filter (fun r =>
      r % 2 = 0 ∧ ∀ d ∈ ([5, 11, 13, 23, 29] : List ℕ), (r + 1) % d ≠ 0)).card =
      295680 := by
  have h := card_crt_list_succ_ne_zero [5, 11, 13, 23, 29] 2 (by decide)
    (fun r => r % 2 = 0) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 2 * ([5, 11, 13, 23, 29] : List ℕ).prod = 953810 := by decide
  have h2 : ((Finset.range 2).filter (fun r => r % 2 = 0)).card *
      (([5, 11, 13, 23, 29] : List ℕ).map (fun d => d - 1)).prod = 295680 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 37` modulo `25878772920`:
    `v_37(N) % 8 ∈ {0, 6}` and `(v_37(N) + 1) % d ≠ 0` for
    `d ∈ [3, 5, 7, 11, 13, 17, 19, 23, 29]`. -/
@[ualbf_core_theorem]
theorem val_37_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 37 ∈ N.primeFactors) :
    (N.factorization 37 % 8 = 0 ∨ N.factorization 37 % 8 = 6) ∧
      ∀ d ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ), (N.factorization 37 + 1) % d ≠ 0 := by
  refine ⟨qpn_exp_mod8_5 h_qpn hp (by decide), ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 7)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 4271)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 71)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 2663)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 6765811783780036261)
      prime_p37_d13 (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 613)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 3933538789573170812717)
      prime_p37_d19 (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 47)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 38629)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_37_d31`: `2043740160` of `25878772920` classes. -/
@[ualbf_core_theorem]
theorem val_37_d31_survival_card :
    ((Finset.range 25878772920).filter (fun r =>
      (r % 8 = 0 ∨ r % 8 = 6) ∧
        ∀ d ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ), (r + 1) % d ≠ 0)).card =
      2043740160 := by
  have h := card_crt_list_succ_ne_zero [3, 5, 7, 11, 13, 17, 19, 23, 29] 8 (by decide)
    (fun r => r % 8 = 0 ∨ r % 8 = 6) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 8 * ([3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).prod = 25878772920 := by decide
  have h2 : ((Finset.range 8).filter (fun r => r % 8 = 0 ∨ r % 8 = 6)).card *
      (([3, 5, 7, 11, 13, 17, 19, 23, 29] : List ℕ).map (fun d => d - 1)).prod =
      2043740160 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 41` modulo `267413986840`:
    `v_41(N) % 8 ∈ {0, 2}` and `(v_41(N) + 1) % d ≠ 0` for
    `d ∈ [5, 7, 11, 13, 17, 19, 23, 29, 31]`. -/
@[ualbf_core_theorem]
theorem val_41_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 41 ∈ N.primeFactors) :
    (N.factorization 41 % 8 = 0 ∨ N.factorization 41 % 8 = 2) ∧
      ∀ d ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), (N.factorization 41 + 1) % d ≠ 0 := by
  refine ⟨qpn_exp_mod8_1 h_qpn hp (by decide), ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_dvd_sub_one_mod h_qpn hp (q := 5)
      (by norm_num) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 113229229)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 23)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 11831)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 201815909)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 12541)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 28429)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 349)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 373)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_41_d31`: `30656102400` of `267413986840` classes. -/
@[ualbf_core_theorem]
theorem val_41_d31_survival_card :
    ((Finset.range 267413986840).filter (fun r =>
      (r % 8 = 0 ∨ r % 8 = 2) ∧
        ∀ d ∈ ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ), (r + 1) % d ≠ 0)).card =
      30656102400 := by
  have h := card_crt_list_succ_ne_zero [5, 7, 11, 13, 17, 19, 23, 29, 31] 8 (by decide)
    (fun r => r % 8 = 0 ∨ r % 8 = 2) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 8 * ([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).prod = 267413986840 := by decide
  have h2 : ((Finset.range 8).filter (fun r => r % 8 = 0 ∨ r % 8 = 2)).card *
      (([5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).map (fun d => d - 1)).prod =
      30656102400 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 43` modulo `9252012`:
    `4 ∣ v_43(N)` and `(v_43(N) + 1) % d ≠ 0` for `d ∈ [3, 7, 11, 17, 19, 31]`. -/
@[ualbf_core_theorem]
theorem val_43_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 43 ∈ N.primeFactors) :
    N.factorization 43 % 4 = 0 ∧
      ∀ d ∈ ([3, 7, 11, 17, 19, 31] : List ℕ), (N.factorization 43 + 1) % d ≠ 0 := by
  refine ⟨qpn_exp_mod8_3 h_qpn hp (by decide), ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 631)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_dvd_sub_one_mod h_qpn hp (q := 7)
      (by norm_num) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 3664405207)
      prime_p43_d11 (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 647)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 229)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 7069)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_43_d31`: `1036800` of `9252012` classes. -/
@[ualbf_core_theorem]
theorem val_43_d31_survival_card :
    ((Finset.range 9252012).filter (fun r =>
      r % 4 = 0 ∧ ∀ d ∈ ([3, 7, 11, 17, 19, 31] : List ℕ), (r + 1) % d ≠ 0)).card =
      1036800 := by
  have h := card_crt_list_succ_ne_zero [3, 7, 11, 17, 19, 31] 4 (by decide)
    (fun r => r % 4 = 0) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 4 * ([3, 7, 11, 17, 19, 31] : List ℕ).prod = 9252012 := by decide
  have h2 : ((Finset.range 4).filter (fun r => r % 4 = 0)).card *
      (([3, 7, 11, 17, 19, 31] : List ℕ).map (fun d => d - 1)).prod = 1036800 := by decide
  rw [← h1, ← h2]
  exact h

/-- Combined relative exponent-survival reduction across all 13 odd primes `p ≤ 43`
    through `d ≤ 31` relative to Cattaneo mod-8 admissibility:
    strictly exceeds `62,345.39×` (and `818.29×` over the 6-prime `d ≤ 13` screen). -/
@[ualbf_core_theorem]
theorem periodic_valuation_d31_combined_reduction :
    let surv : ℚ :=
      ((22809600 : ℚ) / 212796276 / (1 / 4)) *
      ((29030400 : ℚ) / 293109960 / (2 / 8)) *
      ((110880 : ℚ) / 289478 / (1 / 2)) *
      ((68428800 : ℚ) / 813632820 / (1 / 4)) *
      ((10218700800 : ℚ) / 114605994360 / (2 / 8)) *
      ((3065610240 : ℚ) / 24310362440 / (2 / 8)) *
      ((68428800 : ℚ) / 813632820 / (1 / 4)) *
      ((2128896 : ℚ) / 9048522 / (1 / 2)) *
      ((2786918400 : ℚ) / 34880085240 / (2 / 8)) *
      ((295680 : ℚ) / 953810 / (1 / 2)) *
      ((2043740160 : ℚ) / 25878772920 / (2 / 8)) *
      ((30656102400 : ℚ) / 267413986840 / (2 / 8)) *
      ((1036800 : ℚ) / 9252012 / (1 / 4))
    let prev6 : ℚ :=
      ((120 : ℚ) / 924 / (1 / 4)) *
      ((1920 : ℚ) / 17160 / (2 / 8)) *
      ((6 : ℚ) / 14 / (1 / 2)) *
      ((5760 : ℚ) / 60060 / (1 / 4)) *
      ((1920 : ℚ) / 17160 / (2 / 8)) *
      ((5760 : ℚ) / 60060 / (1 / 4))
    (6234539 : ℚ) / 100 < 1 / surv ∧ (81829 : ℚ) / 100 < prev6 / surv := by
  constructor <;> norm_num

end UALBF.QPN.PeriodicValuation
