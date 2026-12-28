import Quasiperfect.PeriodicValuation.Certs

/-!
# Periodic Valuation Congruences (`d ≤ 31`) for Small Odd Primes `p ∈ {3, 5, 7, 11, 13, 17, 19}`

Extends periodic exponent-congruence rules through odd-prime order `d ≤ 31` for
the first seven odd primes `p ∈ {3, 5, 7, 11, 13, 17, 19}` using pure-kernel
modular exponentiation witnesses (`qpn_not_dvd_val_succ_of_modPow_eq_one`) and
Pocklington `PrimalityCert` proofs for large cyclotomic primes (`Φ_19(11)`,
`Φ_19(19)`, `Φ_31(19)`), together with exact algebraic CRT survival-cardinality
theorems.
-/

namespace UALBF.QPN.PeriodicValuation

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation

/-- Periodic congruence rule (`d ≤ 31`) for `p = 3` modulo `212796276`:
    `4 ∣ v_3(N)` and `(v_3(N) + 1) % d ≠ 0` for `d ∈ [3, 7, 11, 17, 19, 23, 31]`. -/
@[ualbf_core_theorem]
theorem val_3_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 3 ∈ N.primeFactors) :
    N.factorization 3 % 4 = 0 ∧
      ∀ d ∈ ([3, 7, 11, 17, 19, 23, 31] : List ℕ), (N.factorization 3 + 1) % d ≠ 0 := by
  refine ⟨qpn_exp_mod8_3 h_qpn hp (by decide), ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 13)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 1093)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 23)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 1871)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 1597)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 47)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 4404047)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_3_d31`: `22809600` of `212796276` classes. -/
@[ualbf_core_theorem]
theorem val_3_d31_survival_card :
    ((Finset.range 212796276).filter (fun r =>
      r % 4 = 0 ∧ ∀ d ∈ ([3, 7, 11, 17, 19, 23, 31] : List ℕ), (r + 1) % d ≠ 0)).card =
      22809600 := by
  have h := card_crt_list_succ_ne_zero [3, 7, 11, 17, 19, 23, 31] 4 (by decide)
    (fun r => r % 4 = 0) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 4 * ([3, 7, 11, 17, 19, 23, 31] : List ℕ).prod = 212796276 := by decide
  have h2 : ((Finset.range 4).filter (fun r => r % 4 = 0)).card *
      (([3, 7, 11, 17, 19, 23, 31] : List ℕ).map (fun d => d - 1)).prod = 22809600 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 5` modulo `293109960`:
    `v_5(N) % 8 ∈ {0, 6}` and `(v_5(N) + 1) % d ≠ 0` for `d ∈ [3, 5, 11, 13, 19, 29, 31]`. -/
@[ualbf_core_theorem]
theorem val_5_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 5 ∈ N.primeFactors) :
    (N.factorization 5 % 8 = 0 ∨ N.factorization 5 % 8 = 6) ∧
      ∀ d ∈ ([3, 5, 11, 13, 19, 29, 31] : List ℕ), (N.factorization 5 + 1) % d ≠ 0 := by
  refine ⟨qpn_exp_mod8_5 h_qpn hp (by decide), ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 31)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 71)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 12207031)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 305175781)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 191)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 35671)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 1861)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_5_d31`: `29030400` of `293109960` classes. -/
@[ualbf_core_theorem]
theorem val_5_d31_survival_card :
    ((Finset.range 293109960).filter (fun r =>
      (r % 8 = 0 ∨ r % 8 = 6) ∧
        ∀ d ∈ ([3, 5, 11, 13, 19, 29, 31] : List ℕ), (r + 1) % d ≠ 0)).card =
      29030400 := by
  have h := card_crt_list_succ_ne_zero [3, 5, 11, 13, 19, 29, 31] 8 (by decide)
    (fun r => r % 8 = 0 ∨ r % 8 = 6) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 8 * ([3, 5, 11, 13, 19, 29, 31] : List ℕ).prod = 293109960 := by decide
  have h2 : ((Finset.range 8).filter (fun r => r % 8 = 0 ∨ r % 8 = 6)).card *
      (([3, 5, 11, 13, 19, 29, 31] : List ℕ).map (fun d => d - 1)).prod = 29030400 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 7` modulo `289478`:
    `2 ∣ v_7(N)` and `(v_7(N) + 1) % d ≠ 0` for `d ∈ [7, 23, 29, 31]`. -/
@[ualbf_core_theorem]
theorem val_7_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 7 ∈ N.primeFactors) :
    N.factorization 7 % 2 = 0 ∧
      ∀ d ∈ ([7, 23, 29, 31] : List ℕ), (N.factorization 7 + 1) % d ≠ 0 := by
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
  refine ⟨by omega, ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 29)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 47)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 127540261)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 311)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_7_d31`: `110880` of `289478` classes. -/
@[ualbf_core_theorem]
theorem val_7_d31_survival_card :
    ((Finset.range 289478).filter (fun r =>
      r % 2 = 0 ∧ ∀ d ∈ ([7, 23, 29, 31] : List ℕ), (r + 1) % d ≠ 0)).card =
      110880 := by
  have h := card_crt_list_succ_ne_zero [7, 23, 29, 31] 2 (by decide)
    (fun r => r % 2 = 0) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 2 * ([7, 23, 29, 31] : List ℕ).prod = 289478 := by decide
  have h2 : ((Finset.range 2).filter (fun r => r % 2 = 0)).card *
      (([7, 23, 29, 31] : List ℕ).map (fun d => d - 1)).prod = 110880 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 11` modulo `813632820`:
    `4 ∣ v_11(N)` and `(v_11(N) + 1) % d ≠ 0` for `d ∈ [3, 5, 7, 11, 13, 19, 23, 31]`. -/
@[ualbf_core_theorem]
theorem val_11_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 11 ∈ N.primeFactors) :
    N.factorization 11 % 4 = 0 ∧
      ∀ d ∈ ([3, 5, 7, 11, 13, 19, 23, 31] : List ℕ), (N.factorization 11 + 1) % d ≠ 0 := by
  refine ⟨qpn_exp_mod8_3 h_qpn hp (by decide), ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 7)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_dvd_sub_one_mod h_qpn hp (q := 5)
      (by norm_num) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 45319)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 15797)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 1093)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 6115909044841454629)
      prime_phi19_11 (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 829)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 50159)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_11_d31` and `val_19_d31`:
    `68428800` of `813632820` classes. -/
@[ualbf_core_theorem]
theorem val_11_d31_survival_card :
    ((Finset.range 813632820).filter (fun r =>
      r % 4 = 0 ∧ ∀ d ∈ ([3, 5, 7, 11, 13, 19, 23, 31] : List ℕ), (r + 1) % d ≠ 0)).card =
      68428800 := by
  have h := card_crt_list_succ_ne_zero [3, 5, 7, 11, 13, 19, 23, 31] 4 (by decide)
    (fun r => r % 4 = 0) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 4 * ([3, 5, 7, 11, 13, 19, 23, 31] : List ℕ).prod = 813632820 := by decide
  have h2 : ((Finset.range 4).filter (fun r => r % 4 = 0)).card *
      (([3, 5, 7, 11, 13, 19, 23, 31] : List ℕ).map (fun d => d - 1)).prod = 68428800 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 13` modulo `114605994360`:
    `v_13(N) % 8 ∈ {0, 6}` and `(v_13(N) + 1) % d ≠ 0` for
    `d ∈ [3, 5, 11, 13, 17, 19, 23, 29, 31]`. -/
@[ualbf_core_theorem]
theorem val_13_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 13 ∈ N.primeFactors) :
    (N.factorization 13 % 8 = 0 ∨ N.factorization 13 % 8 = 6) ∧
      ∀ d ∈ ([3, 5, 11, 13, 17, 19, 23, 29, 31] : List ℕ), (N.factorization 13 + 1) % d ≠ 0 := by
  refine ⟨qpn_exp_mod8_5 h_qpn hp (by decide), ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 61)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 30941)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 23)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 53)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 103)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 12865927)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 1381)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 1973)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 311)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_13_d31`: `10218700800` of `114605994360` classes. -/
@[ualbf_core_theorem]
theorem val_13_d31_survival_card :
    ((Finset.range 114605994360).filter (fun r =>
      (r % 8 = 0 ∨ r % 8 = 6) ∧
        ∀ d ∈ ([3, 5, 11, 13, 17, 19, 23, 29, 31] : List ℕ), (r + 1) % d ≠ 0)).card =
      10218700800 := by
  have h := card_crt_list_succ_ne_zero [3, 5, 11, 13, 17, 19, 23, 29, 31] 8 (by decide)
    (fun r => r % 8 = 0 ∨ r % 8 = 6) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 8 * ([3, 5, 11, 13, 17, 19, 23, 29, 31] : List ℕ).prod = 114605994360 := by decide
  have h2 : ((Finset.range 8).filter (fun r => r % 8 = 0 ∨ r % 8 = 6)).card *
      (([3, 5, 11, 13, 17, 19, 23, 29, 31] : List ℕ).map (fun d => d - 1)).prod =
      10218700800 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 17` modulo `24310362440`:
    `v_17(N) % 8 ∈ {0, 2}` and `(v_17(N) + 1) % d ≠ 0` for
    `d ∈ [5, 7, 13, 17, 19, 23, 29, 31]`. -/
@[ualbf_core_theorem]
theorem val_17_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 17 ∈ N.primeFactors) :
    (N.factorization 17 % 8 = 0 ∨ N.factorization 17 % 8 = 2) ∧
      ∀ d ∈ ([5, 7, 13, 17, 19, 23, 29, 31] : List ℕ), (N.factorization 17 + 1) % d ≠ 0 := by
  refine ⟨qpn_exp_mod8_1 h_qpn hp (by decide), ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 88741)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 25646167)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 2919196853)
      prime_p17_d13 (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 10949)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 229)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 47)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 6088087)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 4093)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_17_d31`: `3065610240` of `24310362440` classes. -/
@[ualbf_core_theorem]
theorem val_17_d31_survival_card :
    ((Finset.range 24310362440).filter (fun r =>
      (r % 8 = 0 ∨ r % 8 = 2) ∧
        ∀ d ∈ ([5, 7, 13, 17, 19, 23, 29, 31] : List ℕ), (r + 1) % d ≠ 0)).card =
      3065610240 := by
  have h := card_crt_list_succ_ne_zero [5, 7, 13, 17, 19, 23, 29, 31] 8 (by decide)
    (fun r => r % 8 = 0 ∨ r % 8 = 2) (fun r => by dsimp only; rw [Nat.mod_mod])
    (by decide) (by decide) (by decide)
  have h1 : 8 * ([5, 7, 13, 17, 19, 23, 29, 31] : List ℕ).prod = 24310362440 := by decide
  have h2 : ((Finset.range 8).filter (fun r => r % 8 = 0 ∨ r % 8 = 2)).card *
      (([5, 7, 13, 17, 19, 23, 29, 31] : List ℕ).map (fun d => d - 1)).prod =
      3065610240 := by decide
  rw [← h1, ← h2]
  exact h

/-- Periodic congruence rule (`d ≤ 31`) for `p = 19` modulo `813632820`:
    `4 ∣ v_19(N)` and `(v_19(N) + 1) % d ≠ 0` for `d ∈ [3, 5, 7, 11, 13, 19, 23, 31]`. -/
@[ualbf_core_theorem]
theorem val_19_d31 {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : 19 ∈ N.primeFactors) :
    N.factorization 19 % 4 = 0 ∧
      ∀ d ∈ ([3, 5, 7, 11, 13, 19, 23, 31] : List ℕ), (N.factorization 19 + 1) % d ≠ 0 := by
  refine ⟨qpn_exp_mod8_3 h_qpn hp (by decide), ?_⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 127)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 151)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 701)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 62060021)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 599)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 109912203092239643840221)
      prime_phi19_19 (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp (q := 277)
      (by norm_num) (by decide) (by decide) (by decide) (by decide)
  · exact qpn_not_dvd_val_succ_of_modPow_eq_one h_qpn hp
      (q := 243270318891483838103593381595151809701)
      prime_phi31_19 (by decide) (by decide) (by decide) (by decide)

/-- Exact CRT surviving-class cardinality for `val_19_d31`: `68428800` of `813632820` classes. -/
@[ualbf_core_theorem]
theorem val_19_d31_survival_card :
    ((Finset.range 813632820).filter (fun r =>
      r % 4 = 0 ∧ ∀ d ∈ ([3, 5, 7, 11, 13, 19, 23, 31] : List ℕ), (r + 1) % d ≠ 0)).card =
      68428800 :=
  val_11_d31_survival_card

end UALBF.QPN.PeriodicValuation
