import Quasiperfect.ABCBridge
import QuasiperfectCerts.AnalyticalLowerBoundCert
import QuasiperfectCerts.ValuationOrderCert

/-!
# Certified Conditional ABC Smoothness & Non-Existence Bounds (Layer 3)

Composes the Layer 2 Cattaneo primorial and parameterized ABC composition theorems in
`Quasiperfect/ABCBridge` with the live Layer 3 unconditional and coprime-3 analytical
lower bounds in `QuasiperfectCerts/AnalyticalLowerBoundCert.lean`
(`qpn_lower_bound_unconditional ≥ 1.1971 × 10^32`,
`qpn_lower_bound_coprime_3 ≥ 9.5082 × 10^42`).

Every theorem in this module is explicitly parameterized by `ABCConjectureStatement ε K`,
tagged `@[ualbf_conjectural_theorem]`, and strictly separated from unconditional
`@[ualbf_core_theorem]` results.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.ABCBridge

open UALBF
open NumberTheory.ABCConjecture
open UALBF.QPN.LargestPrimeFactor
open UALBF.QPN.AnalyticalLowerBound

/-! ### Part 1: Conditional Smoothness Lower Bounds on `P^+(2N + 1)` -/

/-- Unconditional-floor conditional smoothness bound under `ABCConjectureStatement (1 / 10) 1`:
    composing `qpn_lower_bound_unconditional` (`N ≥ 1.1971 × 10^32`) with the Cattaneo mod-8
    primorial `cattaneoPrimorialBool 82` proves `83 ≤ largestPrimeFactor (2 * N + 1)`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_unconditional_largestPrimeFactor_sigma_ge_83
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_abc : ABCConjectureStatement (1 / 10) 1) :
    83 ≤ largestPrimeFactor (2 * N + 1) := by
  have h_lb := qpn_lower_bound_unconditional h_qpn
  have hnum : (1 + (1 / 10 : ℚ)).num.natAbs = 11 := by norm_num
  have hden : (1 + (1 / 10 : ℚ)).den = 10 := by norm_num
  have h_gt : 82 < largestPrimeFactor (2 * N + 1) := by
    apply qpn_abc_largestPrimeFactor_sigma_gt_of_nat_ineq h_qpn h_lb h_abc
      (by norm_num) (by norm_num)
    rw [hnum, hden]
    decide
  omega

/-- Corollary of `qpn_abc_unconditional_largestPrimeFactor_sigma_ge_83`:
    `73 ≤ largestPrimeFactor (2 * N + 1)` under `ABCConjectureStatement (1 / 10) 1`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_unconditional_largestPrimeFactor_sigma_ge_73
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_abc : ABCConjectureStatement (1 / 10) 1) :
    73 ≤ largestPrimeFactor (2 * N + 1) := by
  have h := qpn_abc_unconditional_largestPrimeFactor_sigma_ge_83 h_qpn h_abc
  omega

/-- Coprime-3 conditional smoothness bound under `ABCConjectureStatement (1 / 100) 1`:
    composing `qpn_lower_bound_coprime_3` (`N ≥ 9.5082 × 10^42`) with the Cattaneo mod-8
    primorial `cattaneoPrimorialBool 112` proves `113 ≤ largestPrimeFactor (2 * N + 1)`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_coprime_3_largestPrimeFactor_sigma_ge_113
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_cop3 : N.gcd 3 = 1)
    (h_abc : ABCConjectureStatement (1 / 100) 1) :
    113 ≤ largestPrimeFactor (2 * N + 1) := by
  have h_lb := qpn_lower_bound_coprime_3 h_qpn h_cop3
  have hnum : (1 + (1 / 100 : ℚ)).num.natAbs = 101 := by norm_num
  have hden : (1 + (1 / 100 : ℚ)).den = 100 := by norm_num
  have h_gt : 112 < largestPrimeFactor (2 * N + 1) := by
    apply qpn_abc_largestPrimeFactor_sigma_gt_of_nat_ineq h_qpn h_lb h_abc
      (by norm_num) (by norm_num)
    rw [hnum, hden]
    decide
  omega

/-! ### Part 2: Explicit `K`-Threshold Conditional Non-Existence Theorems -/

/-- Conditional non-existence of 4-full quasiperfect numbers with squarefull `σ(N)`
    under `ABCConjectureStatement (1 / 10) K` for all `0 < K ≤ 261821`
    (sharpening the `4.3823 × 10^29` baseline `K ≤ 98090` via `qpn_lower_bound_unconditional`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_four_full_squarefull_sigma_not_exists_eps_1_10
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_4full : IsFourFull N)
    (h_sqf : IsSquarefull (sigma N))
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 10) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 261821) :
    False := by
  have h_lb := qpn_lower_bound_unconditional h_qpn
  have hnum : (1 + (1 / 10 : ℚ)).num.natAbs = 11 := by norm_num
  have hden : (1 + (1 / 10 : ℚ)).den = 10 := by norm_num
  apply qpn_abc_four_full_squarefull_sigma_not_exists_of_K_le
    (K_max := 261821) h_qpn h_4full h_sqf h_lb h_abc (by norm_num) hK_pos
    (by exact_mod_cast hK_le)
  · rw [hnum, hden]
    decide
  · rw [hnum, hden]
    decide

/-- Conditional non-existence of 4-full quasiperfect numbers with squarefull `σ(N)`
    under `ABCConjectureStatement (1 / 5) K` for all `0 < K ≤ 926`
    (sharpening the `4.3823 × 10^29` baseline `K ≤ 528` via `qpn_lower_bound_unconditional`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_four_full_squarefull_sigma_not_exists_eps_1_5
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_4full : IsFourFull N)
    (h_sqf : IsSquarefull (sigma N))
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 5) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 926) :
    False := by
  have h_lb := qpn_lower_bound_unconditional h_qpn
  have hnum : (1 + (1 / 5 : ℚ)).num.natAbs = 6 := by norm_num
  have hden : (1 + (1 / 5 : ℚ)).den = 5 := by norm_num
  apply qpn_abc_four_full_squarefull_sigma_not_exists_of_K_le
    (K_max := 926) h_qpn h_4full h_sqf h_lb h_abc (by norm_num) hK_pos
    (by exact_mod_cast hK_le)
  · rw [hnum, hden]
    decide
  · rw [hnum, hden]
    decide

/-- Conditional non-existence of `(1, 1/3)`-powerful quasiperfect numbers
    under `ABCConjectureStatement (1 / 10) K` for all `0 < K ≤ 340`
    (sharpening the `4.3823 × 10^29` baseline `K ≤ 213` via `qpn_lower_bound_unconditional`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_powerful_1_1_3_not_exists_eps_1_10
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_pow : IsAlphaBetaPowerful N 1 1 1 3)
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 10) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 340) :
    False := by
  have h_lb := qpn_lower_bound_unconditional h_qpn
  have hnum : (1 + (1 / 10 : ℚ)).num.natAbs = 11 := by norm_num
  have hden : (1 + (1 / 10 : ℚ)).den = 10 := by norm_num
  apply qpn_abc_powerful_not_exists_of_K_le
    (K_max := 340) h_qpn h_pow h_lb h_abc (by norm_num) hK_pos
    (by exact_mod_cast hK_le)
  · rw [hnum, hden]
    decide
  · rw [hnum, hden]
    decide

/-! ### Part 3: Conditional `k`-Full `σ(N)` Non-Existence Thresholds (`ε = 1/10`) -/

/-- Conditional non-existence of quasiperfect numbers with 3-full `σ(N)` under
    `ABCConjectureStatement (1 / 10) K` for all `0 < K ≤ 340`, composing
    `qpn_lower_bound_unconditional` (`N ≥ 1.1971 × 10^32`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_three_full_sigma_not_exists_eps_1_10
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3full : IsKFull 3 (sigma N))
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 10) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 340) :
    False := by
  have h_lb := qpn_lower_bound_unconditional h_qpn
  have hnum : (1 + (1 / 10 : ℚ)).num.natAbs = 11 := by norm_num
  have hden : (1 + (1 / 10 : ℚ)).den = 10 := by norm_num
  apply qpn_abc_kfull_sigma_not_exists_of_K_le
    (K_max := 340) h_qpn h_3full h_lb h_abc (by norm_num) hK_pos
    (by exact_mod_cast hK_le)
  · rw [hnum, hden]; decide
  · rw [hnum, hden]; decide

/-- Corollary of `qpn_abc_three_full_sigma_not_exists_eps_1_10` covering `0 < K ≤ 57`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_three_full_sigma_not_exists_eps_1_10_K_57
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3full : IsKFull 3 (sigma N))
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 10) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 57) :
    False :=
  qpn_abc_three_full_sigma_not_exists_eps_1_10 h_qpn h_3full h_abc hK_pos (by linarith)

/-- Conditional non-existence of quasiperfect numbers with `gcd(N, 3) = 1` and 3-full `σ(N)`
    under `ABCConjectureStatement (1 / 10) K` for all `0 < K ≤ 2760`, composing
    `qpn_lower_bound_coprime_3` (`N ≥ 9.5082 × 10^42`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_coprime_3_three_full_sigma_not_exists_eps_1_10
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_cop3 : N.gcd 3 = 1)
    (h_3full : IsKFull 3 (sigma N))
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 10) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 2760) :
    False := by
  have h_lb := qpn_lower_bound_coprime_3 h_qpn h_cop3
  have hnum : (1 + (1 / 10 : ℚ)).num.natAbs = 11 := by norm_num
  have hden : (1 + (1 / 10 : ℚ)).den = 10 := by norm_num
  apply qpn_abc_kfull_sigma_not_exists_of_K_le
    (K_max := 2760) h_qpn h_3full h_lb h_abc (by norm_num) hK_pos
    (by exact_mod_cast hK_le)
  · rw [hnum, hden]; decide
  · rw [hnum, hden]; decide

/-- Corollary of `qpn_abc_coprime_3_three_full_sigma_not_exists_eps_1_10` covering `0 < K ≤ 1995`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_coprime_3_three_full_sigma_not_exists_eps_1_10_K_1995
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_cop3 : N.gcd 3 = 1)
    (h_3full : IsKFull 3 (sigma N))
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 10) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 1995) :
    False :=
  qpn_abc_coprime_3_three_full_sigma_not_exists_eps_1_10 h_qpn h_cop3 h_3full h_abc hK_pos
    (by linarith)

/-- Conditional non-existence of quasiperfect numbers with 4-full `σ(N)` under
    `ABCConjectureStatement (1 / 10) K` for all `0 < K ≤ 316802`, composing
    `qpn_lower_bound_unconditional` (`N ≥ 1.1971 × 10^32`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_four_full_sigma_not_exists_eps_1_10
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_4full_sig : IsKFull 4 (sigma N))
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 10) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 316802) :
    False := by
  have h_lb := qpn_lower_bound_unconditional h_qpn
  have hnum : (1 + (1 / 10 : ℚ)).num.natAbs = 11 := by norm_num
  have hden : (1 + (1 / 10 : ℚ)).den = 10 := by norm_num
  apply qpn_abc_kfull_sigma_not_exists_of_K_le
    (K_max := 316802) h_qpn h_4full_sig h_lb h_abc (by norm_num) hK_pos
    (by exact_mod_cast hK_le)
  · rw [hnum, hden]; decide
  · rw [hnum, hden]; decide

/-- Corollary of `qpn_abc_four_full_sigma_not_exists_eps_1_10` covering `0 < K ≤ 7446`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_four_full_sigma_not_exists_eps_1_10_K_7446
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_4full_sig : IsKFull 4 (sigma N))
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 10) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 7446) :
    False :=
  qpn_abc_four_full_sigma_not_exists_eps_1_10 h_qpn h_4full_sig h_abc hK_pos (by linarith)

/-! ### Part 4: Conditional 4-Full Squarefree-Core Lower Bounds (`ε = 1/10, K = 1`) -/

/-- Conditional lower bound on the squarefree core `s` of `2 * N + 1 = s * y^2` for any
    4-full quasiperfect number `N` under `ABCConjectureStatement (1 / 10) 1`, composing
    `qpn_lower_bound_unconditional` (`N ≥ 1.1971 × 10^32`) to prove `7094461917 ≤ s`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_four_full_squarefree_core_ge_7094461917_eps_1_10
    {N s y : ℕ} (h_qpn : IsQuasiperfect N) (h_4full : IsFourFull N)
    (h_core : 2 * N + 1 = s * y ^ 2)
    (h_abc : ABCConjectureStatement (1 / 10) 1) :
    7094461917 ≤ s := by
  have h_lb := qpn_lower_bound_unconditional h_qpn
  have hnum : (1 + (1 / 10 : ℚ)).num.natAbs = 11 := by norm_num
  have hden : (1 + (1 / 10 : ℚ)).den = 10 := by norm_num
  apply qpn_abc_four_full_squarefree_core_ge_of_lower_bound h_qpn h_4full h_core h_lb
    h_abc (by norm_num) (by norm_num)
  rw [hnum, hden]
  decide

/-- Corollary of `qpn_abc_four_full_squarefree_core_ge_7094461917_eps_1_10` proving
    `7751460 ≤ s` under `ABCConjectureStatement (1 / 10) 1`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_four_full_squarefree_core_ge_7751460_eps_1_10
    {N s y : ℕ} (h_qpn : IsQuasiperfect N) (h_4full : IsFourFull N)
    (h_core : 2 * N + 1 = s * y ^ 2)
    (h_abc : ABCConjectureStatement (1 / 10) 1) :
    7751460 ≤ s := by
  have h := qpn_abc_four_full_squarefree_core_ge_7094461917_eps_1_10 h_qpn h_4full h_core h_abc
  omega

/-- Coprime-15 conditional smoothness bound under `ABCConjectureStatement (1 / 100) 1`:
    `313 ≤ largestPrimeFactor (2 * N + 1)`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_coprime_15_largestPrimeFactor_sigma_ge_313
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_cop15 : N.gcd 15 = 1)
    (h_abc : ABCConjectureStatement (1 / 100) 1) :
    313 ≤ largestPrimeFactor (2 * N + 1) :=
  qpn_abc_coprime_15_largestPrimeFactor_sigma_ge_313_of_cert
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid h_qpn h_cop15 h_abc

/-- Coprime-15 conditional non-existence of quasiperfect numbers with 3-full `σ(N)` under
    `ABCConjectureStatement (1 / 10) K` for all `0 < K ≤ 5944787848`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_coprime_15_three_full_sigma_not_exists_eps_1_10
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_cop15 : N.gcd 15 = 1)
    (h_3full : IsKFull 3 (sigma N))
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 10) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 5944787848) :
    False :=
  qpn_abc_coprime_15_three_full_sigma_not_exists_eps_1_10_of_cert
    UALBF.QPN.ValuationOrderCert.improvedPrimeFloorTable_valid
    h_qpn h_cop15 h_3full h_abc hK_pos hK_le

end UALBF.QPN.ABCBridge
