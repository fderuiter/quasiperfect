import Quasiperfect.ABCBridge.Core
import Quasiperfect.ABCBridge.CattaneoPrimorial
import Quasiperfect.AnalyticalLowerBound

/-!
# Conditional ABC Composition Lemmas & Coprime-15 Smoothness Frontier (Layer 2)

Provides parameterized conditional composition lemmas (`@[ualbf_conjectural_theorem]`)
converting any proven lower bound `N_min ≤ N` and a cleared-integer kernel inequality
into:
- `B < largestPrimeFactor (2 * N + 1)` via `qpn_radical_sigma_le_cattaneoPrimorial`,
  `qpn_radical_sigma_le_cattaneoPrimorialExcluding`, or `qpn_radical_sigma_le_cattaneoPrimorialBool`;
- `False` (conditional non-existence) for `(α, β)`-powerful and 4-full squarefull-`σ(N)`
  quasiperfect numbers with explicit `K ≤ K_max` thresholds.

Also composes with `qpn_lower_bound_coprime_15` (`Quasiperfect/AnalyticalLowerBound.lean`)
to prove conditional `313 ≤ largestPrimeFactor (2 * N + 1)` for `gcd(N, 15) = 1` under
`ABCConjectureStatement (1 / 100) 1`.
-/

namespace UALBF.QPN.ABCBridge

open UALBF
open NumberTheory.ABCConjecture
open UALBF.QPN.LargestPrimeFactor
open UALBF.QPN.AnalyticalLowerBound

/-! ### Part 1: Parameterized Conditional Smoothness Composition Lemmas -/

/-- Parameterized conditional smoothness composition lemma:
    given `IsQuasiperfect N`, `ABCConjectureStatement ε K` (`0 < ε < 1`, `0 < K`),
    a proven lower bound `N_min ≤ N`, an upper bound `cattaneoPrimorial B ≤ C`,
    and the cleared-integer inequality
    `K ^ (2 * den) * 2 ^ (2 * num) * C ^ (2 * num) < 2 ^ (2 * den) * N_min ^ (2 * den - num)`,
    concludes `B < largestPrimeFactor (2 * N + 1)`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_largestPrimeFactor_sigma_gt_of_lower_bound
    {N N_min B C : ℕ} (h_qpn : IsQuasiperfect N)
    (h_lb : N_min ≤ N) (hC : cattaneoPrimorial B ≤ C)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hK_pos : 0 < K)
    (h_ineq :
      K ^ (2 * (1 + ε).den) * (2 : ℚ) ^ (2 * (1 + ε).num.natAbs) *
          (C : ℚ) ^ (2 * (1 + ε).num.natAbs) <
        (2 : ℚ) ^ (2 * (1 + ε).den) *
          (N_min : ℚ) ^ (2 * (1 + ε).den - (1 + ε).num.natAbs)) :
    B < largestPrimeFactor (2 * N + 1) := by
  by_contra h_not_gt
  have hB : largestPrimeFactor (2 * N + 1) ≤ B := Nat.le_of_not_lt h_not_gt
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h_rad_lb := qpn_abc_radical_sigma_lower_bound h_qpn h_abc hε_pos hε_lt hK_pos
  dsimp only at h_rad_lb
  rw [h_qpn.2] at h_rad_lb
  have h_rad_le : radical (2 * N + 1) ≤ C :=
    le_trans (qpn_radical_sigma_le_cattaneoPrimorial h_qpn hB) hC
  have h_rad_q : (radical (2 * N + 1) : ℚ) ^ (2 * num) ≤ (C : ℚ) ^ (2 * num) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h_rad_le) (2 * num)
  have h_N_q : (N_min : ℚ) ^ (2 * den - num) ≤ (N : ℚ) ^ (2 * den - num) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h_lb) (2 * den - num)
  have h_lhs :
      (2 : ℚ) ^ (2 * den) * (N_min : ℚ) ^ (2 * den - num) ≤
        (2 : ℚ) ^ (2 * den) * (N : ℚ) ^ (2 * den - num) :=
    mul_le_mul_of_nonneg_left h_N_q (by positivity)
  have h_rhs :
      K ^ (2 * den) * (2 : ℚ) ^ (2 * num) * (radical (2 * N + 1) : ℚ) ^ (2 * num) ≤
        K ^ (2 * den) * (2 : ℚ) ^ (2 * num) * (C : ℚ) ^ (2 * num) :=
    mul_le_mul_of_nonneg_left h_rad_q (by positivity)
  linarith

/-- Integer-cleared specialization of `qpn_abc_largestPrimeFactor_sigma_gt_of_lower_bound`
    at `K = 1` using the fast pure-kernel evaluator `cattaneoPrimorialBool B`:
    discharges the entire inequality via a single pure-kernel `Nat` comparison. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_largestPrimeFactor_sigma_gt_of_nat_ineq
    {N N_min B : ℕ} (h_qpn : IsQuasiperfect N) (h_lb : N_min ≤ N)
    {ε : ℚ} (h_abc : ABCConjectureStatement ε 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (h_nat :
      2 ^ (2 * (1 + ε).num.natAbs) *
          cattaneoPrimorialBool B ^ (2 * (1 + ε).num.natAbs) <
        2 ^ (2 * (1 + ε).den) *
          N_min ^ (2 * (1 + ε).den - (1 + ε).num.natAbs)) :
    B < largestPrimeFactor (2 * N + 1) := by
  apply qpn_abc_largestPrimeFactor_sigma_gt_of_lower_bound h_qpn h_lb
    (cattaneoPrimorial_le_bool B) h_abc hε_pos hε_lt (by norm_num : (0 : ℚ) < 1)
  have hq :
      ((2 ^ (2 * (1 + ε).num.natAbs) *
          cattaneoPrimorialBool B ^ (2 * (1 + ε).num.natAbs) : ℕ) : ℚ) <
        ((2 ^ (2 * (1 + ε).den) *
          N_min ^ (2 * (1 + ε).den - (1 + ε).num.natAbs) : ℕ) : ℚ) := by
    exact_mod_cast h_nat
  push_cast at hq
  simpa only [one_pow, one_mul] using hq

/-- Parameterized conditional smoothness composition lemma with prime exclusion via
    `qpn_coprime_sigma`: excludes any finite set `excl` of known divisors of `N`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_largestPrimeFactor_sigma_gt_of_lower_bound_excluding
    {N N_min B C : ℕ} {excl : Finset ℕ} (h_qpn : IsQuasiperfect N)
    (h_lb : N_min ≤ N) (hexcl : ∀ q ∈ excl, q ∣ N)
    (hC : cattaneoPrimorialExcluding B excl ≤ C)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hK_pos : 0 < K)
    (h_ineq :
      K ^ (2 * (1 + ε).den) * (2 : ℚ) ^ (2 * (1 + ε).num.natAbs) *
          (C : ℚ) ^ (2 * (1 + ε).num.natAbs) <
        (2 : ℚ) ^ (2 * (1 + ε).den) *
          (N_min : ℚ) ^ (2 * (1 + ε).den - (1 + ε).num.natAbs)) :
    B < largestPrimeFactor (2 * N + 1) := by
  by_contra h_not_gt
  have hB : largestPrimeFactor (2 * N + 1) ≤ B := Nat.le_of_not_lt h_not_gt
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h_rad_lb := qpn_abc_radical_sigma_lower_bound h_qpn h_abc hε_pos hε_lt hK_pos
  dsimp only at h_rad_lb
  rw [h_qpn.2] at h_rad_lb
  have h_rad_le : radical (2 * N + 1) ≤ C :=
    le_trans (qpn_radical_sigma_le_cattaneoPrimorialExcluding h_qpn hB hexcl) hC
  have h_rad_q : (radical (2 * N + 1) : ℚ) ^ (2 * num) ≤ (C : ℚ) ^ (2 * num) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h_rad_le) (2 * num)
  have h_N_q : (N_min : ℚ) ^ (2 * den - num) ≤ (N : ℚ) ^ (2 * den - num) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast h_lb) (2 * den - num)
  have h_lhs :
      (2 : ℚ) ^ (2 * den) * (N_min : ℚ) ^ (2 * den - num) ≤
        (2 : ℚ) ^ (2 * den) * (N : ℚ) ^ (2 * den - num) :=
    mul_le_mul_of_nonneg_left h_N_q (by positivity)
  have h_rhs :
      K ^ (2 * den) * (2 : ℚ) ^ (2 * num) * (radical (2 * N + 1) : ℚ) ^ (2 * num) ≤
        K ^ (2 * den) * (2 : ℚ) ^ (2 * num) * (C : ℚ) ^ (2 * num) :=
    mul_le_mul_of_nonneg_left h_rad_q (by positivity)
  linarith

/-! ### Part 2: Parameterized Conditional Powerful & 4-Full Non-Existence Lemmas -/

/-- Parameterized conditional non-existence of `(α, β)`-powerful quasiperfect numbers
    above a proven lower bound `N_min ≤ N` for all `0 < K ≤ K_max`, discharged by a
    single cleared-integer `Nat` inequality. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_powerful_not_exists_of_K_le
    {N N_min K_max p_a q_a p_b q_b : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_pow : IsAlphaBetaPowerful N p_a q_a p_b q_b)
    (h_lb : N_min ≤ N)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hK_pos : 0 < K) (hK_le : K ≤ (K_max : ℚ))
    (h_exp : (1 + ε).num.natAbs * (p_a * q_b + 2 * p_b * q_a) <
      2 * (1 + ε).den * q_a * q_b)
    (h_nat :
      (K_max ^ (1 + ε).den * 2 ^ (1 + ε).num.natAbs) ^ (2 * q_a * q_b) <
        2 ^ ((1 + ε).num.natAbs * p_a * q_b) *
          (2 * N_min + 1) ^
            (2 * (1 + ε).den * q_a * q_b -
              (1 + ε).num.natAbs * (p_a * q_b + 2 * p_b * q_a))) :
    False := by
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  set E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
  have h_bound := qpn_abc_powerful_bound h_qpn h_pow h_abc hε_pos hK_pos h_exp
  dsimp only at h_bound
  have h_N_le : ((2 * N_min + 1 : ℕ) : ℚ) ≤ ((2 * N + 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 2 * N_min + 1 ≤ 2 * N + 1)
  have h_lhs :
      (2 : ℚ) ^ (num * p_a * q_b) * ((2 * N_min + 1 : ℕ) : ℚ) ^ E_gap ≤
        (2 : ℚ) ^ (num * p_a * q_b) * ((2 * N + 1 : ℕ) : ℚ) ^ E_gap :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h_N_le E_gap) (by positivity)
  have h_K_pow : K ^ den ≤ (K_max : ℚ) ^ den :=
    pow_le_pow_left₀ (le_of_lt hK_pos) hK_le den
  have h_rhs :
      (K ^ den * (2 : ℚ) ^ num) ^ (2 * q_a * q_b) ≤
        ((K_max : ℚ) ^ den * (2 : ℚ) ^ num) ^ (2 * q_a * q_b) :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h_K_pow (by positivity)) (2 * q_a * q_b)
  have h_strict :
      ((K_max : ℚ) ^ den * (2 : ℚ) ^ num) ^ (2 * q_a * q_b) <
        (2 : ℚ) ^ (num * p_a * q_b) * ((2 * N_min + 1 : ℕ) : ℚ) ^ E_gap := by
    have hq :
        (((K_max ^ den * 2 ^ num) ^ (2 * q_a * q_b) : ℕ) : ℚ) <
          ((2 ^ (num * p_a * q_b) * (2 * N_min + 1) ^ E_gap : ℕ) : ℚ) := by
      exact_mod_cast h_nat
    push_cast at hq ⊢
    exact hq
  linarith

/-- Parameterized conditional non-existence of 4-full quasiperfect numbers with squarefull
    `σ(N)` above a proven lower bound `N_min ≤ N` for all `0 < K ≤ K_max`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_four_full_squarefull_sigma_not_exists_of_K_le
    {N N_min K_max : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_4full : IsFourFull N)
    (h_sqf : IsSquarefull (sigma N))
    (h_lb : N_min ≤ N)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hK_pos : 0 < K) (hK_le : K ≤ (K_max : ℚ))
    (h_exp : (1 + ε).num.natAbs * 6 < 8 * (1 + ε).den)
    (h_nat :
      (K_max ^ (1 + ε).den * 2 ^ (1 + ε).num.natAbs) ^ 8 <
        2 ^ (2 * (1 + ε).num.natAbs) *
          (2 * N_min + 1) ^ (8 * (1 + ε).den - 6 * (1 + ε).num.natAbs)) :
    False := by
  have h_pow := qpn_four_full_squarefull_sigma_is_alpha_beta_powerful h_qpn h_4full h_sqf
  apply qpn_abc_powerful_not_exists_of_K_le h_qpn h_pow h_lb h_abc hε_pos hK_pos hK_le
  · omega
  · convert h_nat using 2 <;> ring_nf

/-! ### Part 3: Concrete Coprime-15 Conditional Smoothness Frontier (`P^+(2N+1) ≥ 313`) -/

/-- Conditional Layer 2 smoothness frontier for `gcd(N, 15) = 1`:
    parameterized on `improvedPrimeFloorTable`; instantiated unconditionally in
    `QuasiperfectCerts/ABCBridgeCert.lean`. -/
theorem qpn_abc_coprime_15_largestPrimeFactor_sigma_ge_313_of_cert
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_cop15 : N.gcd 15 = 1)
    (h_abc : ABCConjectureStatement (1 / 100) 1) :
    313 ≤ largestPrimeFactor (2 * N + 1) := by
  have h_lb := qpn_lower_bound_coprime_15_of_cert h_floor h_qpn h_cop15
  have hnum : (1 + (1 / 100 : ℚ)).num.natAbs = 101 := by norm_num
  have hden : (1 + (1 / 100 : ℚ)).den = 100 := by norm_num
  have h_gt : 312 < largestPrimeFactor (2 * N + 1) := by
    apply qpn_abc_largestPrimeFactor_sigma_gt_of_nat_ineq h_qpn h_lb h_abc
      (by norm_num) (by norm_num)
    rw [hnum, hden]
    decide
  omega

end UALBF.QPN.ABCBridge
