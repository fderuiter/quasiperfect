import Quasiperfect.ABCBridge.Core
import Quasiperfect.ABCBridge.Composition
import Quasiperfect.AnalyticalLowerBound

/-!
# General `k`-Full `σ(N)` Non-Existence & 4-Full Squarefree-Core Bounds (Layer 2)

Provides:
- `qpn_kfull_sigma_is_alpha_beta_powerful` (`@[ualbf_core_theorem]`): every quasiperfect number `N`
  with `k`-full `σ(N)` is `(1, 1/k)`-powerful.
- `qpn_abc_kfull_sigma_finiteness` (`@[ualbf_conjectural_theorem]`): conditional finiteness for
  `k ≥ 3` and `0 < ε < (k - 2) / (k + 2)`.
- `qpn_abc_kfull_sigma_not_exists_of_K_le`: parameterized conditional non-existence above any
  proven lower bound `N_min ≤ N`, instantiated in Layer 2 against `qpn_lower_bound_coprime_15`
  (`K ≤ 5944787848` at `ε = 1/10` for 3-full `σ(N)`).
- `qpn_abc_four_full_squarefree_core_lower_bound` and
  `qpn_abc_four_full_squarefree_core_ge_of_lower_bound`: conditional power-law lower bound on the
  squarefree core `s` of `2N + 1 = s * y^2` for 4-full `N` under `0 < ε < 1/3`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.ABCBridge

open UALBF
open NumberTheory.ABCConjecture
open UALBF.QPN.AnalyticalLowerBound

/-! ### Part 1: General `k`-Full `σ(N)` Finiteness & Parameterized Non-Existence -/

/-- Unconditional Layer 2 bridge: every quasiperfect number `N` with `k`-full `σ(N)` is
    `(1, 1/k)`-powerful (`IsAlphaBetaPowerful N 1 1 1 k`). -/
@[ualbf_core_theorem]
theorem qpn_kfull_sigma_is_alpha_beta_powerful
    {N k : ℕ} (h_qpn : IsQuasiperfect N) (h_kfull : IsKFull k (sigma N)) :
    IsAlphaBetaPowerful N 1 1 1 k := by
  obtain ⟨_h_odd_N, m, hN_eq⟩ := UALBF.QPN.BasicProperties.qpn_is_odd_square h_qpn
  refine ⟨m, hN_eq, ?_, ?_⟩
  · rw [pow_one, pow_one]
    exact_mod_cast radical_le_self m
  · rw [pow_one]
    exact_mod_cast radical_pow_le_of_isKFull h_kfull

/-- Helper converting `0 < ε < (k - 2) / (k + 2)` into the cleared-integer exponent inequality
    `(1 + ε).num.natAbs * (k + 2) < 2 * (1 + ε).den * k`. -/
private lemma one_add_eps_num_mul_add_two_lt {k : ℕ} (_hk : 3 ≤ k) {ε : ℚ}
    (hε_pos : 0 < ε) (hε_lt : ε < ((k : ℚ) - 2) / ((k : ℚ) + 2)) :
    (1 + ε).num.natAbs * (k + 2) < 2 * (1 + ε).den * k := by
  have hq_pos : 0 < 1 + ε := by linarith
  have hden_pos : (0 : ℚ) < ((1 + ε).den : ℚ) := by exact_mod_cast (1 + ε).pos
  have hnum_pos : (0 : ℤ) < (1 + ε).num := Rat.num_pos.mpr hq_pos
  have h_natAbs_int : ((1 + ε).num.natAbs : ℤ) = (1 + ε).num :=
    Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have h_natAbs_eq : ((1 + ε).num.natAbs : ℚ) = ((1 + ε).num : ℚ) := by
    rw [← Int.cast_natCast, h_natAbs_int]
  have h_eq : ((1 + ε).num.natAbs : ℚ) = (1 + ε) * ((1 + ε).den : ℚ) := by
    have hne : ((1 + ε).den : ℚ) ≠ 0 := ne_of_gt hden_pos
    calc ((1 + ε).num.natAbs : ℚ)
        = ((1 + ε).num : ℚ) := h_natAbs_eq
      _ = ((1 + ε).num : ℚ) / ((1 + ε).den : ℚ) * ((1 + ε).den : ℚ) :=
          (div_mul_cancel₀ _ hne).symm
      _ = (1 + ε) * ((1 + ε).den : ℚ) := by rw [Rat.num_div_den]
  have hk2_pos : (0 : ℚ) < (k : ℚ) + 2 := by positivity
  have hε_mul : ε * ((k : ℚ) + 2) < (k : ℚ) - 2 := (lt_div_iff₀ hk2_pos).mp hε_lt
  have h1ε_mul : (1 + ε) * ((k : ℚ) + 2) < 2 * (k : ℚ) := by linarith
  have h_lt_q :
      (((1 + ε).num.natAbs * (k + 2) : ℕ) : ℚ) < ((2 * (1 + ε).den * k : ℕ) : ℚ) := by
    push_cast
    rw [h_eq]
    nlinarith
  exact_mod_cast h_lt_q

/-- Conditional finiteness of quasiperfect numbers with `k`-full `σ(N)` for `k ≥ 3` under
    `ABCConjectureStatement ε K` with `0 < ε < (k - 2) / (k + 2)` and `0 < K`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_kfull_sigma_finiteness
    {k : ℕ} (hk : 3 ≤ k)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < ((k : ℚ) - 2) / ((k : ℚ) + 2)) (hK_pos : 0 < K) :
    Set.Finite {N : ℕ | IsQuasiperfect N ∧ IsKFull k (sigma N)} := by
  have h_exp0 := one_add_eps_num_mul_add_two_lt hk hε_pos hε_lt
  have h_exp : (1 + ε).num.natAbs * (1 * k + 2 * 1 * 1) < 2 * (1 + ε).den * 1 * k := by
    simpa only [one_mul, mul_one] using h_exp0
  have hfin := qpn_abc_powerful_finiteness h_abc hε_pos hK_pos 1 1 1 k h_exp
  apply hfin.subset
  intro N ⟨h_qpn, h_kfull⟩
  exact ⟨h_qpn, qpn_kfull_sigma_is_alpha_beta_powerful h_qpn h_kfull⟩

/-- Parameterized conditional non-existence of quasiperfect numbers with `k`-full `σ(N)`
    above a proven lower bound `N_min ≤ N` for all `0 < K ≤ K_max`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_kfull_sigma_not_exists_of_K_le
    {N N_min K_max k : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_kfull : IsKFull k (sigma N))
    (h_lb : N_min ≤ N)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hK_pos : 0 < K) (hK_le : K ≤ (K_max : ℚ))
    (h_exp : (1 + ε).num.natAbs * (k + 2) < 2 * (1 + ε).den * k)
    (h_nat :
      (K_max ^ (1 + ε).den * 2 ^ (1 + ε).num.natAbs) ^ (2 * k) <
        2 ^ ((1 + ε).num.natAbs * k) *
          (2 * N_min + 1) ^ (2 * (1 + ε).den * k - (1 + ε).num.natAbs * (k + 2))) :
    False := by
  have h_pow := qpn_kfull_sigma_is_alpha_beta_powerful h_qpn h_kfull
  apply qpn_abc_powerful_not_exists_of_K_le h_qpn h_pow h_lb h_abc hε_pos hK_pos hK_le
  · simpa only [one_mul, mul_one] using h_exp
  · convert h_nat using 2 <;> ring_nf

/-- Conditional Layer 2 non-existence of quasiperfect numbers with `gcd(N, 15) = 1` and
    3-full `σ(N)` under `ABCConjectureStatement (1 / 10) K` for all `0 < K ≤ 5944787848`,
    parameterized on `improvedPrimeFloorTable`; instantiated unconditionally in
    `QuasiperfectCerts/ABCBridgeCert.lean`. -/
theorem qpn_abc_coprime_15_three_full_sigma_not_exists_eps_1_10_of_cert
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_cop15 : N.gcd 15 = 1)
    (h_3full : IsKFull 3 (sigma N))
    {K : ℚ} (h_abc : ABCConjectureStatement (1 / 10) K)
    (hK_pos : 0 < K) (hK_le : K ≤ 5944787848) :
    False := by
  have h_lb := qpn_lower_bound_coprime_15_of_cert h_floor h_qpn h_cop15
  have hnum : (1 + (1 / 10 : ℚ)).num.natAbs = 11 := by norm_num
  have hden : (1 + (1 / 10 : ℚ)).den = 10 := by norm_num
  apply qpn_abc_kfull_sigma_not_exists_of_K_le
    (K_max := 5944787848) h_qpn h_3full h_lb h_abc (by norm_num) hK_pos
    (by exact_mod_cast hK_le)
  · rw [hnum, hden]; decide
  · rw [hnum, hden]; decide

/-! ### Part 2: 4-Full Squarefree-Core Power-Law Lower Bound & Parameterized Composition -/

/-- Helper: for `0 < ε < 1/3`, `3 * num < 4 * den`. -/
private lemma three_mul_num_lt_four_mul_den {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 3) :
    3 * (1 + ε).num.natAbs < 4 * (1 + ε).den := by
  have hq_pos : 0 < 1 + ε := by linarith
  have hden_pos : (0 : ℚ) < ((1 + ε).den : ℚ) := by exact_mod_cast (1 + ε).pos
  have hnum_pos : (0 : ℤ) < (1 + ε).num := Rat.num_pos.mpr hq_pos
  have h_natAbs_int : ((1 + ε).num.natAbs : ℤ) = (1 + ε).num :=
    Int.natAbs_of_nonneg (le_of_lt hnum_pos)
  have h_natAbs_eq : ((1 + ε).num.natAbs : ℚ) = ((1 + ε).num : ℚ) := by
    rw [← Int.cast_natCast, h_natAbs_int]
  have h_eq : ((1 + ε).num.natAbs : ℚ) = (1 + ε) * ((1 + ε).den : ℚ) := by
    have hne : ((1 + ε).den : ℚ) ≠ 0 := ne_of_gt hden_pos
    calc ((1 + ε).num.natAbs : ℚ)
        = ((1 + ε).num : ℚ) := h_natAbs_eq
      _ = ((1 + ε).num : ℚ) / ((1 + ε).den : ℚ) * ((1 + ε).den : ℚ) :=
          (div_mul_cancel₀ _ hne).symm
      _ = (1 + ε) * ((1 + ε).den : ℚ) := by rw [Rat.num_div_den]
  have h_lt_q : (3 * (1 + ε).num.natAbs : ℚ) < (4 * (1 + ε).den : ℚ) := by
    rw [h_eq]; nlinarith
  exact_mod_cast h_lt_q

/-- Conditional power-law lower bound on the squarefree core `s` of `2 * N + 1 = s * y^2`
    for any 4-full quasiperfect number `N` under `ABCConjectureStatement ε K` with
    `0 < ε < 1/3` and `0 < K`:
    `((2 * N + 1 : ℕ) : ℚ) ^ (4 * den - 3 * num) ≤ K ^ (4 * den) * 2 ^ (3 * num) * s ^ (2 * num)`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_four_full_squarefree_core_lower_bound
    {N s y : ℕ} (h_qpn : IsQuasiperfect N) (h_4full : IsFourFull N)
    (h_core : 2 * N + 1 = s * y ^ 2)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 3) (hK_pos : 0 < K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    ((2 * N + 1 : ℕ) : ℚ) ^ (4 * den - 3 * num) ≤
      K ^ (4 * den) * (2 : ℚ) ^ (3 * num) * (s : ℚ) ^ (2 * num) := by
  dsimp only
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h34 : 3 * num < 4 * den := three_mul_num_lt_four_mul_den hε_pos hε_lt
  obtain ⟨m, hN_eq, h_rad_m⟩ := qpn_four_full_radical_sq_le_sqrt h_qpn h_4full
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hN0 : N = 0 := by rw [hN_eq, hm0]; norm_num
    have := h_qpn.1; omega
  have hm_odd : Odd m := by
    have h_odd_N := (UALBF.QPN.BasicProperties.qpn_is_odd_square h_qpn).1
    rw [hN_eq, sq, Nat.odd_mul] at h_odd_N
    exact h_odd_N.1
  have h_abc_m := abc_two_mul_sq_succ h_abc hm_pos hm_odd
  dsimp only at h_abc_m
  rw [← hN_eq] at h_abc_m
  set C : ℕ := 2 * N + 1
  have h_rad_C_nat : radical C ^ 2 ≤ s * C := by
    have h1 : radical C ≤ s * y := by
      calc radical C = radical (s * y ^ 2) := by rw [h_core]
        _ ≤ radical s * radical (y ^ 2) := radical_mul_le s (y ^ 2)
        _ = radical s * radical y := by rw [radical_pow_two]
        _ ≤ s * y := Nat.mul_le_mul (radical_le_self s) (radical_le_self y)
    calc radical C ^ 2 ≤ (s * y) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = s * (s * y ^ 2) := by ring
      _ = s * C := by rw [h_core]
  have h_rad_C : (radical C : ℚ) ^ 2 ≤ (s : ℚ) * (C : ℚ) := by exact_mod_cast h_rad_C_nat
  have h_pow4 :
      ((C : ℚ) ^ den) ^ 4 ≤
        (K ^ den * (2 : ℚ) ^ num * (radical m : ℚ) ^ num * (radical C : ℚ) ^ num) ^ 4 :=
    pow_le_pow_left₀ (by positivity) h_abc_m 4
  have h_lhs_eq : ((C : ℚ) ^ den) ^ 4 = (C : ℚ) ^ (4 * den) := by
    rw [← pow_mul]; congr 1; ring
  have h_term_m :
      (2 : ℚ) ^ num * ((radical m : ℚ) ^ 2) ^ (2 * num) ≤ (C : ℚ) ^ num := by
    have h_2m2_le : (2 : ℚ) * (m : ℚ) ^ 2 ≤ (C : ℚ) := by
      have : 2 * m ^ 2 ≤ C := by omega
      exact_mod_cast this
    calc (2 : ℚ) ^ num * ((radical m : ℚ) ^ 2) ^ (2 * num)
        ≤ (2 : ℚ) ^ num * ((m : ℚ) ^ 1) ^ (2 * num) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) h_rad_m (2 * num)) (by positivity)
      _ = ((2 : ℚ) * (m : ℚ) ^ 2) ^ num := by
          rw [pow_one, mul_pow, ← pow_mul]
      _ ≤ (C : ℚ) ^ num := pow_le_pow_left₀ (by positivity) h_2m2_le num
  have h_term_C :
      ((radical C : ℚ) ^ 2) ^ (2 * num) ≤ (s : ℚ) ^ (2 * num) * (C : ℚ) ^ (2 * num) := by
    calc ((radical C : ℚ) ^ 2) ^ (2 * num)
        ≤ ((s : ℚ) * (C : ℚ)) ^ (2 * num) := pow_le_pow_left₀ (by positivity) h_rad_C (2 * num)
      _ = (s : ℚ) ^ (2 * num) * (C : ℚ) ^ (2 * num) := mul_pow _ _ _
  have h_rhs_eq :
      (K ^ den * (2 : ℚ) ^ num * (radical m : ℚ) ^ num * (radical C : ℚ) ^ num) ^ 4 =
        K ^ (4 * den) * (2 : ℚ) ^ (3 * num) *
          ((2 : ℚ) ^ num * ((radical m : ℚ) ^ 2) ^ (2 * num)) *
          ((radical C : ℚ) ^ 2) ^ (2 * num) := by
    have h2 : ((2 : ℚ) ^ num) ^ 4 = (2 : ℚ) ^ (3 * num) * (2 : ℚ) ^ num := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hm : ((radical m : ℚ) ^ num) ^ 4 = ((radical m : ℚ) ^ 2) ^ (2 * num) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hC : ((radical C : ℚ) ^ num) ^ 4 = ((radical C : ℚ) ^ 2) ^ (2 * num) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    have hK : (K ^ den) ^ 4 = K ^ (4 * den) := by rw [← pow_mul]; congr 1; ring
    rw [mul_pow, mul_pow, mul_pow, hK, h2, hm, hC]
    ring
  have h_comb :
      (C : ℚ) ^ (4 * den) ≤
        (K ^ (4 * den) * (2 : ℚ) ^ (3 * num) * (s : ℚ) ^ (2 * num)) * (C : ℚ) ^ (3 * num) := by
    rw [h_lhs_eq, h_rhs_eq] at h_pow4
    have h1 :
        K ^ (4 * den) * (2 : ℚ) ^ (3 * num) *
            ((2 : ℚ) ^ num * ((radical m : ℚ) ^ 2) ^ (2 * num)) ≤
          K ^ (4 * den) * (2 : ℚ) ^ (3 * num) * (C : ℚ) ^ num :=
      mul_le_mul_of_nonneg_left h_term_m (by positivity)
    have h2 := mul_le_mul h1 h_term_C (by positivity) (by positivity)
    calc (C : ℚ) ^ (4 * den)
        ≤ K ^ (4 * den) * (2 : ℚ) ^ (3 * num) * (C : ℚ) ^ num *
            ((s : ℚ) ^ (2 * num) * (C : ℚ) ^ (2 * num)) := le_trans h_pow4 h2
      _ = (K ^ (4 * den) * (2 : ℚ) ^ (3 * num) * (s : ℚ) ^ (2 * num)) *
            ((C : ℚ) ^ num * (C : ℚ) ^ (2 * num)) := by ring
      _ = (K ^ (4 * den) * (2 : ℚ) ^ (3 * num) * (s : ℚ) ^ (2 * num)) * (C : ℚ) ^ (3 * num) := by
          rw [← pow_add]; congr 2; ring
  have h_split : (C : ℚ) ^ (4 * den) = (C : ℚ) ^ (4 * den - 3 * num) * (C : ℚ) ^ (3 * num) := by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt h34)]
  rw [h_split] at h_comb
  have hC_pos : (0 : ℚ) < (C : ℚ) ^ (3 * num) := by positivity
  exact le_of_mul_le_mul_right h_comb hC_pos

/-- Parameterized conditional squarefree-core lower bound at `K = 1`:
    given `IsQuasiperfect N`, `IsFourFull N`, `2 * N + 1 = s * y^2`, `N_min ≤ N`,
    `ABCConjectureStatement ε 1` (`0 < ε < 1/3`), and the cleared-integer inequality
    `2 ^ (3 * num) * (s_min - 1) ^ (2 * num) < (2 * N_min + 1) ^ (4 * den - 3 * num)`,
    concludes `s_min ≤ s`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_four_full_squarefree_core_ge_of_lower_bound
    {N N_min s y s_min : ℕ}
    (h_qpn : IsQuasiperfect N) (h_4full : IsFourFull N)
    (h_core : 2 * N + 1 = s * y ^ 2) (h_lb : N_min ≤ N)
    {ε : ℚ} (h_abc : ABCConjectureStatement ε 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 3)
    (h_nat :
      2 ^ (3 * (1 + ε).num.natAbs) * (s_min - 1) ^ (2 * (1 + ε).num.natAbs) <
        (2 * N_min + 1) ^ (4 * (1 + ε).den - 3 * (1 + ε).num.natAbs)) :
    s_min ≤ s := by
  by_contra h_lt
  have hs_le : s ≤ s_min - 1 := by omega
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h_bound :=
    qpn_abc_four_full_squarefree_core_lower_bound h_qpn h_4full h_core h_abc
      hε_pos hε_lt (by norm_num : (0 : ℚ) < 1)
  dsimp only at h_bound
  rw [one_pow, one_mul] at h_bound
  have h_lhs :
      ((2 * N_min + 1 : ℕ) : ℚ) ^ (4 * den - 3 * num) ≤
        ((2 * N + 1 : ℕ) : ℚ) ^ (4 * den - 3 * num) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : 2 * N_min + 1 ≤ 2 * N + 1)) _
  have h_rhs :
      (2 : ℚ) ^ (3 * num) * (s : ℚ) ^ (2 * num) ≤
        (2 : ℚ) ^ (3 * num) * ((s_min - 1 : ℕ) : ℚ) ^ (2 * num) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hs_le) (2 * num)) (by positivity)
  have h_strict :
      (2 : ℚ) ^ (3 * num) * ((s_min - 1 : ℕ) : ℚ) ^ (2 * num) <
        ((2 * N_min + 1 : ℕ) : ℚ) ^ (4 * den - 3 * num) := by
    have hq :
        ((2 ^ (3 * num) * (s_min - 1) ^ (2 * num) : ℕ) : ℚ) <
          (((2 * N_min + 1) ^ (4 * den - 3 * num) : ℕ) : ℚ) := by
      exact_mod_cast h_nat
    push_cast at hq ⊢
    exact hq
  linarith

end UALBF.QPN.ABCBridge
