import Quasiperfect.Basic
import NumberTheory.ABCConjecture
import Quasiperfect.BasicProperties
import Quasiperfect.Valuation
import Quasiperfect.LargestPrimeFactor
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.NormNum

/-!
# ABC-to-QPN Bridge (Layer 2)

Connects `IsQuasiperfect N` to `NumberTheory.ABCConjecture`:

- **Unconditional Layer 2 theorems** (`status: "proven"`):
  - `qpn_four_full_radical_sq_le_sqrt`: every 4-full quasiperfect number `N = m^2` satisfies
    `(radical m : ℚ) ^ 2 ≤ (m : ℚ) ^ 1` (`α = 1/2`).
  - `qpn_four_full_squarefull_sigma_is_alpha_beta_powerful`: every 4-full quasiperfect number
    with squarefull `σ(N)` satisfies `IsAlphaBetaPowerful N 1 2 1 2` (`α = 1/2, β = 1/2`).
- **Conditional Layer 2 theorems** (`status: "conjectural"`, parameterized explicitly by
  `ABCConjectureStatement` and never treated as unconditional):
  - Global triple `(2 * m^2, 1, 2 * m^2 + 1)`: `qpn_abc_radical_sigma_lower_bound`,
    `qpn_abc_powerful_bound`, `qpn_abc_powerful_effective_ceiling`,
    `qpn_abc_powerful_effective_ceiling_example` (`N ≤ 48` at `ε = 1/10, K = 1, α = 1, β = 1/3`),
    `qpn_abc_powerful_finiteness`, `qpn_abc_four_full_squarefull_sigma_finiteness` (`0 < ε < 1/3`),
    and `qpn_abc_sigma_largest_prime_factor_log_lower_bound`.
  - Local prime-power triples `((p - 1) * σ(p^(2e)), 1, p^(2e+1))`:
    `qpn_abc_local_sigma_radical_lower_bound`, `qpn_abc_local_squarefull_effective_box`,
    `qpn_abc_local_squarefull_finiteness` (`0 < ε < 1/4`), and valuation bridges via
    `val_3_ge_4`, `val_5_ge_6`, `qpn_exp_mod8_3`, and `val_ge_6_of_mod8_5`.
-/

namespace UALBF.QPN.ABCBridge

open UALBF
open NumberTheory.ABCConjecture
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.LargestPrimeFactor

/-! ### Part 1: Unconditional Structural Definitions and Radical Bounds (`status: "proven"`) -/

/-- `(α, β)`-powerful condition on a square `N = m^2` and `σ(N)` for rational exponents
    `α = p_a / q_a` and `β = p_b / q_b`, expressed with cleared integer exponents in `ℚ`:
    `(radical m : ℚ) ^ q_a ≤ (m : ℚ) ^ p_a` and
    `(radical (sigma N) : ℚ) ^ q_b ≤ (sigma N : ℚ) ^ p_b`. -/
def IsAlphaBetaPowerful (N p_a q_a p_b q_b : ℕ) : Prop :=
  ∃ m : ℕ, N = m ^ 2 ∧
    (radical m : ℚ) ^ q_a ≤ (m : ℚ) ^ p_a ∧
    (radical (sigma N) : ℚ) ^ q_b ≤ (sigma N : ℚ) ^ p_b

/-- A positive natural number is 4-full if every prime factor occurs with exponent at least 4. -/
def IsFourFull (N : ℕ) : Prop :=
  0 < N ∧ ∀ p ∈ N.primeFactors, 4 ≤ N.factorization p

/-- For any quasiperfect number `N`, there exists an odd positive `m` with `N = m^2`,
    `sigma N = 2 * m^2 + 1`, and `Nat.Coprime (m^2) (sigma N)`. -/
private lemma qpn_abc_triple {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ m : ℕ, 0 < m ∧ Odd m ∧ N = m ^ 2 ∧ sigma N = 2 * m ^ 2 + 1 ∧
      Nat.Coprime (m ^ 2) (sigma N) := by
  obtain ⟨h_odd_N, m, hm⟩ := qpn_is_odd_square h_qpn
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    have hN0 : N = 0 := by rw [hm, hm0]; norm_num
    have := h_qpn.1
    omega
  have hm_odd : Odd m := by
    rw [hm, sq, Nat.odd_mul] at h_odd_N
    exact h_odd_N.1
  have h_sig : sigma N = 2 * m ^ 2 + 1 := by
    rw [h_qpn.2, hm]
  have h_cop : Nat.Coprime (m ^ 2) (sigma N) := by
    rw [← hm]
    exact qpn_coprime_sigma h_qpn
  exact ⟨m, hm_pos, hm_odd, hm, h_sig, h_cop⟩

/-- Unconditional Layer 2 valuation-weighted radical bound for 4-full quasiperfect numbers:
    if `N` is a 4-full quasiperfect number, then `N = m^2` with `(radical m : ℚ) ^ 2 ≤ (m : ℚ) ^ 1`
    (yielding `α = 1/2`). -/
@[ualbf_core_theorem]
theorem qpn_four_full_radical_sq_le_sqrt
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_4full : IsFourFull N) :
    ∃ m : ℕ, N = m ^ 2 ∧ (radical m : ℚ) ^ 2 ≤ (m : ℚ) ^ 1 := by
  obtain ⟨m, hm_pos, _hm_odd, hN_eq, _hsig_eq, _h_cop⟩ := qpn_abc_triple h_qpn
  refine ⟨m, hN_eq, ?_⟩
  have hm_val : ∀ p ∈ m.primeFactors, 2 ≤ m.factorization p := by
    intro p hp
    have hp_N : p ∈ N.primeFactors := by
      rw [hN_eq, Nat.primeFactors_pow m (by decide : 2 ≠ 0)]
      exact hp
    have h4 : 4 ≤ N.factorization p := h_4full.2 p hp_N
    have hfac : N.factorization p = 2 * m.factorization p := by
      rw [hN_eq, Nat.factorization_pow]
      simp [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    omega
  have hnat : radical m ^ 2 ≤ m := radical_pow_le_of_factorization_ge hm_pos hm_val
  rw [pow_one]
  exact_mod_cast hnat

/-- Unconditional Layer 2 bridge: every 4-full quasiperfect number with squarefull `σ(N)`
    is `(1/2, 1/2)`-powerful (`IsAlphaBetaPowerful N 1 2 1 2`), breaking the global `β = 1/2`
    wall since `α + 2β = 3/2 < 2`. -/
@[ualbf_core_theorem]
theorem qpn_four_full_squarefull_sigma_is_alpha_beta_powerful
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h_4full : IsFourFull N)
    (h_sqf : IsSquarefull (sigma N)) :
    IsAlphaBetaPowerful N 1 2 1 2 := by
  obtain ⟨m, hN_eq, h_rad_m⟩ := qpn_four_full_radical_sq_le_sqrt h_qpn h_4full
  refine ⟨m, hN_eq, h_rad_m, ?_⟩
  rw [pow_one]
  exact_mod_cast radical_sq_le_of_isSquarefull h_sqf

/-! ### Part 2: Conditional Global ABC Theorems (`status: "conjectural"`) -/

/-- Conditional lower bound on `radical (sigma N)` for any quasiperfect number `N` under
    the ABC conjecture with `0 < ε < 1` and `0 < K`.

    In cleared-denominator rational form with `num = (1 + ε).num.natAbs` and
    `den = (1 + ε).den`, this proves:
    `2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num) ≤ K ^ (2 * den) * 2 ^ (2 * num) * (radical (sigma N) : ℚ) ^ (2 * num)`,
    which is equivalent to `rad(σ(N)) ≥ c · N ^ ((1 - ε) / (2 * (1 + ε)))`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_radical_sigma_lower_bound
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hK_pos : 0 < K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num) ≤
      K ^ (2 * den) * 2 ^ (2 * num) * (radical (sigma N) : ℚ) ^ (2 * num) := by
  obtain ⟨m, hm_pos, hm_odd, hN_eq, hsig_eq, _h_cop⟩ := qpn_abc_triple h_qpn
  rw [hsig_eq, hN_eq]
  exact abc_two_mul_sq_succ_radical_lower_bound h_abc hε_pos hε_lt hK_pos hm_pos hm_odd

/-- Conditional upper bound on `2 * N + 1` for an `(α, β)`-powerful quasiperfect number `N`
    under the ABC conjecture when `(1 + ε)(α + 2β) < 2`, retaining the sharp
    `2 ^ (num * p_a * q_b)` factor from `2 * m^2 ≤ 2 * m^2 + 1`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_powerful_bound
    {N p_a q_a p_b q_b : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_pow : IsAlphaBetaPowerful N p_a q_a p_b q_b)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hK_pos : 0 < K)
    (h_exp : (1 + ε).num.natAbs * (p_a * q_b + 2 * p_b * q_a) < 2 * (1 + ε).den * q_a * q_b) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    let E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
    2 ^ (num * p_a * q_b) * ((2 * N + 1 : ℕ) : ℚ) ^ E_gap ≤
      (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) := by
  obtain ⟨m, hm_pos, hm_odd, hN_eq, hsig_eq, _h_cop⟩ := qpn_abc_triple h_qpn
  obtain ⟨m', hN_eq', h_rad_m', h_rad_sig⟩ := h_pow
  have hm_eq : m' = m := by
    have hsq : m' ^ 2 = m ^ 2 := by rw [← hN_eq', hN_eq]
    nlinarith
  subst hm_eq
  rw [hsig_eq] at h_rad_sig
  rw [hN_eq]
  exact abc_two_mul_sq_succ_powerful_bound h_abc hε_pos hK_pos hm_pos hm_odd
    h_rad_m' h_rad_sig h_exp

/-- Effective conditional integer ceiling on `(α, β)`-powerful quasiperfect numbers `N`
    under the ABC conjecture via exact `E_gap`-th root extraction (`natRootFloor`),
    eliminating the `C^1 ≤ C^E_gap` and `m^2 ≤ C` bound-inflation defects. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_powerful_effective_ceiling
    {N p_a q_a p_b q_b : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_pow : IsAlphaBetaPowerful N p_a q_a p_b q_b)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hK_pos : 0 < K)
    (h_exp : (1 + ε).num.natAbs * (p_a * q_b + 2 * p_b * q_a) < 2 * (1 + ε).den * q_a * q_b) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    let E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
    let B : ℚ := (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) / (2 : ℚ) ^ (num * p_a * q_b)
    N ≤ (natRootFloor E_gap B - 1) / 2 := by
  dsimp only
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  set E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
  set B : ℚ := (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) / (2 : ℚ) ^ (num * p_a * q_b)
  have hE_pos : 0 < E_gap := Nat.sub_pos_of_lt h_exp
  have h_bound := qpn_abc_powerful_bound h_qpn h_pow h_abc hε_pos hK_pos h_exp
  dsimp only at h_bound
  have h2_pos : (0 : ℚ) < (2 : ℚ) ^ (num * p_a * q_b) := by positivity
  have hC_pow_le : ((2 * N + 1 : ℕ) : ℚ) ^ E_gap ≤ B := by
    rw [le_div_iff₀ h2_pos]
    linarith
  have hC_le : 2 * N + 1 ≤ natRootFloor E_gap B :=
    le_natRootFloor_of_pow_le hE_pos hC_pow_le
  omega

/-- Concrete instantiation of `qpn_abc_powerful_effective_ceiling` at test parameters
    `ε = 1/10`, `K = 1`, `α = 1` (`p_a = 1, q_a = 1`), `β = 1/3` (`p_b = 1, q_b = 3`):
    proves the sharp ceiling `N ≤ 48` (down from `2^66`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_powerful_effective_ceiling_example
    {N : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_pow : IsAlphaBetaPowerful N 1 1 1 3)
    (h_abc : ABCConjectureStatement (1 / 10) 1) :
    N ≤ 48 := by
  have hε_pos : (0 : ℚ) < 1 / 10 := by norm_num
  have hK_pos : (0 : ℚ) < 1 := by norm_num
  have hnum : (1 + (1 / 10 : ℚ)).num.natAbs = 11 := by norm_num
  have hden : (1 + (1 / 10 : ℚ)).den = 10 := by norm_num
  have h_exp :
      (1 + (1 / 10 : ℚ)).num.natAbs * (1 * 3 + 2 * 1 * 1) <
        2 * (1 + (1 / 10 : ℚ)).den * 1 * 3 := by
    rw [hnum, hden]
    norm_num
  have h_ceil := qpn_abc_powerful_effective_ceiling h_qpn h_pow h_abc hε_pos hK_pos h_exp
  dsimp only at h_ceil
  rw [hnum, hden] at h_ceil
  have h_root_le :
      natRootFloor (2 * 10 * 1 * 3 - 11 * (1 * 3 + 2 * 1 * 1))
        (((1 : ℚ) ^ 10 * 2 ^ 11) ^ (2 * 1 * 3) / (2 : ℚ) ^ (11 * 1 * 3)) ≤ 97 := by
    apply natRootFloor_le_of_lt_pow
    · decide
    · positivity
    · norm_num
  omega

/-- Conditional finiteness of `(α, β)`-powerful quasiperfect numbers under the ABC conjecture
    whenever `(1 + ε)(α + 2β) < 2` (equivalently
    `num * (p_a * q_b + 2 * p_b * q_a) < 2 * den * q_a * q_b`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_powerful_finiteness
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hK_pos : 0 < K)
    (p_a q_a p_b q_b : ℕ)
    (h_exp : (1 + ε).num.natAbs * (p_a * q_b + 2 * p_b * q_a) < 2 * (1 + ε).den * q_a * q_b) :
    Set.Finite {N : ℕ | IsQuasiperfect N ∧ IsAlphaBetaPowerful N p_a q_a p_b q_b} := by
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  set E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
  set B : ℚ := (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) / (2 : ℚ) ^ (num * p_a * q_b)
  set M : ℕ := (natRootFloor E_gap B - 1) / 2
  apply (Set.finite_Iic M).subset
  intro N ⟨h_qpn, h_pow⟩
  exact qpn_abc_powerful_effective_ceiling h_qpn h_pow h_abc hε_pos hK_pos h_exp

/-- Conditional finiteness of 4-full quasiperfect numbers with squarefull `σ(N)` under
    the ABC conjecture with `0 < ε < 1/3` and `0 < K`, obtained by instantiating
    `qpn_abc_powerful_finiteness` with `α = 1/2` (`p_a = 1, q_a = 2`) and
    `β = 1/2` (`p_b = 1, q_b = 2`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_four_full_squarefull_sigma_finiteness
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 3) (hK_pos : 0 < K) :
    Set.Finite {N : ℕ | IsQuasiperfect N ∧ IsFourFull N ∧ IsSquarefull (sigma N)} := by
  have h_exp :
      (1 + ε).num.natAbs * (1 * 2 + 2 * 1 * 2) < 2 * (1 + ε).den * 2 * 2 := by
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
    have h_lt_q :
        (((1 + ε).num.natAbs * (1 * 2 + 2 * 1 * 2) : ℕ) : ℚ) <
          ((2 * (1 + ε).den * 2 * 2 : ℕ) : ℚ) := by
      push_cast
      rw [h_eq]
      nlinarith
    exact_mod_cast h_lt_q
  have hfin := qpn_abc_powerful_finiteness h_abc hε_pos hK_pos 1 2 1 2 h_exp
  apply hfin.subset
  intro N ⟨h_qpn, h_4full, h_sqf⟩
  exact ⟨h_qpn, qpn_four_full_squarefull_sigma_is_alpha_beta_powerful h_qpn h_4full h_sqf⟩

/-! ### Part 3: Conditional Local Prime-Power ABC Bridges (`status: "conjectural"`) -/

/-- Local prime-power ABC radical lower bound for any prime factor `p ∈ N.primeFactors`
    of a quasiperfect number `N` with `4 ≤ v_p(N)` under `ABCConjectureStatement ε K`
    (`0 < ε < 1/4`, `0 < K`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_local_sigma_radical_lower_bound
    {N p : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (hval : 4 ≤ N.factorization p)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hK_pos : 0 < K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    (p : ℚ) ^ ((N.factorization p + 1) * den - num) ≤
      K ^ den * ((p - 1 : ℕ) : ℚ) ^ num *
        (radical (sigma (p ^ N.factorization p)) : ℚ) ^ num := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : Odd p := Nat.odd_iff.mpr (qpn_prime_odd h_qpn hp)
  obtain ⟨e, he_eq⟩ := qpn_factorization_even h_qpn p
  have he_ge_2 : 2 ≤ e := by omega
  rw [he_eq]
  exact abc_prime_pow_sigma_radical_lower_bound h_abc hε_pos hε_lt hK_pos hp_prime hp_odd he_ge_2

/-- Valuation bridge via `val_3_ge_4`: local prime-power ABC radical lower bound on
    `σ(3 ^ v_3(N))` whenever `3 ∈ N.primeFactors` (`0 < ε < 1/4`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_local_sigma_radical_lower_bound_div_3
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∈ N.primeFactors)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hK_pos : 0 < K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    (3 : ℚ) ^ ((N.factorization 3 + 1) * den - num) ≤
      K ^ den * ((3 - 1 : ℕ) : ℚ) ^ num *
        (radical (sigma (3 ^ N.factorization 3)) : ℚ) ^ num :=
  qpn_abc_local_sigma_radical_lower_bound h_qpn h3 (val_3_ge_4 h_qpn h3) h_abc hε_pos hε_lt hK_pos

/-- Valuation bridge via `val_5_ge_6`: local prime-power ABC radical lower bound on
    `σ(5 ^ v_5(N))` whenever `5 ∈ N.primeFactors` (`0 < ε < 1/4`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_local_sigma_radical_lower_bound_div_5
    {N : ℕ} (h_qpn : IsQuasiperfect N) (h5 : 5 ∈ N.primeFactors)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hK_pos : 0 < K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    (5 : ℚ) ^ ((N.factorization 5 + 1) * den - num) ≤
      K ^ den * ((5 - 1 : ℕ) : ℚ) ^ num *
        (radical (sigma (5 ^ N.factorization 5)) : ℚ) ^ num := by
  have hval : 4 ≤ N.factorization 5 := le_trans (by decide : 4 ≤ 6) (val_5_ge_6 h_qpn h5)
  exact qpn_abc_local_sigma_radical_lower_bound h_qpn h5 hval h_abc hε_pos hε_lt hK_pos

/-- Valuation bridge via `qpn_exp_mod8_3`: local prime-power ABC radical lower bound on
    `σ(p ^ v_p(N))` whenever `p ∈ N.primeFactors` and `p ≡ 3 (mod 8)` (`0 < ε < 1/4`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_local_sigma_radical_lower_bound_mod8_3
    {N p : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) (hmod : p % 8 = 3)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hK_pos : 0 < K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    (p : ℚ) ^ ((N.factorization p + 1) * den - num) ≤
      K ^ den * ((p - 1 : ℕ) : ℚ) ^ num *
        (radical (sigma (p ^ N.factorization p)) : ℚ) ^ num := by
  have hge2 := qpn_factorization_ge_two h_qpn hp
  have h4 := qpn_exp_mod8_3 h_qpn hp hmod
  have hval : 4 ≤ N.factorization p := by omega
  exact qpn_abc_local_sigma_radical_lower_bound h_qpn hp hval h_abc hε_pos hε_lt hK_pos

/-- Valuation bridge via `val_ge_6_of_mod8_5`: local prime-power ABC radical lower bound on
    `σ(p ^ v_p(N))` whenever `p ∈ N.primeFactors` and `p ≡ 5 (mod 8)` (`0 < ε < 1/4`). -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_local_sigma_radical_lower_bound_mod8_5
    {N p : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) (hmod : p % 8 = 5)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hK_pos : 0 < K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    (p : ℚ) ^ ((N.factorization p + 1) * den - num) ≤
      K ^ den * ((p - 1 : ℕ) : ℚ) ^ num *
        (radical (sigma (p ^ N.factorization p)) : ℚ) ^ num := by
  have hval : 4 ≤ N.factorization p :=
    le_trans (by decide : 4 ≤ 6) (val_ge_6_of_mod8_5 h_qpn hp hmod)
  exact qpn_abc_local_sigma_radical_lower_bound h_qpn hp hval h_abc hε_pos hε_lt hK_pos

/-- Sharp local effective search box bridge for squarefull local divisor sums `σ(p ^ v_p(N))`
    arising from quasiperfect prime factors with `v_p(N) ≥ 4` under `ABCConjectureStatement ε K`
    with `0 < ε < 1/4` and `0 < K`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_local_squarefull_effective_box
    {N p : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (hval : 4 ≤ N.factorization p) (hsqf : IsSquarefull (sigma (p ^ N.factorization p)))
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hK_pos : 0 < K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    let E_loc := 2 * (N.factorization p + 1) * den - (N.factorization p + 4) * num
    p ≤ natRootFloor (10 * den - 8 * num) (K ^ (2 * den)) ∧
      (3 : ℚ) ^ E_loc ≤ K ^ (2 * den) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_odd : Odd p := Nat.odd_iff.mpr (qpn_prime_odd h_qpn hp)
  obtain ⟨e, he_eq⟩ := qpn_factorization_even h_qpn p
  have he_ge_2 : 2 ≤ e := by omega
  rw [he_eq] at hsqf ⊢
  exact abc_prime_pow_sigma_squarefull_effective_box h_abc hε_pos hε_lt hK_pos
    hp_prime hp_odd he_ge_2 hsqf

/-- Conditional finiteness of squarefull local prime-power divisor sums `σ(p^(2e))`
    arising from quasiperfect prime factors with `v_p(N) ≥ 4`, under `ABCConjectureStatement ε K`
    with `0 < ε < 1/4` and `0 < K`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_local_squarefull_finiteness
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1 / 4) (hK_pos : 0 < K) :
    Set.Finite {pe : ℕ × ℕ |
      ∃ N : ℕ, IsQuasiperfect N ∧ pe.1 ∈ N.primeFactors ∧
        N.factorization pe.1 = 2 * pe.2 ∧ 4 ≤ N.factorization pe.1 ∧
        IsSquarefull (sigma (pe.1 ^ (2 * pe.2)))} := by
  have hfin := abc_prime_pow_sigma_squarefull_finiteness h_abc hε_pos hε_lt hK_pos
  apply hfin.subset
  intro ⟨p, e⟩ ⟨N, h_qpn, hp, hfac, hval, hsqf⟩
  dsimp only at hp hfac hval hsqf ⊢
  refine ⟨Nat.prime_of_mem_primeFactors hp, Nat.odd_iff.mpr (qpn_prime_odd h_qpn hp), ?_, hsqf⟩
  omega

/-! ### Part 4: Conditional Chebyshev Smoothness Growth Bridge (`status: "conjectural"`) -/

/-- Conditional logarithmic growth lower bound on `largestPrimeFactor (2 * N + 1)` under
    the ABC conjecture with `0 < ε < 1` and `0 < K`, expressed with cleared integer exponents
    in `ℚ` via the Layer 1 Chebyshev primorial bound `radical n ≤ 4 ^ (P^+(n))`:
    `2 ^ (2 * den) * N ^ (2 * den - num) ≤ K ^ (2 * den) * 2 ^ (2 * num) * 4 ^ (2 * num * P^+(2N+1))`. -/
@[ualbf_conjectural_theorem]
theorem qpn_abc_sigma_largest_prime_factor_log_lower_bound
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hK_pos : 0 < K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num) ≤
      K ^ (2 * den) * 2 ^ (2 * num) *
        (4 : ℚ) ^ (2 * num * largestPrimeFactor (2 * N + 1)) := by
  dsimp only
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  have h_rad_lb := qpn_abc_radical_sigma_lower_bound h_qpn h_abc hε_pos hε_lt hK_pos
  dsimp only at h_rad_lb
  rw [h_qpn.2] at h_rad_lb
  have h_cheb_nat : radical (2 * N + 1) ≤ 4 ^ largestPrimeFactor (2 * N + 1) :=
    radical_le_four_pow_sup_primeFactors (2 * N + 1)
  have h_cheb_q : (radical (2 * N + 1) : ℚ) ≤ (4 : ℚ) ^ largestPrimeFactor (2 * N + 1) := by
    exact_mod_cast h_cheb_nat
  have h_pow_le :
      (radical (2 * N + 1) : ℚ) ^ (2 * num) ≤
        (4 : ℚ) ^ (2 * num * largestPrimeFactor (2 * N + 1)) := by
    calc (radical (2 * N + 1) : ℚ) ^ (2 * num)
        ≤ ((4 : ℚ) ^ largestPrimeFactor (2 * N + 1)) ^ (2 * num) :=
          pow_le_pow_left₀ (by positivity) h_cheb_q (2 * num)
      _ = (4 : ℚ) ^ (2 * num * largestPrimeFactor (2 * N + 1)) := by
          rw [← pow_mul, mul_comm]
  calc 2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num)
      ≤ K ^ (2 * den) * 2 ^ (2 * num) * (radical (2 * N + 1) : ℚ) ^ (2 * num) := h_rad_lb
    _ ≤ K ^ (2 * den) * 2 ^ (2 * num) *
          (4 : ℚ) ^ (2 * num * largestPrimeFactor (2 * N + 1)) :=
        mul_le_mul_of_nonneg_left h_pow_le (by positivity)

end UALBF.QPN.ABCBridge
