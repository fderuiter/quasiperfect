import UALBF.Basic
import UALBF.Pure.ABCConjecture
import UALBF.QPN.BasicProperties
import Mathlib.Data.Set.Finite.Basic

/-!
# Conditional ABC-to-QPN Bridge (Layer 2)

Connects `IsQuasiperfect N` directly to `ABCConjectureStatement ε K` on the
coprime triple `(2 * m^2, 1, 2 * m^2 + 1)` via `qpn_is_odd_square` and
`qpn_coprime_sigma`:

1. `qpn_abc_radical_sigma_lower_bound`: under ABC with `0 < ε < 1`, proves the
   cleared-denominator rational lower bound on `radical (sigma N)` equivalent to
   `rad(σ(N)) ≥ c · N^((1 - ε) / (2 * (1 + ε)))`.
2. `qpn_abc_powerful_finiteness`: under ABC, proves that the set of
   `(α, β)`-powerful quasiperfect numbers with `(1 + ε) * (α + 2 * β) < 2`
   is finite (`Set.Finite`).
-/

namespace UALBF.QPN.ABCBridge

open UALBF
open UALBF.Pure.ABCConjecture
open UALBF.QPN.BasicProperties

/-- Extract the odd square root `m` of a quasiperfect number `N = m^2` together
    with its coprimality to `sigma N = 2 * m^2 + 1`. -/
lemma qpn_odd_square_coprime_triple {N : ℕ} (h_qpn : IsQuasiperfect N) :
    ∃ m : ℕ, m > 0 ∧ Odd m ∧ N = m ^ 2 ∧ sigma N = 2 * m ^ 2 + 1 ∧
      Nat.Coprime (2 * m ^ 2) (sigma N) := by
  obtain ⟨h_odd_N, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have hm_pos : m > 0 := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hm_sq
    simp at hm_sq
    have := h_qpn.1
    omega
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with h_even | h_odd
    · exfalso
      have h_even_sq : Even (m ^ 2) := h_even.pow_of_ne_zero (by norm_num)
      rw [← hm_sq] at h_even_sq
      exact (Nat.not_even_iff_odd.mpr h_odd_N) h_even_sq
    · exact h_odd
  have h_sigma : sigma N = 2 * m ^ 2 + 1 := by
    rw [h_qpn.2, hm_sq]
  have h_cop_N : Nat.Coprime N (sigma N) := qpn_coprime_sigma h_qpn
  have h_cop_2 : Nat.Coprime 2 (sigma N) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two, h_sigma]
    omega
  have h_cop_2m2 : Nat.Coprime (2 * m ^ 2) (sigma N) := by
    rw [← hm_sq]
    exact h_cop_2.mul_left h_cop_N
  exact ⟨m, hm_pos, hm_odd, hm_sq, h_sigma, h_cop_2m2⟩

/-- Conditional ABC lower bound on `radical (sigma N)` for a quasiperfect number `N`.
    In cleared-denominator rational form, this is equivalent to
    `rad(σ(N)) ≥ c · N^((1 - ε) / (2 * (1 + ε)))`. -/
theorem qpn_abc_radical_sigma_lower_bound
    {N : ℕ} {ε K : ℚ}
    (h_qpn : IsQuasiperfect N)
    (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) (hK : 0 < K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num) ≤
      K ^ (2 * den) * 2 ^ (2 * num) * (radical (sigma N) : ℚ) ^ (2 * num) := by
  dsimp only
  obtain ⟨m, hm_pos, hm_odd, hm_sq, h_sigma, _⟩ := qpn_odd_square_coprime_triple h_qpn
  have h_pure := abc_two_sq_succ_radical_lower_bound h_abc hε_pos hε_lt hK hm_pos hm_odd
  rw [← h_sigma, ← hm_sq] at h_pure
  exact h_pure

/-- A number `N = m^2` is `(p_a / q_a, p_b / q_b)`-powerful if
    `rad(m)^{q_a} ≤ m^{p_a}` and `rad(σ(N))^{q_b} ≤ σ(N)^{p_b}`. -/
def IsAlphaBetaPowerful (N p_a q_a p_b q_b : ℕ) : Prop :=
  ∃ m : ℕ, N = m ^ 2 ∧
    (radical m : ℚ) ^ q_a ≤ (m : ℚ) ^ p_a ∧
    (radical (sigma N) : ℚ) ^ q_b ≤ (sigma N : ℚ) ^ p_b

/-- Conditional ABC upper bound on `2 * N + 1` for any `(α, β)`-powerful
    quasiperfect number `N` when `(1 + ε) * (α + 2 * β) < 2`. -/
theorem qpn_abc_powerful_bound
    {N p_a q_a p_b q_b : ℕ} {ε K : ℚ}
    (h_qpn : IsQuasiperfect N)
    (h_pow : IsAlphaBetaPowerful N p_a q_a p_b q_b)
    (h_abc : ABCConjectureStatement ε K)
    (hK : 0 < K)
    (h_gap : (1 + ε).num.natAbs * (p_a * q_b + 2 * p_b * q_a) <
      2 * (1 + ε).den * q_a * q_b) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    let E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
    (2 * (N : ℚ) + 1) ^ E_gap ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) := by
  dsimp only
  obtain ⟨m, hm_pos, hm_odd, hm_sq, h_sigma, _⟩ := qpn_odd_square_coprime_triple h_qpn
  obtain ⟨m', hm'_sq, h_rad_m', h_rad_s⟩ := h_pow
  have hm_eq : m' = m := by
    have h_sq_eq : m' ^ 2 = m ^ 2 := by rw [← hm'_sq, hm_sq]
    nlinarith
  rw [hm_eq] at h_rad_m'
  rw [h_sigma] at h_rad_s
  have h_pure := abc_two_sq_succ_powerful_bound h_abc hK hm_pos hm_odd h_rad_m' h_rad_s h_gap
  rw [← hm_sq] at h_pure
  push_cast at h_pure
  exact h_pure

/-- Conditional ABC finiteness theorem: for any rational exponents `α = p_a / q_a`
    and `β = p_b / q_b` satisfying `(1 + ε) * (α + 2 * β) < 2`, there are only
    finitely many `(α, β)`-powerful quasiperfect numbers. -/
theorem qpn_abc_powerful_finiteness
    {p_a q_a p_b q_b : ℕ} {ε K : ℚ}
    (h_abc : ABCConjectureStatement ε K)
    (_hε_pos : 0 < ε) (hK : 0 < K)
    (h_gap : (1 + ε).num.natAbs * (p_a * q_b + 2 * p_b * q_a) <
      2 * (1 + ε).den * q_a * q_b) :
    Set.Finite {N | IsQuasiperfect N ∧ IsAlphaBetaPowerful N p_a q_a p_b q_b} := by
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  set E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
  set M : ℚ := (K ^ den * 2 ^ num) ^ (2 * q_a * q_b)
  set B : ℕ := M.num.natAbs
  have h_E_pos : 1 ≤ E_gap := Nat.sub_pos_of_lt h_gap
  have hM_nonneg : 0 ≤ M := by positivity
  have hM_le_B : M ≤ (B : ℚ) := by
    have hnum_nonneg : 0 ≤ M.num := Rat.num_nonneg.mpr hM_nonneg
    have h_natAbs : (B : ℚ) = (M.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nonneg]
    have hden_ge_one : (1 : ℚ) ≤ (M.den : ℚ) := by exact_mod_cast M.pos
    have hnum_q_nonneg : (0 : ℚ) ≤ (M.num : ℚ) := by exact_mod_cast hnum_nonneg
    calc M = (M.num : ℚ) / (M.den : ℚ) := (Rat.num_div_den M).symm
      _ ≤ (M.num : ℚ) := div_le_self hnum_q_nonneg hden_ge_one
      _ = (B : ℚ) := h_natAbs.symm
  refine (Finset.range (B + 1)).finite_toSet.subset ?_
  intro N ⟨h_qpn, h_pow⟩
  have h_bound := qpn_abc_powerful_bound h_qpn h_pow h_abc hK h_gap
  have h_one_le : (1 : ℚ) ≤ 2 * (N : ℚ) + 1 := by
    have : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
    linarith
  have h_pow_ge : (2 * (N : ℚ) + 1) ^ 1 ≤ (2 * (N : ℚ) + 1) ^ E_gap :=
    pow_le_pow_right₀ h_one_le h_E_pos
  rw [pow_one] at h_pow_ge
  have hN_le_q : (N : ℚ) ≤ (B : ℚ) := by linarith
  have hN_le : N ≤ B := by exact_mod_cast hN_le_q
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hN_le))

end UALBF.QPN.ABCBridge
