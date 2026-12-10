import UALBF.Basic
import UALBF.Pure.ABCConjecture
import UALBF.QPN.BasicProperties
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Rat.Floor

/-!
# Conditional ABC-to-QPN Bridge (Layer 2)

Connects `IsQuasiperfect N` to `UALBF.Pure.ABCConjecture.ABCConjectureStatement` on
the coprime ABC triple `(2 * m^2, 1, 2 * m^2 + 1)` where `N = m^2` is an odd square
(`qpn_is_odd_square`) and `Nat.Coprime N (sigma N)` (`qpn_coprime_sigma`).

All theorems in this module are explicitly conditional on `ABCConjectureStatement`
and are never treated as unconditional bounds.
-/

namespace UALBF.QPN.ABCBridge

open UALBF
open UALBF.Pure.ABCConjecture
open UALBF.QPN.BasicProperties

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

/-- Conditional lower bound on `radical (sigma N)` for any quasiperfect number `N` under
    the ABC conjecture with `0 < ε < 1` and `0 < K`.

    In cleared-denominator rational form with `num = (1 + ε).num.natAbs` and
    `den = (1 + ε).den`, this proves:
    `2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num) ≤ K ^ (2 * den) * 2 ^ (2 * num) * (radical (sigma N) : ℚ) ^ (2 * num)`,
    which is equivalent to `rad(σ(N)) ≥ c · N ^ ((1 - ε) / (2 * (1 + ε)))`. -/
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

/-- `(α, β)`-powerful condition on a square `N = m^2` and `σ(N)` for rational exponents
    `α = p_a / q_a` and `β = p_b / q_b`, expressed with cleared integer exponents in `ℚ`:
    `(radical m : ℚ) ^ q_a ≤ (m : ℚ) ^ p_a` and
    `(radical (sigma N) : ℚ) ^ q_b ≤ (sigma N : ℚ) ^ p_b`. -/
def IsAlphaBetaPowerful (N p_a q_a p_b q_b : ℕ) : Prop :=
  ∃ m : ℕ, N = m ^ 2 ∧
    (radical m : ℚ) ^ q_a ≤ (m : ℚ) ^ p_a ∧
    (radical (sigma N) : ℚ) ^ q_b ≤ (sigma N : ℚ) ^ p_b

/-- Conditional upper bound on `2 * N + 1` for an `(α, β)`-powerful quasiperfect number `N`
    under the ABC conjecture when `(1 + ε)(α + 2β) < 2`. -/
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
    ((2 * N + 1 : ℕ) : ℚ) ^ E_gap ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) := by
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

/-- Conditional finiteness of `(α, β)`-powerful quasiperfect numbers under the ABC conjecture
    whenever `(1 + ε)(α + 2β) < 2` (equivalently
    `num * (p_a * q_b + 2 * p_b * q_a) < 2 * den * q_a * q_b`). -/
theorem qpn_abc_powerful_finiteness
    {ε K : ℚ} (h_abc : ABCConjectureStatement ε K)
    (hε_pos : 0 < ε) (hK_pos : 0 < K)
    (p_a q_a p_b q_b : ℕ)
    (h_exp : (1 + ε).num.natAbs * (p_a * q_b + 2 * p_b * q_a) < 2 * (1 + ε).den * q_a * q_b) :
    Set.Finite {N : ℕ | IsQuasiperfect N ∧ IsAlphaBetaPowerful N p_a q_a p_b q_b} := by
  set num := (1 + ε).num.natAbs
  set den := (1 + ε).den
  set E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * p_b * q_a)
  set B : ℚ := (K ^ den * 2 ^ num) ^ (2 * q_a * q_b)
  set M : ℕ := Nat.ceil B
  have hE_pos : 1 ≤ E_gap := Nat.sub_pos_of_lt h_exp
  apply (Set.finite_Iic M).subset
  intro N ⟨h_qpn, h_pow⟩
  have h_bound := qpn_abc_powerful_bound h_qpn h_pow h_abc hε_pos hK_pos h_exp
  dsimp only at h_bound
  have hC_ge_one : (1 : ℚ) ≤ ((2 * N + 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 1 ≤ 2 * N + 1)
  have hC_le_pow : ((2 * N + 1 : ℕ) : ℚ) ≤ ((2 * N + 1 : ℕ) : ℚ) ^ E_gap := by
    calc ((2 * N + 1 : ℕ) : ℚ)
        = ((2 * N + 1 : ℕ) : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ ((2 * N + 1 : ℕ) : ℚ) ^ E_gap := pow_le_pow_right₀ hC_ge_one hE_pos
  have hN_le_B : (N : ℚ) ≤ B := by
    have hN_le_C : (N : ℚ) ≤ ((2 * N + 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : N ≤ 2 * N + 1)
    exact le_trans hN_le_C (le_trans hC_le_pow h_bound)
  have hN_le_M : (N : ℚ) ≤ (M : ℚ) := le_trans hN_le_B (Nat.le_ceil B)
  exact_mod_cast hN_le_M

end UALBF.QPN.ABCBridge
