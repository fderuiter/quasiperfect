import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import UALBF.Pure.ABCConjecture
import UALBF.Pure.Zsigmondy
import UALBF.QPN.BasicProperties

/-!
# Dual Unconditional and Conditional Radical Bridge for Quasiperfect Numbers

Layer 2 (QPN Theory): connects `radical`, `IsQuasiperfect N`, and Zsigmondy's
primitive prime-divisor theorem unconditionally, and layers the ABC-conditional
lower bound and `(α, β)`-powerful finiteness theorems on the exact same
`(2 * m ^ 2, 1, 2 * m ^ 2 + 1)` decomposition.

## Unconditional Theorems (zero `ABCConjectureStatement` dependency)
- `qpn_radical_sq_le`: `(radical N) ^ 2 ≤ N`.
- `qpn_radical_triple_eq`: `radical (2 * m ^ 2 * 1 * sigma N) = 2 * radical m * radical (sigma N)`.
- `qpn_zsigmondy_sigma_smoothness_obstruction`: for any `p ∈ N.primeFactors` with
  `N.factorization p = 2 * e`, there exists an odd prime `q` with `q ∣ radical (sigma N)`,
  `¬ (q ∣ N)`, and `4 * e + 3 ≤ q`; hence `4 * e + 3 ≤ radical (sigma N)` and `sigma N`
  is not `B`-smooth whenever `B < 4 * e + 3`.

## Conditional Theorems (explicitly parameterized by `ABCConjectureStatement ε K`)
- `qpn_abc_radical_sigma_lower_bound`:
  `2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num) ≤ K ^ (2 * den) * 2 ^ (2 * num) * (radical (sigma N) : ℚ) ^ (2 * num)`.
- `qpn_abc_powerful_finiteness`:
  for `(α, β)`-powerful QPNs with `(1 + ε) * (α + 2 * β) < 2`, proves both the explicit
  upper bound `(2 * N + 1 : ℚ) ^ E_gap ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b)` and
  `Set.Finite` for that class.
-/

namespace UALBF.QPN.RadicalBridge

open Nat
open UALBF
open UALBF.Pure.ABCConjecture
open UALBF.Pure.Zsigmondy
open UALBF.QPN.BasicProperties

/-! ### Unconditional Radical and Smoothness Theorems -/

/-- For every quasiperfect number `N`, `(radical N) ^ 2 ≤ N`.
    Immediate from `qpn_is_odd_square` (`N = m ^ 2`), `radical_pow_two`, and `radical_le_self`. -/
theorem qpn_radical_sq_le {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (radical N) ^ 2 ≤ N := by
  obtain ⟨_, m, hm⟩ := qpn_is_odd_square h_qpn
  rw [hm, radical_pow_two]
  exact Nat.pow_le_pow_left (radical_le_self m) 2

/-- For every quasiperfect number `N = m ^ 2`, the radical of the ABC triple
    `(2 * m ^ 2, 1, sigma N)` factors exactly as `2 * radical m * radical (sigma N)`. -/
theorem qpn_radical_triple_eq {N m : ℕ} (h_qpn : IsQuasiperfect N) (hm : N = m ^ 2) :
    radical (2 * m ^ 2 * 1 * sigma N) = 2 * radical m * radical (sigma N) := by
  have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
  have h_odd_sigma : Odd (sigma N) := qpn_sigma_odd h_qpn
  have h_cop_2_N : Nat.Coprime 2 N := Nat.coprime_two_left.mpr h_odd_N
  have h_cop_2_sigma : Nat.Coprime 2 (sigma N) := Nat.coprime_two_left.mpr h_odd_sigma
  have h_cop_2_prod : Nat.Coprime 2 (N * sigma N) := h_cop_2_N.mul_right h_cop_2_sigma
  have h_cop_N_sigma : Nat.Coprime N (sigma N) := qpn_coprime_sigma h_qpn
  have h_eq : 2 * m ^ 2 * 1 * sigma N = 2 * (N * sigma N) := by
    rw [hm]
    ring
  rw [h_eq, radical_mul_of_coprime h_cop_2_prod, radical_mul_of_coprime h_cop_N_sigma,
    radical_prime Nat.prime_two, hm, radical_pow_two]
  ring

/-- Helper: if `ExactValuation p k N` for prime `p`, then `sigma (p ^ k) ∣ sigma N`. -/
private lemma sigma_pow_dvd_sigma_of_exact_val {N p k : ℕ} (hp : p.Prime)
    (h_exact : ExactValuation p k N) :
    sigma (p ^ k) ∣ sigma N := by
  obtain ⟨r, hr⟩ := h_exact.1
  have hr_not_dvd : ¬ (p ∣ r) := by
    intro h_p_dvd_r
    obtain ⟨t, ht⟩ := h_p_dvd_r
    have h_contra : p ^ (k + 1) ∣ N := by
      rw [hr, ht, pow_add, pow_one]
      exact ⟨t, by rw [Nat.mul_assoc]⟩
    exact h_exact.2 h_contra
  have h_cop : Nat.Coprime (p ^ k) r :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hr_not_dvd)
  have h_sigma_mul : sigma N = sigma (p ^ k) * sigma r := by
    rw [hr]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul h_cop
  rw [h_sigma_mul]
  exact dvd_mul_right _ _

/-- Unconditional Zsigmondy smoothness obstruction on `sigma N`:
    for any quasiperfect number `N` and any `p ∈ N.primeFactors` with
    `N.factorization p = 2 * e`, there exists an odd prime `q` with
    `q ∣ radical (sigma N)`, `¬ (q ∣ N)`, and `4 * e + 3 ≤ q`.
    Consequently `4 * e + 3 ≤ radical (sigma N)` and `sigma N` is not `B`-smooth
    whenever `B < 4 * e + 3`. -/
theorem qpn_zsigmondy_sigma_smoothness_obstruction {N p e : ℕ}
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (he_eq : N.factorization p = 2 * e) :
    (∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ radical (sigma N) ∧ ¬ (q ∣ N) ∧ 4 * e + 3 ≤ q) ∧
      4 * e + 3 ≤ radical (sigma N) ∧
      (∀ B : ℕ, B < 4 * e + 3 → ¬ (∀ r ∈ (sigma N).primeFactors, r ≤ B)) := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd_N : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hp_ge_3 : 3 ≤ p := by
    have h_odd_N : Odd N := (qpn_is_odd_square h_qpn).1
    have hp_ne_2 : p ≠ 2 := by
      rintro rfl
      obtain ⟨k, hk⟩ := h_odd_N
      obtain ⟨c, hc⟩ := hp_dvd_N
      omega
    have := hp_prime.two_le
    omega
  have h_even := qpn_factorization_even h_qpn p
  have h_ge_two := qpn_factorization_ge_two h_qpn hp
  have he_ge_3 : 2 * e + 1 ≥ 3 := by omega
  obtain ⟨q, hq_prime, hq_dvd_sigma_pp, _, hq_mod⟩ :=
    zsigmondy_theorem p e hp_prime hp_ge_3 he_ge_3
  have h_exact : ExactValuation p (2 * e) N := by
    have h_ex := qpn_exact_val h_qpn hp
    rwa [he_eq] at h_ex
  have h_sigma_pp_dvd : sigma (p ^ (2 * e)) ∣ sigma N :=
    sigma_pow_dvd_sigma_of_exact_val hp_prime h_exact
  have hq_dvd_sigma : q ∣ sigma N := dvd_trans hq_dvd_sigma_pp h_sigma_pp_dvd
  have h_sigma_pos : 0 < sigma N := by
    rw [h_qpn.2]
    omega
  have hq_odd : Odd q := by
    have h_odd_sigma : Odd (sigma N) := qpn_sigma_odd h_qpn
    cases Nat.even_or_odd q with
    | inr ho => exact ho
    | inl hev =>
      obtain ⟨k, hk⟩ := hev
      obtain ⟨c, hc⟩ := hq_dvd_sigma
      obtain ⟨t, ht⟩ := h_odd_sigma
      have h_even_sig : sigma N = 2 * (k * c) := by
        rw [hc, hk]
        ring
      omega
  have hq_not_dvd_N : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd_sigma_pp
  have hq_dvd_rad : q ∣ radical (sigma N) :=
    prime_dvd_radical_of_dvd hq_prime h_sigma_pos.ne' hq_dvd_sigma
  have hq_ge : 4 * e + 3 ≤ q := by
    have h_div_mod := (Nat.div_add_mod q (2 * e + 1)).symm
    rw [hq_mod] at h_div_mod
    set k := q / (2 * e + 1)
    have hk_ne_0 : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero, zero_add] at h_div_mod
      have := hq_prime.two_le
      omega
    have hk_ne_1 : k ≠ 1 := by
      intro hk1
      rw [hk1, mul_one] at h_div_mod
      obtain ⟨t, ht⟩ := hq_odd
      omega
    have hk_ge_2 : 2 ≤ k := by
      rcases k with _ | _ | m
      · exact absurd rfl hk_ne_0
      · exact absurd rfl hk_ne_1
      · exact Nat.le_add_left 2 m
    have h_mul : (2 * e + 1) * 2 ≤ (2 * e + 1) * k :=
      Nat.mul_le_mul_left (2 * e + 1) hk_ge_2
    omega
  have h_rad_ge : 4 * e + 3 ≤ radical (sigma N) := by
    have h_rad_pos : 0 < radical (sigma N) := radical_pos h_sigma_pos
    exact le_trans hq_ge (Nat.le_of_dvd h_rad_pos hq_dvd_rad)
  have h_not_smooth : ∀ B : ℕ, B < 4 * e + 3 → ¬ (∀ r ∈ (sigma N).primeFactors, r ≤ B) := by
    intro B hB h_smooth
    have hq_mem : q ∈ (sigma N).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_sigma, h_sigma_pos.ne'⟩
    have hq_le_B : q ≤ B := h_smooth q hq_mem
    omega
  exact ⟨⟨q, hq_prime, hq_odd, hq_dvd_rad, hq_not_dvd_N, hq_ge⟩, h_rad_ge, h_not_smooth⟩

/-! ### Conditional ABC Theorems -/

/-- Helper: for `0 < ε` in `ℚ`, `((1 + ε).num.natAbs : ℚ) = (1 + ε) * ((1 + ε).den : ℚ)`. -/
private lemma rat_num_natAbs_eq_mul_den {r : ℚ} (hr : 0 ≤ r) :
    (r.num.natAbs : ℚ) = r * (r.den : ℚ) := by
  have h_num_nonneg : 0 ≤ r.num := Rat.num_nonneg.mpr hr
  have h_int : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg h_num_nonneg
  have h_cast : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    rw [← Int.cast_natCast, h_int]
  rw [h_cast]
  exact (Rat.mul_den_eq_num r).symm

/-- Conditional ABC lower bound on `radical (sigma N)`:
    for any quasiperfect number `N` and `ABCConjectureStatement ε K` with `0 < ε < 1`, `0 < K`,
    we have `2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num) ≤ K ^ (2 * den) * 2 ^ (2 * num) * (radical (sigma N) : ℚ) ^ (2 * num)`. -/
theorem qpn_abc_radical_sigma_lower_bound {N : ℕ}
    (h_qpn : IsQuasiperfect N)
    (ε K : ℚ) (hε_pos : 0 < ε) (hε_lt : ε < 1) (hK_pos : 0 < K)
    (h_abc : ABCConjectureStatement ε K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num) ≤
      K ^ (2 * den) * 2 ^ (2 * num) * (radical (sigma N) : ℚ) ^ (2 * num) := by
  intro num den
  obtain ⟨_, m, hm⟩ := qpn_is_odd_square h_qpn
  have h_abc_inst := h_abc (2 * m ^ 2) 1 (sigma N)
    (by rw [← hm]; have := h_qpn.1; omega)
    (by decide)
    (Nat.coprime_one_right _)
    (by rw [← hm, h_qpn.2])
  have h_rad_eq : radical (2 * m ^ 2 * 1 * sigma N) = 2 * radical m * radical (sigma N) :=
    qpn_radical_triple_eq h_qpn hm
  rw [h_rad_eq] at h_abc_inst
  have h_rad_m_le : (radical m : ℚ) ≤ (m : ℚ) := by
    exact_mod_cast radical_le_self m
  have h_rad_prod_le :
      ((2 * radical m * radical (sigma N) : ℕ) : ℚ) ≤
        2 * (m : ℚ) * (radical (sigma N) : ℚ) := by
    push_cast
    have h_rad_sig_nonneg : (0 : ℚ) ≤ (radical (sigma N) : ℚ) := Nat.cast_nonneg _
    nlinarith
  have h_pow_le :
      ((2 * radical m * radical (sigma N) : ℕ) : ℚ) ^ num ≤
        (2 * (m : ℚ) * (radical (sigma N) : ℚ)) ^ num := by
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_rad_prod_le num
  have h_2N_le_sigma : (2 * (N : ℚ)) ≤ (sigma N : ℚ) := by
    rw [h_qpn.2]
    push_cast
    linarith
  have h_lhs_le : (2 * (N : ℚ)) ^ den ≤ (sigma N : ℚ) ^ den :=
    pow_le_pow_left₀ (by positivity) h_2N_le_sigma den
  have h_K_pow_nonneg : 0 ≤ K ^ den := pow_nonneg hK_pos.le den
  have h_step :
      (2 * (N : ℚ)) ^ den ≤
        K ^ den * (2 * (m : ℚ) * (radical (sigma N) : ℚ)) ^ num := by
    calc (2 * (N : ℚ)) ^ den
        ≤ (sigma N : ℚ) ^ den := h_lhs_le
      _ ≤ K ^ den * ((2 * radical m * radical (sigma N) : ℕ) : ℚ) ^ num := h_abc_inst
      _ ≤ K ^ den * (2 * (m : ℚ) * (radical (sigma N) : ℚ)) ^ num :=
          mul_le_mul_of_nonneg_left h_pow_le h_K_pow_nonneg
  have h_sq :
      ((2 * (N : ℚ)) ^ den) ^ 2 ≤
        (K ^ den * (2 * (m : ℚ) * (radical (sigma N) : ℚ)) ^ num) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_step 2
  have h_m_sq : (m : ℚ) ^ 2 = (N : ℚ) := by
    exact_mod_cast hm.symm
  have h_num_lt_2den : num < 2 * den := by
    have h_eq := rat_num_natAbs_eq_mul_den (r := 1 + ε) (by linarith)
    have h_den_pos : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr (1 + ε).pos
    have h_lt_q : (num : ℚ) < (2 * den : ℚ) := by
      have : (num : ℚ) = (1 + ε) * (den : ℚ) := h_eq
      nlinarith
    exact_mod_cast h_lt_q
  have h_lhs_rewrite :
      ((2 * (N : ℚ)) ^ den) ^ 2 =
        (2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num)) * (N : ℚ) ^ num := by
    have h_exp : 2 * den - num + num = 2 * den := Nat.sub_add_cancel h_num_lt_2den.le
    calc ((2 * (N : ℚ)) ^ den) ^ 2
        = 2 ^ (2 * den) * (N : ℚ) ^ (2 * den) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          ring
      _ = 2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num + num) := by rw [h_exp]
      _ = 2 ^ (2 * den) * ((N : ℚ) ^ (2 * den - num) * (N : ℚ) ^ num) := by rw [pow_add]
      _ = (2 ^ (2 * den) * (N : ℚ) ^ (2 * den - num)) * (N : ℚ) ^ num := by ring
  have h_rhs_rewrite :
      (K ^ den * (2 * (m : ℚ) * (radical (sigma N) : ℚ)) ^ num) ^ 2 =
        (K ^ (2 * den) * 2 ^ (2 * num) * (radical (sigma N) : ℚ) ^ (2 * num)) * (N : ℚ) ^ num := by
    calc (K ^ den * (2 * (m : ℚ) * (radical (sigma N) : ℚ)) ^ num) ^ 2
        = K ^ (2 * den) * 2 ^ (2 * num) * ((m : ℚ) ^ 2) ^ num *
            (radical (sigma N) : ℚ) ^ (2 * num) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
          have h_swap : (m : ℚ) ^ (num * 2) = ((m : ℚ) ^ 2) ^ num := by
            rw [← pow_mul, mul_comm]
          rw [h_swap]
          ring
      _ = (K ^ (2 * den) * 2 ^ (2 * num) * (radical (sigma N) : ℚ) ^ (2 * num)) *
            (N : ℚ) ^ num := by
          rw [h_m_sq]
          ring
  rw [h_lhs_rewrite, h_rhs_rewrite] at h_sq
  have hN_pow_pos : (0 : ℚ) < (N : ℚ) ^ num := pow_pos (Nat.cast_pos.mpr h_qpn.1) num
  exact le_of_mul_le_mul_right h_sq hN_pow_pos

/-- Conditional ABC finiteness theorem for `(α, β)`-powerful quasiperfect numbers:
    if `0 < ε`, `0 < K`, `0 ≤ α`, `0 ≤ β`, `(1 + ε) * (α + 2 * β) < 2`, and
    `ABCConjectureStatement ε K`, then every `(α, β)`-powerful QPN `N` satisfies
    `(2 * N + 1 : ℚ) ^ E_gap ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b)`,
    where `E_gap = 2 * den * q_a * q_b - num * (p_a * q_b + 2 * q_a * p_b) > 0`,
    and the set of all such quasiperfect numbers is finite. -/
theorem qpn_abc_powerful_finiteness
    (ε K α β : ℚ)
    (hε_pos : 0 < ε) (hK_pos : 0 < K)
    (hα_nonneg : 0 ≤ α) (hβ_nonneg : 0 ≤ β)
    (h_gap : (1 + ε) * (α + 2 * β) < 2)
    (h_abc : ABCConjectureStatement ε K) :
    let num := (1 + ε).num.natAbs
    let den := (1 + ε).den
    let p_a := α.num.natAbs
    let q_a := α.den
    let p_b := β.num.natAbs
    let q_b := β.den
    let E_gap := 2 * den * q_a * q_b - num * (p_a * q_b + 2 * q_a * p_b)
    (∀ N : ℕ, IsQuasiperfect N →
      (radical N : ℚ) ^ (2 * q_a) ≤ (N : ℚ) ^ p_a →
      (radical (sigma N) : ℚ) ^ q_b ≤ (sigma N : ℚ) ^ p_b →
      (2 * N + 1 : ℚ) ^ E_gap ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b)) ∧
    {N : ℕ | IsQuasiperfect N ∧
      (radical N : ℚ) ^ (2 * q_a) ≤ (N : ℚ) ^ p_a ∧
      (radical (sigma N) : ℚ) ^ q_b ≤ (sigma N : ℚ) ^ p_b}.Finite := by
  intro num den p_a q_a p_b q_b E_gap
  have h_num_eq : (num : ℚ) = (1 + ε) * (den : ℚ) :=
    rat_num_natAbs_eq_mul_den (r := 1 + ε) (by linarith)
  have h_pa_eq : (p_a : ℚ) = α * (q_a : ℚ) :=
    rat_num_natAbs_eq_mul_den (r := α) hα_nonneg
  have h_pb_eq : (p_b : ℚ) = β * (q_b : ℚ) :=
    rat_num_natAbs_eq_mul_den (r := β) hβ_nonneg
  have h_den_pos : (0 : ℚ) < (den : ℚ) := Nat.cast_pos.mpr (1 + ε).pos
  have h_qa_pos : (0 : ℚ) < (q_a : ℚ) := Nat.cast_pos.mpr α.pos
  have h_qb_pos : (0 : ℚ) < (q_b : ℚ) := Nat.cast_pos.mpr β.pos
  have h_exp_lt : num * (p_a * q_b + 2 * q_a * p_b) < 2 * den * q_a * q_b := by
    have h_lt_q :
        ((num * (p_a * q_b + 2 * q_a * p_b) : ℕ) : ℚ) <
          ((2 * den * q_a * q_b : ℕ) : ℚ) := by
      push_cast
      rw [h_num_eq, h_pa_eq, h_pb_eq]
      have h_prod_pos : (0 : ℚ) < (den : ℚ) * (q_a : ℚ) * (q_b : ℚ) := by positivity
      have h_factor :
          (1 + ε) * (den : ℚ) * (α * (q_a : ℚ) * (q_b : ℚ) + 2 * (q_a : ℚ) * (β * (q_b : ℚ))) =
            ((1 + ε) * (α + 2 * β)) * ((den : ℚ) * (q_a : ℚ) * (q_b : ℚ)) := by ring
      rw [h_factor]
      nlinarith
    exact_mod_cast h_lt_q
  have h_E_gap_pos : 1 ≤ E_gap := by omega
  have h_bound :
      ∀ N : ℕ, IsQuasiperfect N →
        (radical N : ℚ) ^ (2 * q_a) ≤ (N : ℚ) ^ p_a →
        (radical (sigma N) : ℚ) ^ q_b ≤ (sigma N : ℚ) ^ p_b →
        (2 * N + 1 : ℚ) ^ E_gap ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) := by
    intro N h_qpn h_radN h_radSig
    obtain ⟨_, m, hm⟩ := qpn_is_odd_square h_qpn
    have h_abc_inst := h_abc (2 * m ^ 2) 1 (sigma N)
      (by rw [← hm]; have := h_qpn.1; omega)
      (by decide)
      (Nat.coprime_one_right _)
      (by rw [← hm, h_qpn.2])
    have h_rad_eq : radical (2 * m ^ 2 * 1 * sigma N) = 2 * radical m * radical (sigma N) :=
      qpn_radical_triple_eq h_qpn hm
    rw [h_rad_eq] at h_abc_inst
    have h_rad_m_eq : radical m = radical N := by
      rw [hm, radical_pow_two]
    rw [h_rad_m_eq] at h_abc_inst
    have h_sig_eq : (sigma N : ℚ) = (2 * N + 1 : ℚ) := by
      rw [h_qpn.2]
      push_cast
      ring
    rw [h_sig_eq] at h_abc_inst h_radSig
    have h_pow_abc :
        ((2 * N + 1 : ℚ) ^ den) ^ (2 * q_a * q_b) ≤
          (K ^ den * ((2 * radical N * radical (sigma N) : ℕ) : ℚ) ^ num) ^ (2 * q_a * q_b) :=
      pow_le_pow_left₀ (by positivity) h_abc_inst (2 * q_a * q_b)
    have h_N_le_sig : (N : ℚ) ≤ (2 * N + 1 : ℚ) := by linarith
    have h_radN_sig : (radical N : ℚ) ^ (2 * q_a) ≤ (2 * N + 1 : ℚ) ^ p_a :=
      le_trans h_radN (pow_le_pow_left₀ (Nat.cast_nonneg _) h_N_le_sig p_a)
    have h_term1 :
        ((radical N : ℚ) ^ (2 * q_a)) ^ (num * q_b) ≤
          ((2 * N + 1 : ℚ) ^ p_a) ^ (num * q_b) :=
      pow_le_pow_left₀ (by positivity) h_radN_sig (num * q_b)
    have h_term2 :
        ((radical (sigma N) : ℚ) ^ q_b) ^ (2 * num * q_a) ≤
          ((2 * N + 1 : ℚ) ^ p_b) ^ (2 * num * q_a) :=
      pow_le_pow_left₀ (by positivity) h_radSig (2 * num * q_a)
    have h_rhs_split :
        (K ^ den * ((2 * radical N * radical (sigma N) : ℕ) : ℚ) ^ num) ^ (2 * q_a * q_b) =
          (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
            (((radical N : ℚ) ^ (2 * q_a)) ^ (num * q_b) *
              ((radical (sigma N) : ℚ) ^ q_b) ^ (2 * num * q_a)) := by
      push_cast
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      have h1 : num * (2 * q_a * q_b) = 2 * q_a * (num * q_b) := by ring
      have h2 : num * (2 * q_a * q_b) = q_b * (2 * num * q_a) := by ring
      rw [← h1, ← h2]
      ring
    have h_prod_terms :
        ((radical N : ℚ) ^ (2 * q_a)) ^ (num * q_b) *
            ((radical (sigma N) : ℚ) ^ q_b) ^ (2 * num * q_a) ≤
          (2 * N + 1 : ℚ) ^ (num * (p_a * q_b + 2 * q_a * p_b)) := by
      calc ((radical N : ℚ) ^ (2 * q_a)) ^ (num * q_b) *
              ((radical (sigma N) : ℚ) ^ q_b) ^ (2 * num * q_a)
          ≤ ((2 * N + 1 : ℚ) ^ p_a) ^ (num * q_b) *
              ((2 * N + 1 : ℚ) ^ p_b) ^ (2 * num * q_a) :=
            mul_le_mul h_term1 h_term2 (by positivity) (by positivity)
        _ = (2 * N + 1 : ℚ) ^ (p_a * (num * q_b) + p_b * (2 * num * q_a)) := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
        _ = (2 * N + 1 : ℚ) ^ (num * (p_a * q_b + 2 * q_a * p_b)) := by
            congr 1
            ring
    have h_comb :
        (2 * N + 1 : ℚ) ^ (2 * den * q_a * q_b) ≤
          (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
            (2 * N + 1 : ℚ) ^ (num * (p_a * q_b + 2 * q_a * p_b)) := by
      have h_lhs_exp :
          ((2 * N + 1 : ℚ) ^ den) ^ (2 * q_a * q_b) =
            (2 * N + 1 : ℚ) ^ (2 * den * q_a * q_b) := by
        rw [← pow_mul]
        congr 1
        ring
      rw [← h_lhs_exp]
      calc ((2 * N + 1 : ℚ) ^ den) ^ (2 * q_a * q_b)
          ≤ (K ^ den * ((2 * radical N * radical (sigma N) : ℕ) : ℚ) ^ num) ^
              (2 * q_a * q_b) := h_pow_abc
        _ = (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
              (((radical N : ℚ) ^ (2 * q_a)) ^ (num * q_b) *
                ((radical (sigma N) : ℚ) ^ q_b) ^ (2 * num * q_a)) := h_rhs_split
        _ ≤ (K ^ den * 2 ^ num) ^ (2 * q_a * q_b) *
              (2 * N + 1 : ℚ) ^ (num * (p_a * q_b + 2 * q_a * p_b)) :=
            mul_le_mul_of_nonneg_left h_prod_terms (by positivity)
    have h_exp_split :
        E_gap + num * (p_a * q_b + 2 * q_a * p_b) = 2 * den * q_a * q_b :=
      Nat.sub_add_cancel h_exp_lt.le
    rw [← h_exp_split, pow_add] at h_comb
    have h_pos_fac : (0 : ℚ) < (2 * N + 1 : ℚ) ^ (num * (p_a * q_b + 2 * q_a * p_b)) := by
      positivity
    exact le_of_mul_le_mul_right h_comb h_pos_fac
  refine ⟨h_bound, ?_⟩
  set C : ℚ := (K ^ den * 2 ^ num) ^ (2 * q_a * q_b)
  set B : ℕ := Nat.ceil C
  refine (Set.finite_Iic B).subset ?_
  intro N ⟨h_qpn, h_radN, h_radSig⟩
  have hN_pow := h_bound N h_qpn h_radN h_radSig
  have h_ge_1 : (1 : ℚ) ≤ (2 * N + 1 : ℚ) := by
    have : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
    linarith
  have h_lin : (2 * N + 1 : ℚ) ≤ (2 * N + 1 : ℚ) ^ E_gap := by
    calc (2 * N + 1 : ℚ) = (2 * N + 1 : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (2 * N + 1 : ℚ) ^ E_gap := pow_le_pow_right₀ h_ge_1 h_E_gap_pos
  have hN_le_C : (N : ℚ) ≤ C := by linarith
  have hN_le_B : (N : ℚ) ≤ (B : ℚ) := le_trans hN_le_C (Nat.le_ceil C)
  exact Nat.cast_le.mp hN_le_B

end UALBF.QPN.RadicalBridge
