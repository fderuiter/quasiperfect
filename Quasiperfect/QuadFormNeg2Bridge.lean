import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import NumberTheory.QuadFormNeg2
import Quasiperfect.Basic
import Quasiperfect.BasicProperties

/-!
# QPN Bridge: `ℤ[√(-2)]` Norm-Split Pinning and Multiplicative Lower Bounds

Layer 2 theorems connecting the pure `ℤ[√(-2)]` norm-split congruence pinning in
`NumberTheory.QuadFormNeg2` to quasiperfect numbers `n = m₀² * m₁²` with
`Nat.Coprime m₀ m₁` and modulus `D = σ(m₀²)`:

- `qpn_prefix_sq_sigma_dvd_two_mul_sq_add_one`:
  `σ(m₀²) ∣ 2(m₀ m₁)² + 1`, `Odd (σ(m₀²))`, `Nat.Coprime m₀ (σ(m₀²))`, and `Odd m₁`.
- `qpn_zsqrtd_norm_split`:
  global `ℤ[√(-2)]` norm-split factorization of `D = σ(m₀²)` inside `1 + (m₀ m₁)√(-2)`.
- `qpn_multiplier_residue_pinned`:
  `m₁ % σ(m₀²) ∈ quadFormNeg2MultiplierResidues m₀ (σ(m₀²))` with cardinality
  at most `2 ^ ω(σ(m₀²))`.
- `qpn_lower_bound_of_min_multiplier_residue` &
  `qpn_lower_bound_of_min_valid_residue` &
  `qpn_lower_bound_of_exact_prefix_sq`:
  derive multiplicative lower bounds `m₀² * rMin² ≤ n` from the minimum valid
  multiplier residue modulo `D = σ(m₀²)`.
-/

namespace UALBF.QPN.QuadFormNeg2Bridge

open UALBF
open NumberTheory.QuadFormNeg2
open UALBF.QPN.BasicProperties

private lemma odd_of_odd_mul_left {a b : ℕ} (h : Odd (a * b)) : Odd b := by
  rcases Nat.even_or_odd b with ⟨k, hk⟩ | hodd
  · exfalso
    rcases h with ⟨t, ht⟩
    have : a * b = 2 * (a * k) := by rw [hk]; ring
    omega
  · exact hodd

private lemma odd_of_odd_sq {a : ℕ} (h : Odd (a ^ 2)) : Odd a := by
  rw [pow_two] at h
  exact odd_of_odd_mul_left h

/-- For a quasiperfect number `n = m₀² * m₁²` with `Nat.Coprime m₀ m₁`, the prefix divisor sum
    `D = σ(m₀²)` is odd, coprime to `m₀`, and divides `2(m₀ m₁)² + 1`; moreover `m₁` is odd. -/
@[ualbf_core_theorem]
theorem qpn_prefix_sq_sigma_dvd_two_mul_sq_add_one {m₀ m₁ : ℕ}
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * m₁ ^ 2)) (h_cop : Nat.Coprime m₀ m₁) :
    sigma (m₀ ^ 2) ∣ 2 * (m₀ * m₁) ^ 2 + 1 ∧
      Odd (sigma (m₀ ^ 2)) ∧
      Nat.Coprime m₀ (sigma (m₀ ^ 2)) ∧
      Odd m₁ := by
  have hcop_sq : Nat.Coprime (m₀ ^ 2) (m₁ ^ 2) := (h_cop.pow_left 2).pow_right 2
  have hsigma_mul : sigma (m₀ ^ 2 * m₁ ^ 2) = sigma (m₀ ^ 2) * sigma (m₁ ^ 2) := by
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hcop_sq
  have hqpn_eq : sigma (m₀ ^ 2) * sigma (m₁ ^ 2) = 2 * (m₀ * m₁) ^ 2 + 1 := by
    have h2 := h_qpn.2
    rw [hsigma_mul] at h2
    have hmul : (m₀ * m₁) ^ 2 = m₀ ^ 2 * m₁ ^ 2 := mul_pow m₀ m₁ 2
    linarith
  have hdvd : sigma (m₀ ^ 2) ∣ 2 * (m₀ * m₁) ^ 2 + 1 := ⟨sigma (m₁ ^ 2), hqpn_eq.symm⟩
  have hodd_prod : Odd (sigma (m₀ ^ 2) * sigma (m₁ ^ 2)) := ⟨(m₀ * m₁) ^ 2, hqpn_eq⟩
  have hodd_D : Odd (sigma (m₀ ^ 2)) := by
    rw [mul_comm] at hodd_prod
    exact odd_of_odd_mul_left hodd_prod
  have hcop_m0_D : Nat.Coprime m₀ (sigma (m₀ ^ 2)) := by
    refine Nat.coprime_of_dvd' ?_
    intro k hk hk_m0 hk_D
    have hk_rhs : k ∣ 2 * (m₀ * m₁) ^ 2 + 1 := dvd_trans hk_D hdvd
    have hk_term : k ∣ 2 * (m₀ * m₁) ^ 2 := by
      have hk_m0m1 : k ∣ m₀ * m₁ := dvd_mul_of_dvd_left hk_m0 m₁
      exact dvd_mul_of_dvd_right (dvd_pow hk_m0m1 (by decide : 2 ≠ 0)) 2
    have hk_1 : k ∣ (2 * (m₀ * m₁) ^ 2 + 1) - 2 * (m₀ * m₁) ^ 2 := Nat.dvd_sub hk_rhs hk_term
    rw [Nat.add_sub_cancel_left] at hk_1
    exact hk_1
  have hodd_n : Odd (m₀ ^ 2 * m₁ ^ 2) := (qpn_is_odd_square h_qpn).1
  have hodd_m1 : Odd m₁ := odd_of_odd_sq (odd_of_odd_mul_left hodd_n)
  exact ⟨hdvd, hodd_D, hcop_m0_D, hodd_m1⟩

/-- Global `ℤ[√(-2)]` norm-split factorization for a quasiperfect number `n = m₀² * m₁²`
    with `Nat.Coprime m₀ m₁`: `D = σ(m₀²)` splits as `z.norm` for `z ∣ 1 + (m₀ m₁)√(-2)`
    with `IsRelPrime z (star z)`. -/
@[ualbf_core_theorem]
theorem qpn_zsqrtd_norm_split {m₀ m₁ : ℕ}
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * m₁ ^ 2)) (h_cop : Nat.Coprime m₀ m₁) :
    ∃ z : Zsqrtd (-2),
      z.norm = (sigma (m₀ ^ 2) : ℤ) ∧
      z ∣ (⟨1, ((m₀ * m₁ : ℕ) : ℤ)⟩ : Zsqrtd (-2)) ∧
      star z ∣ (⟨1, -((m₀ * m₁ : ℕ) : ℤ)⟩ : Zsqrtd (-2)) ∧
      IsRelPrime z (star z) :=
  exists_zsqrtd_norm_split_of_dvd (qpn_prefix_sq_sigma_dvd_two_mul_sq_add_one h_qpn h_cop).1

/-- Norm-split multiplier residue pinning for a quasiperfect number `n = m₀² * m₁²` with
    `Nat.Coprime m₀ m₁`: `m₁ % σ(m₀²)` lies in `quadFormNeg2MultiplierResidues m₀ (σ(m₀²))`,
    which contains at most `2 ^ ω(σ(m₀²))` residue classes. -/
@[ualbf_core_theorem]
theorem qpn_multiplier_residue_pinned {m₀ m₁ : ℕ}
    (h_qpn : IsQuasiperfect (m₀ ^ 2 * m₁ ^ 2)) (h_cop : Nat.Coprime m₀ m₁) :
    m₁ % sigma (m₀ ^ 2) ∈ quadFormNeg2MultiplierResidues m₀ (sigma (m₀ ^ 2)) ∧
      (quadFormNeg2MultiplierResidues m₀ (sigma (m₀ ^ 2))).card ≤
        2 ^ (sigma (m₀ ^ 2)).primeFactors.card := by
  obtain ⟨hdvd, hodd_D, hcop_m0_D, _⟩ := qpn_prefix_sq_sigma_dvd_two_mul_sq_add_one h_qpn h_cop
  have hD_pos : 0 < sigma (m₀ ^ 2) := by rcases hodd_D with ⟨k, hk⟩; omega
  exact ⟨mem_quadFormNeg2MultiplierResidues_of_dvd hD_pos hdvd,
    card_quadFormNeg2MultiplierResidues_le_two_pow_omega hodd_D hcop_m0_D⟩

/-- Multiplicative lower bound from the minimum pinned residue modulo `D = σ(m₀²)`:
    if every `r ∈ quadFormNeg2MultiplierResidues m₀ (σ(m₀²))` satisfies `rMin ≤ r`,
    then `m₀² * rMin² ≤ n` for any quasiperfect `n = m₀² * m₁²` with `Nat.Coprime m₀ m₁`. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_of_min_multiplier_residue {n m₀ m₁ rMin : ℕ}
    (h_qpn : IsQuasiperfect n) (hn : n = m₀ ^ 2 * m₁ ^ 2) (h_cop : Nat.Coprime m₀ m₁)
    (hmin : ∀ r ∈ quadFormNeg2MultiplierResidues m₀ (sigma (m₀ ^ 2)), rMin ≤ r) :
    m₀ ^ 2 * rMin ^ 2 ≤ n := by
  subst hn
  obtain ⟨hdvd, hodd_D, _, _⟩ := qpn_prefix_sq_sigma_dvd_two_mul_sq_add_one h_qpn h_cop
  have hD_pos : 0 < sigma (m₀ ^ 2) := by rcases hodd_D with ⟨k, hk⟩; omega
  exact (sq_mul_le_of_min_multiplier_residue hD_pos hdvd hmin).2

/-- Strengthened multiplicative lower bound filtering pinned residues modulo `D = σ(m₀²)`
    by oddness and coprimality to `m₀`: if `rMin ≤ σ(m₀²)` and every odd `r` coprime to `m₀`
    in `quadFormNeg2MultiplierResidues m₀ (σ(m₀²))` satisfies `rMin ≤ r`, then
    `m₀² * rMin² ≤ n`. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_of_min_valid_residue {n m₀ m₁ rMin : ℕ}
    (h_qpn : IsQuasiperfect n) (hn : n = m₀ ^ 2 * m₁ ^ 2) (h_cop : Nat.Coprime m₀ m₁)
    (h_le_D : rMin ≤ sigma (m₀ ^ 2))
    (hmin : ∀ r ∈ quadFormNeg2MultiplierResidues m₀ (sigma (m₀ ^ 2)),
      Odd r → Nat.Coprime m₀ r → rMin ≤ r) :
    m₀ ^ 2 * rMin ^ 2 ≤ n := by
  subst hn
  obtain ⟨hdvd, hodd_D, _, hodd_m1⟩ := qpn_prefix_sq_sigma_dvd_two_mul_sq_add_one h_qpn h_cop
  have hD_pos : 0 < sigma (m₀ ^ 2) := by rcases hodd_D with ⟨k, hk⟩; omega
  have hrMin_le_m1 : rMin ≤ m₁ := by
    by_cases hlt : m₁ < sigma (m₀ ^ 2)
    · have hmem := mem_quadFormNeg2MultiplierResidues_of_dvd hD_pos hdvd
      rw [Nat.mod_eq_of_lt hlt] at hmem
      exact hmin m₁ hmem hodd_m1 h_cop
    · omega
  exact Nat.mul_le_mul_left (m₀ ^ 2) (Nat.pow_le_pow_left hrMin_le_m1 2)

/-- Prefix-divisibility wrapper: if `n` is quasiperfect with exact prefix square `m₀² ‖ n`
    (i.e. `m₀² ∣ n` and `Nat.Coprime m₀ (n / m₀²)`), and every valid odd coprime multiplier
    residue modulo `D = σ(m₀²)` is at least `rMin` (with `rMin ≤ D`), then `m₀² * rMin² ≤ n`. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_of_exact_prefix_sq {n m₀ rMin : ℕ}
    (h_qpn : IsQuasiperfect n) (h_dvd : m₀ ^ 2 ∣ n) (h_cop : Nat.Coprime m₀ (n / m₀ ^ 2))
    (h_le_D : rMin ≤ sigma (m₀ ^ 2))
    (hmin : ∀ r ∈ quadFormNeg2MultiplierResidues m₀ (sigma (m₀ ^ 2)),
      Odd r → Nat.Coprime m₀ r → rMin ≤ r) :
    m₀ ^ 2 * rMin ^ 2 ≤ n := by
  obtain ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have hm0_pos : 0 < m₀ := by
    by_contra h0
    have hm0 : m₀ = 0 := by omega
    rw [hm0] at h_dvd
    have : n = 0 := zero_dvd_iff.mp (by simpa using h_dvd)
    have := h_qpn.1
    omega
  have hm0_dvd_m : m₀ ∣ m := by
    rw [hm_sq] at h_dvd
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h_dvd
  obtain ⟨m₁, hm₁⟩ := hm0_dvd_m
  have hn_eq : n = m₀ ^ 2 * m₁ ^ 2 := by
    rw [hm_sq, hm₁, mul_pow]
  have hdiv_eq : n / m₀ ^ 2 = m₁ ^ 2 := by
    rw [hn_eq, Nat.mul_div_cancel_left _ (Nat.pow_pos hm0_pos)]
  have hcop_m1 : Nat.Coprime m₀ m₁ := by
    rw [hdiv_eq] at h_cop
    exact h_cop.coprime_dvd_right (dvd_pow_self m₁ (by decide : 2 ≠ 0))
  exact qpn_lower_bound_of_min_valid_residue h_qpn hn_eq hcop_m1 h_le_D hmin

end UALBF.QPN.QuadFormNeg2Bridge
