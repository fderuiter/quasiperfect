import UALBF.QPN.Obstruction
import UALBF.QPN.Valuation

/-!
# Layered Valuation–Obstruction Bridge for QPNs

Bridges the proven valuation floors in `UALBF.QPN.Valuation` (`val_3_ge_4`, `val_5_ge_6`)
with the prime-power modular congruences in `UALBF.QPN.Obstruction` without introducing
circular imports (since `Valuation.lean` imports `Obstruction.lean`).

Main results:
- `qpn_sigma_mod_1296_of_3_dvd`: `3 ∣ N → sigma N % 1296 = 163`
- `qpn_sigma_mod_250000_of_5_dvd`: `5 ∣ N → sigma N % 250000 = 31251`
- `qpn_sigma_mod_81_survival`: unconditional survival set of 28 of 81 classes mod 81
- `qpn_sigma_mod_25_survival`: unconditional survival set of 11 of 25 classes mod 25
-/

namespace UALBF.QPN.ValuationObstruction

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation

/-- If `3 ∣ N` for a QPN `N`, then `81 ∣ N` (from `val_3_ge_4`). -/
theorem qpn_81_dvd_of_3_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∣ N) :
    81 ∣ N := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h_3, h_qpn.1.ne'⟩
  have h_val : 4 ≤ N.factorization 3 := val_3_ge_4 h_qpn h3_mem
  have h_pow : 3 ^ 4 ∣ N :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three h_qpn.1.ne').mpr h_val
  simpa using h_pow

/-- If `3 ∣ N` for a QPN `N`, then `σ(N) ≡ 163 (mod 1296)`. -/
theorem qpn_sigma_mod_1296_of_3_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h_3 : 3 ∣ N) :
    sigma N % 1296 = 163 :=
  qpn_sigma_mod_1296_of_81_dvd h_qpn (qpn_81_dvd_of_3_dvd h_qpn h_3)

/-- If `5 ∣ N` for a QPN `N`, then `15625 ∣ N` (from `val_5_ge_6`). -/
theorem qpn_15625_dvd_of_5_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∣ N) :
    15625 ∣ N := by
  have h5_prime : Nat.Prime 5 := by decide
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h5_prime, h_5, h_qpn.1.ne'⟩
  have h_val : 6 ≤ N.factorization 5 := val_5_ge_6 h_qpn h5_mem
  have h_pow : 5 ^ 6 ∣ N :=
    (Nat.Prime.pow_dvd_iff_le_factorization h5_prime h_qpn.1.ne').mpr h_val
  simpa using h_pow

/-- If `5 ∣ N` for a QPN `N`, then `σ(N) ≡ 31251 (mod 250000)`. -/
theorem qpn_sigma_mod_250000_of_5_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5 : 5 ∣ N) :
    sigma N % 250000 = 31251 :=
  qpn_sigma_mod_250000_of_15625_dvd h_qpn (qpn_15625_dvd_of_5_dvd h_qpn h_5)

/-- Unconditional mod-81 survival set for `σ(N)`: either `σ(N) ≡ 1 (mod 81)` (when `3 ∣ N`)
    or `σ(N) ≡ 0 (mod 3)` (when `3 ∤ N`), leaving 28 of 81 residue classes. -/
theorem qpn_sigma_mod_81_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 81 = 1 ∨ sigma N % 3 = 0 := by
  by_cases h_3 : 3 ∣ N
  · left
    exact qpn_mod_81_eq_1 h_qpn (qpn_81_dvd_of_3_dvd h_qpn h_3)
  · right
    have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
    have h_not_3_m : ¬ (3 ∣ m) := by
      intro h3m
      apply h_3
      rw [hm_sq, pow_two]
      exact dvd_mul_of_dvd_left h3m m
    have h_m_mod : m % 3 = 1 ∨ m % 3 = 2 := by omega
    have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
    rw [h_sigma]
    rcases h_m_mod with h1 | h2
    · have _hm : (m ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, h1]
      omega
    · have _hm : (m ^ 2) % 3 = 1 := by rw [pow_two, Nat.mul_mod, h2]
      omega

/-- Exact count of surviving residue classes modulo 81 (28 of 81). -/
theorem qpn_sigma_mod_81_survival_card :
    (Finset.filter (fun r => r = 1 ∨ r % 3 = 0) (Finset.range 81)).card = 28 := by
  decide

/-- Unconditional mod-25 survival set for `σ(N)`: either `σ(N) ≡ 1 (mod 25)` (when `5 ∣ N`)
    or `σ(N) ≡ 3` or `4 (mod 5)` (when `5 ∤ N`), leaving 11 of 25 residue classes. -/
theorem qpn_sigma_mod_25_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 25 = 1 ∨ sigma N % 5 = 3 ∨ sigma N % 5 = 4 := by
  by_cases h_5 : 5 ∣ N
  · left
    have h_15625 := qpn_15625_dvd_of_5_dvd h_qpn h_5
    have _h_mod := qpn_mod_15625_eq_1 h_qpn h_15625
    omega
  · right
    have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
    have h_not_5_m : ¬ (5 ∣ m) := by
      intro h5m
      apply h_5
      rw [hm_sq, pow_two]
      exact dvd_mul_of_dvd_left h5m m
    have h_m_mod : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
    have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
    rw [h_sigma]
    rcases h_m_mod with h1 | h2 | h3 | h4
    · have _hm : (m ^ 2) % 5 = 1 := by rw [pow_two, Nat.mul_mod, h1]
      omega
    · have _hm : (m ^ 2) % 5 = 4 := by rw [pow_two, Nat.mul_mod, h2]
      omega
    · have _hm : (m ^ 2) % 5 = 4 := by rw [pow_two, Nat.mul_mod, h3]
      omega
    · have _hm : (m ^ 2) % 5 = 1 := by rw [pow_two, Nat.mul_mod, h4]
      omega

/-- Exact count of surviving residue classes modulo 25 (11 of 25). -/
theorem qpn_sigma_mod_25_survival_card :
    (Finset.filter (fun r => r = 1 ∨ r % 5 = 3 ∨ r % 5 = 4) (Finset.range 25)).card = 11 := by
  decide

end UALBF.QPN.ValuationObstruction
