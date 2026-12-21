import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Valuation
import Quasiperfect.PeriodicValuation
import Quasiperfect.ValuationObstruction
import NumberTheory.QuadraticObstruction
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Touchard's Congruence and CRT Lifting for QPNs

Proves classical Touchard congruences and exact CRT lifts for quasiperfect numbers `N`:
- Unconditional base congruences: `σ(N) ≡ 3 (mod 16)`, `σ(N) ≡ 3` or `19 (mod 48)` and `(mod 24)`.
- Partition-exact CRT congruences for both `N mod M` and `σ(N) mod 2M`:
  - `3 ∣ N`: `N % 648 = 81`, `σ(N) % 1296 = 163`
  - `5 ∣ N`: `N % 125000 = 15625`, `σ(N) % 250000 = 31251`
  - `15 ∣ N`: `N % 10125000 = 1265625`, `σ(N) % 20250000 = 2531251`
  - `21 ∣ N`: `N % 1555848 = 194481`, `σ(N) % 3111696 = 388963`
  - `105 ∣ N`: `N % 24310125000 = 3038765625`, `σ(N) % 48620250000 = 6077531251`
  - `33 ∣ N`: `N % (8 * 3^12 * 11^16)` and `σ(N) % (16 * 3^12 * 11^16)` unique residues
  - `gcd(N, 15) = 1`: `N % 120 ∈ {1, 49}`, `σ(N) % 240 ∈ {3, 99}`
- Unconditional CRT survival sets:
  - mod `1296`: `28` of `1296` classes
  - mod `20250000`: `175028` of `20250000` classes (`≈ 4.821×` tighter than mod `48`)
-/

namespace UALBF.QPN.TouchardQPN

open Finset Nat
open UALBF
open NumberTheory.QuadraticObstruction
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.PeriodicValuation
open UALBF.QPN.ValuationObstruction

private lemma qpn_mod_8_and_3 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    N % 8 = 1 ∧ (N % 3 = 0 ∨ N % 3 = 1) := by
  have ⟨h_odd, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have hn1 : N % 2 = 1 := by rcases h_odd with ⟨k, rfl⟩; omega
  have hm1 : m % 2 = 1 := by
    have h_m2 : (m : ZMod 2) ^ 2 = 1 := by
      have h1 : (N : ZMod 2) = 1 := by rw [← ZMod.natCast_mod N 2, hn1]; rfl
      have h_cast : (N : ZMod 2) = (m : ZMod 2) ^ 2 := by rw [hm_sq]; push_cast; rfl
      rw [← h_cast, h1]
    have h_decide2 : ∀ (x : ZMod 2), x ^ 2 = 1 → x = 1 := by decide
    have h_m2_1 : (m : ZMod 2) = 1 := h_decide2 (m : ZMod 2) h_m2
    have h_m_val2 : (m : ZMod 2).val = (1 : ZMod 2).val := by rw [h_m2_1]
    rw [ZMod.val_natCast] at h_m_val2
    exact h_m_val2
  have h_N_mod_8 : N % 8 = 1 := by
    have h_zmod : (N : ZMod 8) = 1 := by
      rw [hm_sq]
      push_cast
      have h_decide : ∀ (x : ZMod 8), x.val % 2 = 1 → x ^ 2 = 1 := by decide
      apply h_decide
      rw [ZMod.val_natCast]
      omega
    have h_val : (N : ZMod 8).val = (1 : ZMod 8).val := by rw [h_zmod]
    rw [ZMod.val_natCast] at h_val
    exact h_val
  have h_N_mod_3 : N % 3 = 0 ∨ N % 3 = 1 := by
    have h_zmod : (N : ZMod 3) = 0 ∨ (N : ZMod 3) = 1 := by
      rw [hm_sq]
      push_cast
      have h_decide : ∀ (x : ZMod 3), x ^ 2 = 0 ∨ x ^ 2 = 1 := by decide
      exact h_decide (m : ZMod 3)
    rcases h_zmod with h0 | h1
    · left
      have h_val : (N : ZMod 3).val = (0 : ZMod 3).val := by rw [h0]
      rw [ZMod.val_natCast] at h_val
      exact h_val
    · right
      have h_val : (N : ZMod 3).val = (1 : ZMod 3).val := by rw [h1]
      rw [ZMod.val_natCast] at h_val
      exact h_val
  exact ⟨h_N_mod_8, h_N_mod_3⟩

@[ualbf_core_theorem]
theorem qpn_sigma_mod_16 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 16 = 3 := by
  have _h_mod8 : N % 8 = 1 := (qpn_mod_8_and_3 h_qpn).1
  have _h_sigma : sigma N = 2 * N + 1 := h_qpn.2
  omega

@[ualbf_core_theorem]
theorem qpn_sigma_mod_48 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 48 = 3 ∨ sigma N % 48 = 19 := by
  have ⟨_h_mod8, h_mod3⟩ := qpn_mod_8_and_3 h_qpn
  have _h_sigma : sigma N = 2 * N + 1 := h_qpn.2
  rcases h_mod3 with _h0 | _h1 <;> omega

@[ualbf_core_theorem]
theorem qpn_sigma_mod_24 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 24 = 3 ∨ sigma N % 24 = 19 := by
  have h48 := qpn_sigma_mod_48 h_qpn
  rcases h48 with _h3 | _h19 <;> omega

@[ualbf_core_theorem]
theorem screen_mod_8 {N : ℕ} (h_qpn : IsQuasiperfect N) : sigma N % 24 = 3 ∨ sigma N % 24 = 19 :=
  qpn_sigma_mod_24 h_qpn

/-! ### Partition-Exact Touchard CRT Lifting (`N mod M` and `σ(N) mod 2M`) -/

/-- Generic Touchard CRT lifting lemma: for any divisor `m ∣ N` with `m ≡ 1 (mod 8)`,
    combining `N ≡ 1 (mod 8)` with `m ∣ N` fixes `N % (8 * m) = m` and
    `σ(N) % (16 * m) = 2 * m + 1`. -/
@[ualbf_core_theorem]
theorem qpn_mod_eight_mul_of_dvd_mod8_one {N m : ℕ} (h_qpn : IsQuasiperfect N)
    (hm_mod8 : m % 8 = 1) (hm_dvd : m ∣ N) :
    N % (8 * m) = m ∧ sigma N % (16 * m) = 2 * m + 1 := by
  have hN8 : N % 8 = 1 := (qpn_mod_8_and_3 h_qpn).1
  have hm_pos : 0 < m := by omega
  rcases hm_dvd with ⟨k, rfl⟩
  have hk8 : k % 8 = 1 := by
    rw [Nat.mul_mod, hm_mod8, one_mul, Nat.mod_mod] at hN8
    exact hN8
  set q := k / 8
  have hk_eq : k = 8 * q + 1 := by omega
  have hN_eq : m * k = 8 * m * q + m := by
    rw [hk_eq]
    ring
  have hN_mod : (m * k) % (8 * m) = m := by
    rw [hN_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsig_eq : sigma (m * k) = 16 * m * q + (2 * m + 1) := by
    rw [h_qpn.2, hk_eq]
    ring
  have hsig_mod : sigma (m * k) % (16 * m) = 2 * m + 1 := by
    rw [hsig_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hN_mod, hsig_mod⟩

/-- Partition `3 ∣ N`: `N % 648 = 81` and `σ(N) % 1296 = 163`. -/
@[ualbf_core_theorem]
theorem qpn_touchard_mod_1296_of_3_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    N % 648 = 81 ∧ sigma N % 1296 = 163 := by
  have h := qpn_mod_eight_mul_of_dvd_mod8_one h_qpn (m := 81) (by decide)
    (qpn_81_dvd_of_3_dvd h_qpn h3)
  simpa using h

/-- Partition `5 ∣ N`: `N % 125000 = 15625` and `σ(N) % 250000 = 31251`. -/
@[ualbf_core_theorem]
theorem qpn_touchard_mod_250000_of_5_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h5 : 5 ∣ N) :
    N % 125000 = 15625 ∧ sigma N % 250000 = 31251 := by
  have h := qpn_mod_eight_mul_of_dvd_mod8_one h_qpn (m := 15625) (by decide)
    (qpn_15625_dvd_of_5_dvd h_qpn h5)
  simpa using h

/-- Partition `15 ∣ N`: `N % 10125000 = 1265625` and `σ(N) % 20250000 = 2531251`. -/
@[ualbf_core_theorem]
theorem qpn_touchard_mod_20250000_of_15_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N) :
    N % 10125000 = 1265625 ∧ sigma N % 20250000 = 2531251 := by
  have h81 : 81 ∣ N := qpn_81_dvd_of_3_dvd h_qpn (dvd_trans (by decide : 3 ∣ 15) h15)
  have h15625 : 15625 ∣ N := qpn_15625_dvd_of_5_dvd h_qpn (dvd_trans (by decide : 5 ∣ 15) h15)
  have h1265625 : 1265625 ∣ N := by
    have hcop : Nat.Coprime 81 15625 := by decide
    simpa using hcop.mul_dvd_of_dvd_of_dvd h81 h15625
  have h := qpn_mod_eight_mul_of_dvd_mod8_one h_qpn (m := 1265625) (by decide) h1265625
  simpa using h

/-- Partition `21 ∣ N`: `N % 1555848 = 194481` and `σ(N) % 3111696 = 388963`. -/
@[ualbf_core_theorem]
theorem qpn_touchard_mod_3111696_of_21_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h21 : 21 ∣ N) :
    N % 1555848 = 194481 ∧ sigma N % 3111696 = 388963 := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 21) h21
  have h7 : 7 ∣ N := dvd_trans (by decide : 7 ∣ 21) h21
  have h81 : 81 ∣ N := qpn_81_dvd_of_3_dvd h_qpn h3
  have h7_pf : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h7, h_qpn.1.ne'⟩
  have h2401 : 2401 ∣ N := by
    have hpow : 7 ^ 4 ∣ N :=
      ((by norm_num : Nat.Prime 7).pow_dvd_iff_le_factorization h_qpn.1.ne').mpr
        (val_7_ge_4 h_qpn h3 h7_pf)
    simpa using hpow
  have h194481 : 194481 ∣ N := by
    have hcop : Nat.Coprime 81 2401 := by decide
    simpa using hcop.mul_dvd_of_dvd_of_dvd h81 h2401
  have h := qpn_mod_eight_mul_of_dvd_mod8_one h_qpn (m := 194481) (by decide) h194481
  simpa using h

/-- Partition `105 ∣ N`: `N % 24310125000 = 3038765625` and `σ(N) % 48620250000 = 6077531251`. -/
@[ualbf_core_theorem]
theorem qpn_touchard_mod_48620250000_of_105_dvd {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h105 : 105 ∣ N) :
    N % 24310125000 = 3038765625 ∧ sigma N % 48620250000 = 6077531251 := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 105) h105
  have h5 : 5 ∣ N := dvd_trans (by decide : 5 ∣ 105) h105
  have h7 : 7 ∣ N := dvd_trans (by decide : 7 ∣ 105) h105
  have h81 : 81 ∣ N := qpn_81_dvd_of_3_dvd h_qpn h3
  have h15625 : 15625 ∣ N := qpn_15625_dvd_of_5_dvd h_qpn h5
  have h7_pf : 7 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h7, h_qpn.1.ne'⟩
  have h2401 : 2401 ∣ N := by
    have hpow : 7 ^ 4 ∣ N :=
      ((by norm_num : Nat.Prime 7).pow_dvd_iff_le_factorization h_qpn.1.ne').mpr
        (val_7_ge_4 h_qpn h3 h7_pf)
    simpa using hpow
  have h194481 : 194481 ∣ N := by
    have hcop : Nat.Coprime 81 2401 := by decide
    simpa using hcop.mul_dvd_of_dvd_of_dvd h81 h2401
  have hm : 3038765625 ∣ N := by
    have hcop : Nat.Coprime 194481 15625 := by decide
    simpa using hcop.mul_dvd_of_dvd_of_dvd h194481 h15625
  have h := qpn_mod_eight_mul_of_dvd_mod8_one h_qpn (m := 3038765625) (by decide) hm
  simpa using h

/-- Partition `33 ∣ N`: exact unique CRT residues modulo `8 * 3^12 * 11^16` for `N`
    and modulo `16 * 3^12 * 11^16` for `σ(N)`. -/
@[ualbf_core_theorem]
theorem qpn_touchard_mod_33_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h33 : 33 ∣ N) :
    N % (8 * 3 ^ 12 * 11 ^ 16) = 3 ^ 12 * 11 ^ 16 ∧
      sigma N % (16 * 3 ^ 12 * 11 ^ 16) = 2 * (3 ^ 12 * 11 ^ 16) + 1 := by
  have hm_mod8 : (3 ^ 12 * 11 ^ 16) % 8 = 1 := by norm_num
  have hm_dvd : 3 ^ 12 * 11 ^ 16 ∣ N := qpn_3_pow_12_mul_11_pow_16_dvd_of_33_dvd h_qpn h33
  have h := qpn_mod_eight_mul_of_dvd_mod8_one h_qpn hm_mod8 hm_dvd
  simpa [mul_assoc] using h

/-- Partition `gcd(N, 15) = 1`: `N % 120 ∈ {1, 49}` and `σ(N) % 240 ∈ {3, 99}`. -/
@[ualbf_core_theorem]
theorem qpn_touchard_mod_240_of_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (hcop : Nat.Coprime N 15) :
    (N % 120 = 1 ∨ N % 120 = 49) ∧ (sigma N % 240 = 3 ∨ sigma N % 240 = 99) := by
  have ⟨hN8, hN3_cases⟩ := qpn_mod_8_and_3 h_qpn
  have hnot3 : ¬ (3 ∣ N) := by
    intro h3
    have hdvd : 3 ∣ Nat.gcd N 15 := Nat.dvd_gcd h3 (by decide)
    rw [hcop.gcd_eq_one] at hdvd
    omega
  have hnot5 : ¬ (5 ∣ N) := by
    intro h5
    have hdvd : 5 ∣ Nat.gcd N 15 := Nat.dvd_gcd h5 (by decide)
    rw [hcop.gcd_eq_one] at hdvd
    omega
  have hN3 : N % 3 = 1 := by
    rcases hN3_cases with h0 | h1
    · exact absurd (Nat.dvd_of_mod_eq_zero h0) hnot3
    · exact h1
  have hN5 : N % 5 = 1 ∨ N % 5 = 4 := by
    have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
    have hnot5m : ¬ (5 ∣ m) := by
      intro h5m
      apply hnot5
      rw [hm_sq, pow_two]
      exact dvd_mul_of_dvd_left h5m m
    have hm_cases : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by
      have : m % 5 ≠ 0 := fun h0 => hnot5m (Nat.dvd_of_mod_eq_zero h0)
      omega
    rw [hm_sq, pow_two, Nat.mul_mod]
    rcases hm_cases with h | h | h | h <;> simp [h]
  have hN120 : N % 120 = 1 ∨ N % 120 = 49 := by
    rcases hN5 with h51 | h54 <;> omega
  have _h_sigma : sigma N = 2 * N + 1 := h_qpn.2
  refine ⟨hN120, ?_⟩
  rcases hN120 with h1 | h49 <;> omega

/-! ### Unconditional Touchard CRT Survival (`mod 1296` and `mod 20250000`) -/

/-- Unconditional Touchard CRT survival modulo `1296 = 16 * 81`:
    combines `σ(N) % 16 = 3` with `qpn_sigma_mod_81_survival`, leaving `28` of `1296` classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_1296_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 16 = 3 ∧ (sigma N % 81 = 1 ∨ sigma N % 3 = 0) :=
  ⟨qpn_sigma_mod_16 h_qpn, qpn_sigma_mod_81_survival h_qpn⟩

/-- Exact surviving-class cardinality modulo `1296`: `28` of `1296` classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_1296_survival_card :
    ((Finset.range 1296).filter (fun r => r % 16 = 3 ∧ (r % 81 = 1 ∨ r % 3 = 0))).card = 28 := by
  have hfilt :
      (Finset.range 1296).filter (fun r => r % 16 = 3 ∧ (r % 81 = 1 ∨ r % 3 = 0)) =
      (Finset.range (16 * 81)).filter (fun r => r % 16 = 3 ∧ (r % 81 = 1 ∨ (r % 81) % 3 = 0)) := by
    rw [show (1296 : ℕ) = 16 * 81 by norm_num]
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Nat.mod_mod_of_dvd r (by decide : 3 ∣ 81)]
  rw [hfilt, card_crt_prod_survival (by decide) (by decide) (by decide)
    (fun x => x = 3) (fun y => y = 1 ∨ y % 3 = 0)]
  have h16 : ((Finset.range 16).filter (fun x => x = 3)).card = 1 := by decide
  rw [h16, qpn_sigma_mod_81_survival_card, one_mul]

/-- Unconditional Touchard CRT survival modulo `20250000 = 16 * 81 * 15625`:
    combines `σ(N) % 16 = 3`, `qpn_sigma_mod_81_survival`, and `qpn_sigma_mod_15625_survival`,
    leaving `175028` of `20250000` classes (`≈ 4.821×` tighter than mod `48`). -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_20250000_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 16 = 3 ∧
      (sigma N % 81 = 1 ∨ sigma N % 3 = 0) ∧
      (sigma N % 15625 = 1 ∨ sigma N % 5 ∈ quadResiduesNonzero 5) :=
  ⟨qpn_sigma_mod_16 h_qpn, qpn_sigma_mod_81_survival h_qpn, qpn_sigma_mod_15625_survival h_qpn⟩

/-- Exact surviving-class cardinality modulo `20250000`: `175028` of `20250000` classes. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_20250000_survival_card :
    ((Finset.range 20250000).filter (fun r =>
      r % 16 = 3 ∧
        (r % 81 = 1 ∨ r % 3 = 0) ∧
        (r % 15625 = 1 ∨ r % 5 ∈ quadResiduesNonzero 5))).card = 175028 := by
  have hfilt :
      (Finset.range 20250000).filter (fun r =>
        r % 16 = 3 ∧
          (r % 81 = 1 ∨ r % 3 = 0) ∧
          (r % 15625 = 1 ∨ r % 5 ∈ quadResiduesNonzero 5)) =
      (Finset.range (1296 * 15625)).filter (fun r =>
        ((r % 1296) % 16 = 3 ∧ ((r % 1296) % 81 = 1 ∨ (r % 1296) % 3 = 0)) ∧
          (r % 15625 = 1 ∨ (r % 15625) % 5 ∈ quadResiduesNonzero 5)) := by
    rw [show (20250000 : ℕ) = 1296 * 15625 by norm_num]
    ext r
    simp only [Finset.mem_filter, Finset.mem_range,
      Nat.mod_mod_of_dvd r (by decide : 16 ∣ 1296),
      Nat.mod_mod_of_dvd r (by decide : 81 ∣ 1296),
      Nat.mod_mod_of_dvd r (by decide : 3 ∣ 1296),
      Nat.mod_mod_of_dvd r (by decide : 5 ∣ 15625),
      and_assoc]
  rw [hfilt, card_crt_prod_survival (by decide) (by decide) (by decide)
    (fun x => x % 16 = 3 ∧ (x % 81 = 1 ∨ x % 3 = 0))
    (fun y => y = 1 ∨ y % 5 ∈ quadResiduesNonzero 5),
    qpn_sigma_mod_1296_survival_card, qpn_sigma_mod_15625_survival_card]

/-- Unconditional Touchard mod-`20250000` survival is `≈ 4.821×` tighter than mod `48` (`2/48`). -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_20250000_tightening :
    (482 : ℚ) / 100 < ((2 : ℚ) / 48) / ((175028 : ℚ) / 20250000) := by
  norm_num

end UALBF.QPN.TouchardQPN
