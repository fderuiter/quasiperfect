import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum.Prime
import NumberTheory.QuadraticObstruction
import Quasiperfect.BasicProperties
/-!
# QPN Obstruction: Legendre-Cattaneo Mod-8 Filter

The universal modulo-8 obstruction for sigma divisors of QPNs.
-/

namespace UALBF.QPN.Obstruction

open UALBF
open NumberTheory.QuadraticObstruction
open UALBF.QPN.BasicProperties

theorem qpn_mod_3_eq_1 {n : ℕ} (h_qpn : IsQuasiperfect n) (h_3_dvd : 3 ∣ n) :
  sigma n % 3 = 1 := by
  have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have h_3_dvd_m : 3 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (by rw [← hm_sq]; exact h_3_dvd)
  have h_sigma : sigma n = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
  have h_decide : ∀ (x : ZMod 3), x = 0 → 2 * x ^ 2 + 1 = 1 := by decide
  have h_m_zmod : (m : ZMod 3) = 0 := by
    rw [←ZMod.natCast_mod m 3, Nat.mod_eq_zero_of_dvd h_3_dvd_m]
    rfl
  have h_sigma_zmod : (sigma n : ZMod 3) = 1 := by
    push_cast [h_sigma]
    exact h_decide (m : ZMod 3) h_m_zmod
  have h_val : (sigma n : ZMod 3).val = (1 : ZMod 3).val := by rw [h_sigma_zmod]
  rw [ZMod.val_natCast] at h_val
  exact h_val

theorem qpn_mod_9_eq_1 {n : ℕ} (h_qpn : IsQuasiperfect n) (h_9_dvd : 9 ∣ n) :
  sigma n % 9 = 1 := by
  have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have h_3_dvd_m : 3 ∣ m := by
    have h_3_dvd_sq : 3 ∣ m ^ 2 := by
      have h9 : 3 ∣ 9 := by decide
      exact dvd_trans h9 (by rw [← hm_sq]; exact h_9_dvd)
    exact Nat.Prime.dvd_of_dvd_pow Nat.prime_three h_3_dvd_sq
  have h_sigma : sigma n = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
  have h_decide : ∀ (x : ZMod 9), (x.val % 3 = 0) → 2 * x ^ 2 + 1 = 1 := by decide
  have h_m_val : (m : ZMod 9).val % 3 = 0 := by
    rw [ZMod.val_natCast]
    have _h_mod_3 : m % 3 = 0 := Nat.mod_eq_zero_of_dvd h_3_dvd_m
    omega
  have h_sigma_zmod : (sigma n : ZMod 9) = 1 := by
    push_cast [h_sigma]
    exact h_decide (m : ZMod 9) h_m_val
  have h_val : (sigma n : ZMod 9).val = (1 : ZMod 9).val := by rw [h_sigma_zmod]
  rw [ZMod.val_natCast] at h_val
  exact h_val

/--
  The Universal Modulo-8 Obstruction (Legendre-Cattaneo).
  If q is an odd prime factor of σ(N) for a quasiperfect N, then q ≡ 1 or 3 (mod 8).
-/
@[ualbf_core_theorem]
theorem legendre_cattaneo_obstruction {n q : ℕ}
  (h_qpn : IsQuasiperfect n)
  (hq_prime : q.Prime)
  (hq_odd : q ≠ 2)
  (h_div : q ∣ sigma n) :
  q % 8 = 1 ∨ q % 8 = 3 := by
  have ⟨_h_odd, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have h_sigma_sq : sigma (m ^ 2) = 2 * m ^ 2 + 1 := by
    have h_qpn_eq := h_qpn.2
    rw [hm_sq] at h_qpn_eq
    exact h_qpn_eq

  have h_q_div : q ∣ 2 * m ^ 2 + 1 := by
    have h_div_sq : q ∣ sigma (m ^ 2) := by
      rw [←hm_sq]
      exact h_div
    rw [h_sigma_sq] at h_div_sq
    exact h_div_sq

  have h_mod_0 : ((2 * m ^ 2 + 1 : ℕ) : ZMod q) = 0 := by
    rcases h_q_div with ⟨c, hc⟩
    rw [hc, Nat.cast_mul, CharP.cast_eq_zero (ZMod q) q, zero_mul]

  have h_eq_2 : (2 : ZMod q) * (m : ZMod q) ^ 2 + 1 = 0 := by
    calc (2 : ZMod q) * (m : ZMod q) ^ 2 + 1 = ((2 * m ^ 2 + 1 : ℕ) : ZMod q) := by push_cast; rfl
         _ = 0 := h_mod_0

  have h_eq_4 : (4 : ZMod q) * (m : ZMod q) ^ 2 + 2 = 0 := by
    calc (4 : ZMod q) * (m : ZMod q) ^ 2 + 2 = 2 * ((2 : ZMod q) * (m : ZMod q) ^ 2 + 1) := by ring
         _ = 2 * 0 := by rw [h_eq_2]
         _ = 0 := mul_zero 2

  have h_sq_neg2 : ((2 * m : ℕ) : ZMod q) ^ 2 = -2 := by
    calc ((2 * m : ℕ) : ZMod q) ^ 2 = (4 : ZMod q) * (m : ZMod q) ^ 2 := by push_cast; ring
         _ = (4 : ZMod q) * (m : ZMod q) ^ 2 + 2 - 2 := by ring
         _ = 0 - 2 := by rw [h_eq_4]
         _ = -2 := by ring

  have h_is_sq : IsSquare ((-2 : ℤ) : ZMod q) := by
    use ((2 * m : ℕ) : ZMod q)
    have h_int_cast : ((-2 : ℤ) : ZMod q) = -2 := by push_cast; rfl
    rw [h_int_cast]
    calc -2 = ((2 * m : ℕ) : ZMod q) ^ 2 := h_sq_neg2.symm
         _ = ((2 * m : ℕ) : ZMod q) * ((2 * m : ℕ) : ZMod q) := by ring

  haveI : Fact q.Prime := ⟨hq_prime⟩

  have h_int_cast : ((-2 : ℤ) : ZMod q) = -2 := by push_cast; rfl

  have hq_n2_ne_zero : ((-2 : ℤ) : ZMod q) ≠ 0 := by
    rw [h_int_cast]
    intro h_zero
    have h_2_zero : (2 : ZMod q) = 0 := by
      calc (2 : ZMod q) = -(-2 : ZMod q) := by ring
           _ = -0 := by rw [h_zero]
           _ = 0 := neg_zero
    have h_q_dvd_2 : q ∣ 2 := (CharP.cast_eq_zero_iff (ZMod q) q 2).mp h_2_zero
    have _h_q_le_2 : q ≤ 2 := Nat.le_of_dvd (by decide) h_q_dvd_2
    have h_q_eq_2 : q = 2 := by
      have _h_q_ge_2 : q ≥ 2 := Nat.Prime.two_le hq_prime
      omega
    exact hq_odd h_q_eq_2

  have h_leg_eq_1 : legendreSym q (-2 : ℤ) = 1 := by
    rw [legendreSym.eq_one_iff q hq_n2_ne_zero]
    exact h_is_sq

  have h_leg_eq_chi : legendreSym q (-2 : ℤ) = ZMod.χ₈' (q : ZMod 8) := legendreSym.at_neg_two hq_odd

  have h_chi_1 : ZMod.χ₈' (q : ZMod 8) = 1 := by
    rw [←h_leg_eq_chi]
    exact h_leg_eq_1

  have h_decide : ∀ (x : ZMod 8), ZMod.χ₈' x = 1 → x = 1 ∨ x = 3 := by decide
  have h_or := h_decide (q : ZMod 8) h_chi_1
  rcases h_or with h1 | h3
  · left
    have h_val : (q : ZMod 8).val = (1 : ZMod 8).val := by rw [h1]
    rw [ZMod.val_natCast] at h_val
    exact h_val
  · right
    have h_val : (q : ZMod 8).val = (3 : ZMod 8).val := by rw [h3]
    rw [ZMod.val_natCast] at h_val
    exact h_val


@[ualbf_core_theorem]
theorem qpn_mod_16_eq_3 {N : ℕ} (h_qpn : IsQuasiperfect N) : sigma N % 16 = 3 := by
  have ⟨h_odd, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
  have hm1 : m % 2 = 1 := by
    rcases h_odd with ⟨k, hk⟩
    have h_mod2 : m ^ 2 % 2 = 1 := by omega
    have hm_cases : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hm_cases with h0 | h1
    · exfalso
      have : m ^ 2 % 2 = 0 := by rw [pow_two, Nat.mul_mod, h0]
      omega
    · exact h1
  rw [h_sigma]
  exact NumberTheory.Arithmetic.two_mul_odd_sq_add_one_mod_16 hm1

theorem qpn_mod_4_eq_3 {N : ℕ} (h_qpn : IsQuasiperfect N) : sigma N % 4 = 3 := by
  have h16 := qpn_mod_16_eq_3 h_qpn
  omega

theorem qpn_mod_5_eq_1 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_5_dvd : 5 ∣ N) : sigma N % 5 = 1 := by
  have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have h_5_dvd_m : 5 ∣ m := Nat.Prime.dvd_of_dvd_pow (by decide) (by rw [← hm_sq]; exact h_5_dvd)
  have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
  have h_decide : ∀ (x : ZMod 5), x = 0 → 2 * x ^ 2 + 1 = 1 := by decide
  have h_m_zmod : (m : ZMod 5) = 0 := by
    rw [←ZMod.natCast_mod m 5, Nat.mod_eq_zero_of_dvd h_5_dvd_m]
    rfl
  have h_sigma_zmod : (sigma N : ZMod 5) = 1 := by
    push_cast [h_sigma]
    exact h_decide (m : ZMod 5) h_m_zmod
  have h_val : (sigma N : ZMod 5).val = (1 : ZMod 5).val := by rw [h_sigma_zmod]
  rw [ZMod.val_natCast] at h_val
  exact h_val

theorem qpn_mod_5_neq {N : ℕ} (h_qpn : IsQuasiperfect N) : sigma N % 5 ≠ 0 ∧ sigma N % 5 ≠ 2 := by
  have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
  have h_decide : ∀ (x : ZMod 5), 2 * x ^ 2 + 1 ≠ 0 ∧ 2 * x ^ 2 + 1 ≠ 2 := by decide
  have h_sigma_zmod := h_decide (m : ZMod 5)
  have h_sigma_eq : (sigma N : ZMod 5) = 2 * (m : ZMod 5) ^ 2 + 1 := by push_cast [h_sigma]; rfl
  rw [←h_sigma_eq] at h_sigma_zmod
  have h_neq_0 : sigma N % 5 ≠ 0 := by
    intro h_eq
    have h_zmod_0 : (sigma N : ZMod 5) = 0 := by rw [←ZMod.natCast_mod (sigma N) 5, h_eq]; rfl
    exact h_sigma_zmod.1 h_zmod_0
  have h_neq_2 : sigma N % 5 ≠ 2 := by
    intro h_eq
    have h_zmod_2 : (sigma N : ZMod 5) = 2 := by rw [←ZMod.natCast_mod (sigma N) 5, h_eq]; rfl
    exact h_sigma_zmod.2 h_zmod_2
  exact ⟨h_neq_0, h_neq_2⟩

@[ualbf_core_theorem]
theorem is_valid_mod_8 (q : ℕ) (_hq : q.Prime) (_hq_odd : q ≠ 2) (h_mod : q % 8 = 1 ∨ q % 8 = 3) :
    q % 8 ≠ 5 ∧ q % 8 ≠ 7 := by
  rcases h_mod with h1 | h3 <;> omega

theorem qpn_mod_8_eq_1 {N : ℕ} (h_qpn : IsQuasiperfect N) : N % 8 = 1 := by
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

@[ualbf_core_theorem]
theorem qpn_mod_81_eq_1 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_81_dvd : 81 ∣ N) :
    sigma N % 81 = 1 := by
  have _h_sigma : sigma N = 2 * N + 1 := h_qpn.2
  rcases h_81_dvd with ⟨k, rfl⟩
  omega

@[ualbf_core_theorem]
theorem qpn_sigma_mod_1296_of_81_dvd {N : ℕ} (h_qpn : IsQuasiperfect N) (h_81_dvd : 81 ∣ N) :
    sigma N % 1296 = 163 := by
  have _h_mod8 : N % 8 = 1 := qpn_mod_8_eq_1 h_qpn
  have _h_sigma : sigma N = 2 * N + 1 := h_qpn.2
  rcases h_81_dvd with ⟨k, rfl⟩
  omega

@[ualbf_core_theorem]
theorem qpn_mod_15625_eq_1 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_15625_dvd : 15625 ∣ N) :
    sigma N % 15625 = 1 := by
  have _h_sigma : sigma N = 2 * N + 1 := h_qpn.2
  rcases h_15625_dvd with ⟨k, rfl⟩
  omega

@[ualbf_core_theorem]
theorem qpn_sigma_mod_250000_of_15625_dvd {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_15625_dvd : 15625 ∣ N) : sigma N % 250000 = 31251 := by
  have _h_mod8 : N % 8 = 1 := qpn_mod_8_eq_1 h_qpn
  have _h_sigma : sigma N = 2 * N + 1 := h_qpn.2
  rcases h_15625_dvd with ⟨k, rfl⟩
  omega

@[ualbf_core_theorem]
theorem qpn_mod_7_neq {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 7 ≠ 0 ∧ sigma N % 7 ≠ 4 ∧ sigma N % 7 ≠ 6 := by
  have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
  have h_decide : ∀ (x : ZMod 7),
      2 * x ^ 2 + 1 ≠ 0 ∧ 2 * x ^ 2 + 1 ≠ 4 ∧ 2 * x ^ 2 + 1 ≠ 6 := by decide
  have h_sigma_zmod := h_decide (m : ZMod 7)
  have h_sigma_eq : (sigma N : ZMod 7) = 2 * (m : ZMod 7) ^ 2 + 1 := by push_cast [h_sigma]; rfl
  rw [← h_sigma_eq] at h_sigma_zmod
  refine ⟨?_, ?_, ?_⟩
  · intro h_eq
    have h_zmod : (sigma N : ZMod 7) = 0 := by rw [← ZMod.natCast_mod (sigma N) 7, h_eq]; rfl
    exact h_sigma_zmod.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 7) = 4 := by rw [← ZMod.natCast_mod (sigma N) 7, h_eq]; rfl
    exact h_sigma_zmod.2.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 7) = 6 := by rw [← ZMod.natCast_mod (sigma N) 7, h_eq]; rfl
    exact h_sigma_zmod.2.2 h_zmod

@[ualbf_core_theorem]
theorem qpn_mod_11_neq {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 11 ≠ 2 ∧ sigma N % 11 ≠ 4 ∧ sigma N % 11 ≠ 5 ∧
      sigma N % 11 ≠ 6 ∧ sigma N % 11 ≠ 10 := by
  have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
  have h_decide : ∀ (x : ZMod 11),
      2 * x ^ 2 + 1 ≠ 2 ∧ 2 * x ^ 2 + 1 ≠ 4 ∧ 2 * x ^ 2 + 1 ≠ 5 ∧
        2 * x ^ 2 + 1 ≠ 6 ∧ 2 * x ^ 2 + 1 ≠ 10 := by decide
  have h_sigma_zmod := h_decide (m : ZMod 11)
  have h_sigma_eq : (sigma N : ZMod 11) = 2 * (m : ZMod 11) ^ 2 + 1 := by push_cast [h_sigma]; rfl
  rw [← h_sigma_eq] at h_sigma_zmod
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h_eq
    have h_zmod : (sigma N : ZMod 11) = 2 := by rw [← ZMod.natCast_mod (sigma N) 11, h_eq]; rfl
    exact h_sigma_zmod.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 11) = 4 := by rw [← ZMod.natCast_mod (sigma N) 11, h_eq]; rfl
    exact h_sigma_zmod.2.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 11) = 5 := by rw [← ZMod.natCast_mod (sigma N) 11, h_eq]; rfl
    exact h_sigma_zmod.2.2.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 11) = 6 := by rw [← ZMod.natCast_mod (sigma N) 11, h_eq]; rfl
    exact h_sigma_zmod.2.2.2.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 11) = 10 := by rw [← ZMod.natCast_mod (sigma N) 11, h_eq]; rfl
    exact h_sigma_zmod.2.2.2.2 h_zmod

@[ualbf_core_theorem]
theorem qpn_mod_13_neq {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 13 ≠ 0 ∧ sigma N % 13 ≠ 2 ∧ sigma N % 13 ≠ 4 ∧
      sigma N % 13 ≠ 5 ∧ sigma N % 13 ≠ 10 ∧ sigma N % 13 ≠ 11 := by
  have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
  have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
  have h_decide : ∀ (x : ZMod 13),
      2 * x ^ 2 + 1 ≠ 0 ∧ 2 * x ^ 2 + 1 ≠ 2 ∧ 2 * x ^ 2 + 1 ≠ 4 ∧
        2 * x ^ 2 + 1 ≠ 5 ∧ 2 * x ^ 2 + 1 ≠ 10 ∧ 2 * x ^ 2 + 1 ≠ 11 := by decide
  have h_sigma_zmod := h_decide (m : ZMod 13)
  have h_sigma_eq : (sigma N : ZMod 13) = 2 * (m : ZMod 13) ^ 2 + 1 := by push_cast [h_sigma]; rfl
  rw [← h_sigma_eq] at h_sigma_zmod
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h_eq
    have h_zmod : (sigma N : ZMod 13) = 0 := by rw [← ZMod.natCast_mod (sigma N) 13, h_eq]; rfl
    exact h_sigma_zmod.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 13) = 2 := by rw [← ZMod.natCast_mod (sigma N) 13, h_eq]; rfl
    exact h_sigma_zmod.2.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 13) = 4 := by rw [← ZMod.natCast_mod (sigma N) 13, h_eq]; rfl
    exact h_sigma_zmod.2.2.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 13) = 5 := by rw [← ZMod.natCast_mod (sigma N) 13, h_eq]; rfl
    exact h_sigma_zmod.2.2.2.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 13) = 10 := by rw [← ZMod.natCast_mod (sigma N) 13, h_eq]; rfl
    exact h_sigma_zmod.2.2.2.2.1 h_zmod
  · intro h_eq
    have h_zmod : (sigma N : ZMod 13) = 11 := by rw [← ZMod.natCast_mod (sigma N) 13, h_eq]; rfl
    exact h_sigma_zmod.2.2.2.2.2 h_zmod

/-- Parametric odd-prime quadratic-residue obstruction for QPNs:
    for every odd prime `q`, `σ(N) % q` lies in the `(q + 1) / 2`-element image
    `quadResidues q` of `m ↦ (2 * m^2 + 1) % q`, and when `q ≡ 5` or `7 (mod 8)`
    residue `0` is excluded by `legendre_cattaneo_obstruction`. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_prime_qr {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hq_prime : q.Prime) (hq_odd : q ≠ 2) :
    sigma N % q ∈ quadResidues q ∧
      ((q % 8 = 5 ∨ q % 8 = 7) → sigma N % q ≠ 0) := by
  constructor
  · have ⟨_, m, hm_sq⟩ := qpn_is_odd_square h_qpn
    have h_sigma : sigma N = 2 * m ^ 2 + 1 := by rw [h_qpn.2, hm_sq]
    rw [h_sigma]
    exact two_mul_sq_add_one_mod_mem_quadResidues hq_prime.pos
  · intro hmod h0
    have hdvd : q ∣ sigma N := Nat.dvd_of_mod_eq_zero h0
    have hgood := legendre_cattaneo_obstruction h_qpn hq_prime hq_odd hdvd
    omega

@[ualbf_core_theorem]
theorem qpn_sigma_mod_17_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 17 ∈ quadResidues 17 :=
  (qpn_sigma_mod_prime_qr h_qpn (by norm_num) (by decide)).1

@[ualbf_core_theorem]
theorem qpn_sigma_mod_17_survival_card :
    (quadResidues 17).card = 9 := by
  rw [card_quadResidues (by norm_num) (by decide)]

@[ualbf_core_theorem]
theorem qpn_sigma_mod_19_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 19 ∈ quadResidues 19 :=
  (qpn_sigma_mod_prime_qr h_qpn (by norm_num) (by decide)).1

@[ualbf_core_theorem]
theorem qpn_sigma_mod_19_survival_card :
    (quadResidues 19).card = 10 := by
  rw [card_quadResidues (by norm_num) (by decide)]

@[ualbf_core_theorem]
theorem qpn_sigma_mod_23_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 23 ∈ quadResidues 23 ∧ sigma N % 23 ≠ 0 :=
  have h := qpn_sigma_mod_prime_qr h_qpn (q := 23) (by norm_num) (by decide)
  ⟨h.1, h.2 (by decide)⟩

@[ualbf_core_theorem]
theorem qpn_sigma_mod_23_survival_card :
    (quadResidues 23).card = 12 := by
  rw [card_quadResidues (by norm_num) (by decide)]

@[ualbf_core_theorem]
theorem qpn_sigma_mod_29_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 29 ∈ quadResidues 29 ∧ sigma N % 29 ≠ 0 :=
  have h := qpn_sigma_mod_prime_qr h_qpn (q := 29) (by norm_num) (by decide)
  ⟨h.1, h.2 (by decide)⟩

@[ualbf_core_theorem]
theorem qpn_sigma_mod_29_survival_card :
    (quadResidues 29).card = 15 := by
  rw [card_quadResidues (by norm_num) (by decide)]

@[ualbf_core_theorem]
theorem qpn_sigma_mod_31_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 31 ∈ quadResidues 31 ∧ sigma N % 31 ≠ 0 :=
  have h := qpn_sigma_mod_prime_qr h_qpn (q := 31) (by norm_num) (by decide)
  ⟨h.1, h.2 (by decide)⟩

@[ualbf_core_theorem]
theorem qpn_sigma_mod_31_survival_card :
    (quadResidues 31).card = 16 := by
  rw [card_quadResidues (by norm_num) (by decide)]

@[ualbf_core_theorem]
theorem qpn_sigma_mod_37_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 37 ∈ quadResidues 37 ∧ sigma N % 37 ≠ 0 :=
  have h := qpn_sigma_mod_prime_qr h_qpn (q := 37) (by norm_num) (by decide)
  ⟨h.1, h.2 (by decide)⟩

@[ualbf_core_theorem]
theorem qpn_sigma_mod_37_survival_card :
    (quadResidues 37).card = 19 := by
  rw [card_quadResidues (by norm_num) (by decide)]

@[ualbf_core_theorem]
theorem qpn_sigma_mod_41_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 41 ∈ quadResidues 41 :=
  (qpn_sigma_mod_prime_qr h_qpn (by norm_num) (by decide)).1

@[ualbf_core_theorem]
theorem qpn_sigma_mod_41_survival_card :
    (quadResidues 41).card = 21 := by
  rw [card_quadResidues (by norm_num) (by decide)]

@[ualbf_core_theorem]
theorem qpn_sigma_mod_43_survival {N : ℕ} (h_qpn : IsQuasiperfect N) :
    sigma N % 43 ∈ quadResidues 43 :=
  (qpn_sigma_mod_prime_qr h_qpn (by norm_num) (by decide)).1

@[ualbf_core_theorem]
theorem qpn_sigma_mod_43_survival_card :
    (quadResidues 43).card = 22 := by
  rw [card_quadResidues (by norm_num) (by decide)]

end UALBF.QPN.Obstruction
