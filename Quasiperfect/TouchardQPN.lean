import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Touchard's Congruence for QPNs (Modulo 16, 24, and 48 obstructions)

Proves that if N is a quasiperfect number (QPN), then:
  - σ(N) ≡ 3 (mod 16)
  - σ(N) ≡ 3 or 19 (mod 48)
  - σ(N) ≡ 3 or 19 (mod 24) (corollary)
-/

namespace UALBF.QPN.TouchardQPN

open Finset Nat
open UALBF
open UALBF.QPN.BasicProperties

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

end UALBF.QPN.TouchardQPN
