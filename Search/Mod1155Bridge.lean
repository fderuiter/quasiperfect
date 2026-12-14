import Quasiperfect.Basic
import Mathlib.Data.Nat.Basic
import Search.FFI
import Search.Obstruction
namespace UALBF.Engine.Mod1155Bridge

open UALBF
open UALBF.FFI
open UALBF.Engine.Obstruction

@[ualbf_core_theorem]
theorem mod_eq_of_mod_eq_of_dvd {a b m d : ℕ} (h_eq : a % m = b % m) (hd : d ∣ m) : a % d = b % d := by
  rcases hd with ⟨k, rfl⟩
  have h_left : a % (d * k) % d = a % d := Nat.mod_mul_right_mod a d k
  have h_right : b % (d * k) % d = b % d := Nat.mod_mul_right_mod b d k
  rw [←h_left, h_eq, h_right]

@[ualbf_core_theorem]
theorem mod1155_to_mod3 (z v : ℕ) (h : z^2 % 1155 = v % 1155) : z^2 % 3 = v % 3 := by
  have hd : 3 ∣ 1155 := by decide
  exact mod_eq_of_mod_eq_of_dvd h hd

@[ualbf_core_theorem]
theorem mod1155_to_mod5 (z v : ℕ) (h : z^2 % 1155 = v % 1155) : z^2 % 5 = v % 5 := by
  have hd : 5 ∣ 1155 := by decide
  exact mod_eq_of_mod_eq_of_dvd h hd

@[ualbf_core_theorem]
theorem mod1155_to_mod7 (z v : ℕ) (h : z^2 % 1155 = v % 1155) : z^2 % 7 = v % 7 := by
  have hd : 7 ∣ 1155 := by decide
  exact mod_eq_of_mod_eq_of_dvd h hd

@[ualbf_core_theorem]
theorem mod1155_to_mod11 (z v : ℕ) (h : z^2 % 1155 = v % 1155) : z^2 % 11 = v % 11 := by
  have hd : 11 ∣ 1155 := by decide
  exact mod_eq_of_mod_eq_of_dvd h hd

@[ualbf_core_theorem]
theorem mod1155_soundness (z v : ℕ) (h : z^2 % 1155 = v % 1155) :
  z^2 % 3 = v % 3 ∧ z^2 % 5 = v % 5 ∧ z^2 % 7 = v % 7 ∧ z^2 % 11 = v % 11 := by
  exact ⟨mod1155_to_mod3 z v h, mod1155_to_mod5 z v h, mod1155_to_mod7 z v h, mod1155_to_mod11 z v h⟩

@[ualbf_core_theorem]
theorem ualbf_check_crt_1155_sound (z_val x_l_val : U512)
  (h_prune : ualbf_check_crt_1155_impl z_val x_l_val = false) :
  (fromU512 z_val) ^ 2 % 1155 ≠ (fromU512 x_l_val) % 1155 := by
  unfold ualbf_check_crt_1155_impl at h_prune
  intro h_eq
  have h3 := mod1155_to_mod3 (fromU512 z_val) (fromU512 x_l_val) h_eq
  have h5 := mod1155_to_mod5 (fromU512 z_val) (fromU512 x_l_val) h_eq
  have h7 := mod1155_to_mod7 (fromU512 z_val) (fromU512 x_l_val) h_eq
  have h11 := mod1155_to_mod11 (fromU512 z_val) (fromU512 x_l_val) h_eq
  simp [h3, h5, h7, h11] at h_prune

/-- When `1155 ∣ s_l`, squaring any term `r_i + c * s_l` in the root progression preserves
    the residue modulo `1155`, justifying hoisting `check_crt_1155` to once per root `r_i`. -/
theorem root_progression_sq_mod1155 (r_i c s_l : ℕ) (h_dvd : 1155 ∣ s_l) :
    (r_i + c * s_l) ^ 2 % 1155 = r_i ^ 2 % 1155 := by
  rcases h_dvd with ⟨k, rfl⟩
  have h_expand :
      (r_i + c * (1155 * k)) ^ 2 = r_i ^ 2 + 1155 * (2 * r_i * c * k + 1155 * c ^ 2 * k ^ 2) := by
    ring
  rw [h_expand, Nat.add_mul_mod_self_left]

/-- Root-level soundness of `ualbf_check_crt_1155_impl`: if `1155 ∣ s_l` and the check rejects
    the root `r_i`, then every offset `z = r_i + c * s_l` in that progression is also rejected. -/
theorem ualbf_check_crt_1155_root_sound (r_i x_l : U512) (c s_l : ℕ) (h_dvd : 1155 ∣ s_l)
    (h_prune : ualbf_check_crt_1155_impl r_i x_l = false) :
    (fromU512 r_i + c * s_l) ^ 2 % 1155 ≠ fromU512 x_l % 1155 := by
  rw [root_progression_sq_mod1155 (fromU512 r_i) c s_l h_dvd]
  exact ualbf_check_crt_1155_sound r_i x_l h_prune

/-- Bridges `σ(N) % 1155` to the explicit forbidden residue classes modulo 5, 7, and 11. -/
@[ualbf_core_theorem]
theorem qpn_sigma_mod_1155_exclusions {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (sigma N % 1155 % 5 ≠ 0 ∧ sigma N % 1155 % 5 ≠ 2) ∧
    (sigma N % 1155 % 7 ≠ 0 ∧ sigma N % 1155 % 7 ≠ 4 ∧ sigma N % 1155 % 7 ≠ 6) ∧
    (sigma N % 1155 % 11 ≠ 2 ∧ sigma N % 1155 % 11 ≠ 4 ∧ sigma N % 1155 % 11 ≠ 5 ∧
      sigma N % 1155 % 11 ≠ 6 ∧ sigma N % 1155 % 11 ≠ 10) := by
  have h5 : sigma N % 1155 % 5 = sigma N % 5 :=
    mod_eq_of_mod_eq_of_dvd (Nat.mod_mod (sigma N) 1155) (by decide : 5 ∣ 1155)
  have h7 : sigma N % 1155 % 7 = sigma N % 7 :=
    mod_eq_of_mod_eq_of_dvd (Nat.mod_mod (sigma N) 1155) (by decide : 7 ∣ 1155)
  have h11 : sigma N % 1155 % 11 = sigma N % 11 :=
    mod_eq_of_mod_eq_of_dvd (Nat.mod_mod (sigma N) 1155) (by decide : 11 ∣ 1155)
  rw [h5, h7, h11]
  exact ⟨qpn_sigma_mod_5 h_qpn, qpn_sigma_mod_7 h_qpn, qpn_sigma_mod_11 h_qpn⟩

end UALBF.Engine.Mod1155Bridge
