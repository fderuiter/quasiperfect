import NumberTheory.QuadraticObstruction
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Quasiperfect.ValuationObstruction
import NumberTheory.Zsigmondy
namespace UALBF.Engine.Obstruction
open UALBF UALBF.Pure.QuadraticObstruction UALBF.QPN.BasicProperties UALBF.QPN.Obstruction
  UALBF.QPN.ValuationObstruction UALBF.Pure.Zsigmondy

@[ualbf_core_theorem]
theorem qpn_sigma_mod_3 {N : Nat} (h : IsQuasiperfect N) (h3 : 3 ∣ N) : sigma N % 3 ≠ 0 := by
  have _h_eq := qpn_mod_3_eq_1 h h3
  omega

@[ualbf_core_theorem]
theorem qpn_sigma_mod_9 {N : Nat} (h : IsQuasiperfect N) (h3 : 3 ∣ N) : sigma N % 9 ≠ 0 ∧ sigma N % 9 ≠ 3 ∧ sigma N % 9 ≠ 6 := by
  have h_sq : ∃ m, N = m^2 := (qpn_is_odd_square h).2
  rcases h_sq with ⟨m, rfl⟩
  have hm3 : 3 ∣ m^2 := h3
  have hm : 3 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hm3
  have h9 : 9 ∣ m^2 := by
    have h9_eq : 9 = 3 * 3 := by rfl
    rw [h9_eq, pow_two]
    exact mul_dvd_mul hm hm
  have _h_eq := qpn_mod_9_eq_1 h h9
  omega

theorem qpn_sigma_mod_4 {N : Nat} (h : IsQuasiperfect N) : sigma N % 4 ≠ 0 ∧ sigma N % 4 ≠ 1 ∧ sigma N % 4 ≠ 2 := by
  have _h_eq := qpn_mod_4_eq_3 h
  omega

theorem qpn_sigma_mod_5_divides {N : Nat} (h : IsQuasiperfect N) (h5 : 5 ∣ N) : sigma N % 5 ≠ 0 := by
  have _h_eq := qpn_mod_5_eq_1 h h5
  omega

theorem qpn_sigma_mod_5 {N : Nat} (h : IsQuasiperfect N) : sigma N % 5 ≠ 0 ∧ sigma N % 5 ≠ 2 := by
  exact qpn_mod_5_neq h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_7 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 7 ≠ 0 ∧ sigma N % 7 ≠ 4 ∧ sigma N % 7 ≠ 6 :=
  qpn_mod_7_neq h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_11 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 11 ≠ 2 ∧ sigma N % 11 ≠ 4 ∧ sigma N % 11 ≠ 5 ∧
      sigma N % 11 ≠ 6 ∧ sigma N % 11 ≠ 10 :=
  qpn_mod_11_neq h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_13 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 13 ≠ 0 ∧ sigma N % 13 ≠ 2 ∧ sigma N % 13 ≠ 4 ∧
      sigma N % 13 ≠ 5 ∧ sigma N % 13 ≠ 10 ∧ sigma N % 13 ≠ 11 :=
  qpn_mod_13_neq h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_17 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 17 ∈ quadResidues 17 :=
  qpn_sigma_mod_17_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_19 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 19 ∈ quadResidues 19 :=
  qpn_sigma_mod_19_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_23 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 23 ∈ quadResidues 23 ∧ sigma N % 23 ≠ 0 :=
  qpn_sigma_mod_23_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_29 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 29 ∈ quadResidues 29 ∧ sigma N % 29 ≠ 0 :=
  qpn_sigma_mod_29_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_31 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 31 ∈ quadResidues 31 ∧ sigma N % 31 ≠ 0 :=
  qpn_sigma_mod_31_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_37 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 37 ∈ quadResidues 37 ∧ sigma N % 37 ≠ 0 :=
  qpn_sigma_mod_37_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_41 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 41 ∈ quadResidues 41 :=
  qpn_sigma_mod_41_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_43 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 43 ∈ quadResidues 43 :=
  qpn_sigma_mod_43_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_15625 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 15625 = 1 ∨ sigma N % 5 ∈ quadResiduesNonzero 5 :=
  qpn_sigma_mod_15625_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_14641 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 14641 = 1 ∨ sigma N % 11 ∈ quadResiduesNonzero 11 :=
  qpn_sigma_mod_14641_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_4826809 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 4826809 = 1 ∨ sigma N % 13 ∈ quadResiduesNonzero 13 :=
  qpn_sigma_mod_4826809_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_194481 {N : Nat} (h : IsQuasiperfect N) :
    (sigma N % 81 = 1 ∧ (sigma N % 2401 = 1 ∨ sigma N % 7 ∈ quadResiduesNonzero 7)) ∨
      (sigma N % 3 = 0 ∧ (sigma N % 49 = 1 ∨ sigma N % 7 ∈ quadResiduesNonzero 7)) :=
  qpn_sigma_mod_194481_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_289 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 289 = 1 ∨ sigma N % 17 ∈ quadResiduesNonzero 17 :=
  qpn_sigma_mod_289_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_130321 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 130321 = 1 ∨ sigma N % 19 ∈ quadResiduesNonzero 19 :=
  qpn_sigma_mod_130321_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_529 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 529 = 1 ∨ sigma N % 23 ∈ quadResiduesNonzero 23 :=
  qpn_sigma_mod_529_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_594823321 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 594823321 = 1 ∨ sigma N % 29 ∈ quadResiduesNonzero 29 :=
  qpn_sigma_mod_594823321_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_961 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 961 = 1 ∨ sigma N % 31 ∈ quadResiduesNonzero 31 :=
  qpn_sigma_mod_961_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_2565726409 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 2565726409 = 1 ∨ sigma N % 37 ∈ quadResiduesNonzero 37 :=
  qpn_sigma_mod_2565726409_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_1681 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 1681 = 1 ∨ sigma N % 41 ∈ quadResiduesNonzero 41 :=
  qpn_sigma_mod_1681_survival h

@[ualbf_core_theorem]
theorem qpn_sigma_mod_3418801 {N : Nat} (h : IsQuasiperfect N) :
    sigma N % 3418801 = 1 ∨ sigma N % 43 ∈ quadResiduesNonzero 43 :=
  qpn_sigma_mod_3418801_survival h

end UALBF.Engine.Obstruction
