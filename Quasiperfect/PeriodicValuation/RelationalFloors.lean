import Quasiperfect.Valuation
import Mathlib.Tactic.NormNum

/-!
# Relational Valuation Floor Theorems

Proves four relational valuation floor theorems alongside `val_3_ge_12_of_div_33`:
- `val_7_ge_4_of_div_133`: `133 ∣ N → v_7(N) ≥ 4` (via `q = 19 ∣ N` with `7^3 ≡ 1 (mod 19)`).
- `val_17_ge_8_of_div_5219`: `5219 ∣ N → v_17(N) ≥ 8` (via `17 ≡ 1 (mod 8)` and `q = 307 ∣ N` with `17^3 ≡ 1 (mod 307)`).
- `val_31_ge_6_of_div_93`: `93 ∣ N → v_31(N) ≥ 6` (via `q = 3 ∣ N` with `31 ≡ 1 (mod 3)` and `5 ∣ 31 - 1`).
- `val_31_ge_6_of_div_10261`: `10261 ∣ N → v_31(N) ≥ 6` (via `q = 331 ∣ N` with `31^3 ≡ 1 (mod 331)` and `5 ∣ 31 - 1`).
-/

namespace UALBF.QPN.PeriodicValuation

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation

/-- Relational valuation floor when `133 = 7 * 19 ∣ N`: `v_7(N) ≥ 4`.
    Since `19 ∣ N` and `7^3 = 343 ≡ 1 (mod 19)`, `3 ∤ (v_7(N) + 1)`, ruling out `v_7(N) = 2`. -/
@[ualbf_core_theorem]
theorem val_7_ge_4_of_div_133 {N : ℕ} (h_qpn : IsQuasiperfect N) (h133 : 133 ∣ N) :
    4 ≤ N.factorization 7 := by
  have h7 : 7 ∣ N := dvd_trans (by decide : 7 ∣ 133) h133
  have h19 : 19 ∣ N := dvd_trans (by decide : 19 ∣ 133) h133
  have h7_pf : 7 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h7, h_qpn.1.ne'⟩
  have hge2 := qpn_factorization_ge_two h_qpn h7_pf
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
  have h3_ne : (N.factorization 7 + 1) % 3 ≠ 0 :=
    qpn_not_dvd_val_succ_of_dvd_N_mod_pow_eq_one h_qpn h7_pf
      (q := 19) (by norm_num) h19 (by decide) (by decide) (by norm_num)
  omega

/-- Relational valuation floor when `5219 = 17 * 307 ∣ N`: `v_17(N) ≥ 8`.
    Since `17 ≡ 1 (mod 8)`, Cattaneo gives `v_17(N) % 8 ∈ {0, 2}`; since `307 ∣ N`
    and `17^3 = 4913 ≡ 1 (mod 307)`, `3 ∤ (v_17(N) + 1)`, ruling out `v_17(N) = 2`. -/
@[ualbf_core_theorem]
theorem val_17_ge_8_of_div_5219 {N : ℕ} (h_qpn : IsQuasiperfect N) (h5219 : 5219 ∣ N) :
    8 ≤ N.factorization 17 := by
  have h17 : 17 ∣ N := dvd_trans (by decide : 17 ∣ 5219) h5219
  have h307 : 307 ∣ N := dvd_trans (by decide : 307 ∣ 5219) h5219
  have h17_pf : 17 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h17, h_qpn.1.ne'⟩
  have hge2 := qpn_factorization_ge_two h_qpn h17_pf
  have h8 := qpn_exp_mod8_1 h_qpn h17_pf (by decide)
  have h3_ne : (N.factorization 17 + 1) % 3 ≠ 0 :=
    qpn_not_dvd_val_succ_of_dvd_N_mod_pow_eq_one h_qpn h17_pf
      (q := 307) (by norm_num) h307 (by decide) (by decide) (by norm_num)
  omega

/-- Relational valuation floor when `93 = 3 * 31 ∣ N`: `v_31(N) ≥ 6`.
    Since `3 ∣ N` and `31 ≡ 1 (mod 3)`, Hagis–Cohen gives `3 ∤ (v_31(N) + 1)` (ruling out `2`);
    since `5 ∣ 31 - 1` (`5 ≡ 5 (mod 8)`), `5 ∤ (v_31(N) + 1)` (ruling out `4`). -/
@[ualbf_core_theorem]
theorem val_31_ge_6_of_div_93 {N : ℕ} (h_qpn : IsQuasiperfect N) (h93 : 93 ∣ N) :
    6 ≤ N.factorization 31 := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 93) h93
  have h31 : 31 ∣ N := dvd_trans (by decide : 31 ∣ 93) h93
  have h31_pf : 31 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h31, h_qpn.1.ne'⟩
  have hge2 := qpn_factorization_ge_two h_qpn h31_pf
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 31
  have h3_ne : (N.factorization 31 + 1) % 3 ≠ 0 :=
    qpn_exp_mod3_rule h_qpn h3 h31_pf (by decide)
  have h5_ne : (N.factorization 31 + 1) % 5 ≠ 0 :=
    qpn_not_dvd_val_succ_of_dvd_sub_one_mod h_qpn h31_pf
      (q := 5) (by norm_num) (by decide) (by decide)
  have hne2 : N.factorization 31 ≠ 2 := by intro h; rw [h] at h3_ne; exact h3_ne (by decide)
  have hne4 : N.factorization 31 ≠ 4 := by intro h; rw [h] at h5_ne; exact h5_ne (by decide)
  omega

/-- Relational valuation floor when `10261 = 31 * 331 ∣ N`: `v_31(N) ≥ 6`.
    Since `331 ∣ N` and `31^3 = 29791 ≡ 1 (mod 331)`, `3 ∤ (v_31(N) + 1)` (ruling out `2`);
    since `5 ∣ 31 - 1` (`5 ≡ 5 (mod 8)`), `5 ∤ (v_31(N) + 1)` (ruling out `4`). -/
@[ualbf_core_theorem]
theorem val_31_ge_6_of_div_10261 {N : ℕ} (h_qpn : IsQuasiperfect N) (h10261 : 10261 ∣ N) :
    6 ≤ N.factorization 31 := by
  have h31 : 31 ∣ N := dvd_trans (by decide : 31 ∣ 10261) h10261
  have h331 : 331 ∣ N := dvd_trans (by decide : 331 ∣ 10261) h10261
  have h31_pf : 31 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by norm_num, h31, h_qpn.1.ne'⟩
  have hge2 := qpn_factorization_ge_two h_qpn h31_pf
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 31
  have h3_ne : (N.factorization 31 + 1) % 3 ≠ 0 :=
    qpn_not_dvd_val_succ_of_dvd_N_mod_pow_eq_one h_qpn h31_pf
      (q := 331) (by norm_num) h331 (by decide) (by decide) (by norm_num)
  have h5_ne : (N.factorization 31 + 1) % 5 ≠ 0 :=
    qpn_not_dvd_val_succ_of_dvd_sub_one_mod h_qpn h31_pf
      (q := 5) (by norm_num) (by decide) (by decide)
  have hne2 : N.factorization 31 ≠ 2 := by intro h; rw [h] at h3_ne; exact h3_ne (by decide)
  have hne4 : N.factorization 31 ≠ 4 := by intro h; rw [h] at h5_ne; exact h5_ne (by decide)
  omega

end UALBF.QPN.PeriodicValuation
