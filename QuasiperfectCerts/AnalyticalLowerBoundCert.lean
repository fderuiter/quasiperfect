import Quasiperfect.AnalyticalLowerBound
import QuasiperfectCerts.Div3Omega8Cert
import QuasiperfectCerts.LargestPrimeFactorCert
/-!
# Certified Analytical Lower Bounds on Quasiperfect Numbers

Instantiates the parameterized branch theorems in
`Quasiperfect/AnalyticalLowerBound.lean` with `Div3Omega8Cert` and
`LargestPrimeFactorCert`, deriving the unconditional analytical lower bounds
`qpn_lower_bound_div_3`, `qpn_lower_bound_div_5_coprime_3`,
`qpn_lower_bound_coprime_3`, and `qpn_lower_bound_unconditional`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.AnalyticalLowerBound

open UALBF
open UALBF.QPN.Div3Omega8.Div3Omega8Cert

/-- Abundancy-coupled analytical lower bound for `3 ∣ N ∧ ¬(5 ∣ N)`. -/
theorem qpn_lower_bound_div_3_not_div_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) :
    1120715823281223115632126515625 ≤ N :=
  qpn_lower_bound_div_3_not_div_5_of_omega h_qpn h3 h5
    (qpn_div_3_not_div_5_omega_ge_8 h_qpn h3 h5)

/-- Abundancy-coupled analytical lower bound for any 3-divisible quasiperfect number `N`:
    `N ≥ 1120715823281223115632126515625` (`> 1.1207 × 10^30`), coupling the proven Layer 2
    Euler ceiling `qpn_totient_bound_div_3`, `val_3_mod_12`, the `p ≡ 1 (mod 24)` and
    `p ≡ 1 (mod 15)` valuation floors, all 70 certified floors in `improvedPrimeFloorTable`,
    and `qpn_div_3_not_div_5_omega_ge_8` across four exhaustive subcases. -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    1120715823281223115632126515625 ≤ N := by
  by_cases h5 : 5 ∣ N
  · by_cases h17 : 17 ∣ N
    · exact le_trans (by decide) (qpn_lower_bound_div_3_5_17 h_qpn h3 h5 h17)
    · by_cases h23 : 23 ∣ N
      · exact qpn_lower_bound_div_3_5_23 h_qpn h3 h5 h23
      · exact qpn_lower_bound_div_3_5_not_17_23 h_qpn h3 h5 h17 h23
  · exact qpn_lower_bound_div_3_not_div_5 h_qpn h3 h5

/-- Abundancy-coupled analytical lower bound for any quasiperfect number with
    `gcd(N, 3) = 1` and `5 ∣ N`:
    `N ≥ 7292757873400699608605460968673544906190685` (`> 7.2927 × 10^42`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_lower_bound_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop3 : N.gcd 3 = 1) (h5 : 5 ∣ N) :
    7292757873400699608605460968673544906190685 ≤ N :=
  qpn_lower_bound_div_5_coprime_3_of_two_primes h_qpn h_cop3 h5
    (UALBF.QPN.LargestPrimeFactor.exists_two_primes_dvd_ge_53_97 h_qpn)

/-- Abundancy-coupled analytical lower bound for any quasiperfect number coprime to 3:
    `N ≥ 7292757873400699608605460968673544906190685` (`> 7.2927 × 10^42`,
    minimum of the `5 ∣ N` and `gcd(N, 15) = 1` branches). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop3 : N.gcd 3 = 1) :
    7292757873400699608605460968673544906190685 ≤ N := by
  by_cases h5 : 5 ∣ N
  · exact qpn_lower_bound_div_5_coprime_3 h_qpn h_cop3 h5
  · have h_cop5 : N.Coprime 5 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
    have h_cop3' : N.Coprime 3 := h_cop3
    have h_cop15 : N.gcd 15 = 1 := (h_cop3'.mul_right h_cop5).gcd_eq_one
    have h15 := qpn_lower_bound_coprime_15 h_qpn h_cop15
    omega

/-- Unconditional abundancy-coupled analytical lower bound for every quasiperfect number `N`:
    `N ≥ 1120715823281223115632126515625` (`> 1.1207 × 10^30`), combining all 70 certified
    valuation floors, the `p ≡ 1 (mod 24)` (`v_p ≥ 8`) and `p ≡ 1 (mod 15)` (`v_p ≥ 6`)
    exponent floors, dual upper-Euler Lagrangian minimization, `v_3` (`val_3_mod_12`)
    splitting, Subcase 1b prime splitting, LPF coupling (`exists_two_primes_dvd_ge_53_97`),
    and Euler-product abundancy (`E(N) > 2`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_unconditional {N : ℕ} (h_qpn : IsQuasiperfect N) :
    1120715823281223115632126515625 ≤ N := by
  by_cases h3 : 3 ∣ N
  · exact qpn_lower_bound_div_3 h_qpn h3
  · have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm
    have hc3 := qpn_lower_bound_coprime_3 h_qpn h_cop3
    omega

end UALBF.QPN.AnalyticalLowerBound
