import Quasiperfect.MultiplicityBounds
import Quasiperfect.MultiplicityBoundsLifted
import QuasiperfectCerts.Div3Omega8Cert
import QuasiperfectCerts.Div15Omega20Cert
import QuasiperfectCerts.Div15ConfigDECert
import QuasiperfectCerts.Div15ConfigCCert
import QuasiperfectCerts.Div15ConfigFCert
import QuasiperfectCerts.Div15Omega22Cert
import QuasiperfectCerts.EllipticTailCert
/-!
# Certified Multiplicity and Divisor-Count Lower Bounds

Instantiates the parameterized multiplicity and divisor-count bounds in
`Quasiperfect/MultiplicityBounds.lean` and `Quasiperfect/MultiplicityBoundsLifted.lean`
with the sharded pure-kernel certificates (`Div3Omega8Cert`, `Div15Omega20Cert`,
`Div15ConfigDECert`, `Div15ConfigCCert`, `Div15ConfigFCert`, `Div15Omega22Cert`),
deriving the unconditional `Ω(N) ≥ 24` and `τ(N) ≥ 25,515` bounds alongside all
backward-compatible corollaries.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.PrasadSunitha

open UALBF

/-- Unconditional 8-factor lower bound whenever `15 ∤ N`: combines the pure-kernel
    `3 ∣ N ∧ ¬(5 ∣ N) → ω(N) ≥ 8` certificate (`qpn_div_3_not_div_5_omega_ge_8`) with
    the coprime-to-3 10-factor bound (`qpn_coprime_3_omega_ge_10`). -/
@[ualbf_core_theorem]
theorem qpn_not_div_15_omega_ge_8 {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : ¬(15 ∣ N)) :
    8 ≤ N.primeFactors.card := by
  by_cases h3 : 3 ∣ N
  · have h5 : ¬(5 ∣ N) := by
      intro h5
      exact h15 ((by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5)
    exact UALBF.QPN.Div3Omega8.Div3Omega8Cert.qpn_div_3_not_div_5_omega_ge_8 h_qpn h3 h5
  · have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm
    have h10 := UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_10 h_qpn h_cop3
    omega

end UALBF.QPN.PrasadSunitha

namespace UALBF.QPN.MultiplicityBounds

open UALBF
open UALBF.QPN.Div3Omega8.Div3Omega8Cert
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigDE
open UALBF.QPN.Div15ConfigC
open UALBF.QPN.Div15ConfigF
open UALBF.QPN.Div15Omega22
open UALBF.QPN.PrasadSunitha

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `Ω(N) ≥ 24`. -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_24_div_15 {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N) :
    24 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_24_div_15_of_refuted h_qpn h15
    qpn_div15_omega20_refuted qpn_div15_omega22_refuted

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `Ω(N) ≥ 22`
    (backward-compatible corollary of `qpn_bigOmega_ge_24_div_15`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_22_div_15 {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N) :
    22 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_24_div_15 h_qpn h15)

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `Ω(N) ≥ 20`
    (backward-compatible corollary of `qpn_bigOmega_ge_22_div_15`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_20_div_15 {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N) :
    20 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_22_div_15 h_qpn h15)

/-- Non-15-divisible lower bound: `Ω(2N + 1) ≥ 8` when `¬(15 ∣ N)`. -/
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_8_not_div_15 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h15 : ¬(15 ∣ N)) :
    8 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (qpn_not_div_15_omega_ge_8 h_qpn h15) (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)

/-- Branch `3 ∣ N ∧ ¬(5 ∣ N)`: `Ω(N) ≥ 24`. -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_24_div_3_not_div_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) :
    24 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_24_div_3_not_div_5_of_omega h_qpn h3 h5
    (qpn_div_3_not_div_5_omega_ge_8 h_qpn h3 h5)

/-- Branch `3 ∣ N ∧ ¬(5 ∣ N)`: `Ω(N) ≥ 22`
    (backward-compatible corollary of `qpn_bigOmega_ge_24_div_3_not_div_5`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_22_div_3_not_div_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) :
    22 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_24_div_3_not_div_5 h_qpn h3 h5)

/-- Unconditional lower bound: `Ω(N) ≥ 24` for every quasiperfect number `N`,
    via the four-branch `(3 ∣ N, 5 ∣ N)` split:
    - `15 ∣ N`: `Ω(N) ≥ 24` (`qpn_bigOmega_ge_24_div_15`)
    - `3 ∣ N ∧ ¬(5 ∣ N)`: `Ω(N) ≥ 24` (`qpn_bigOmega_ge_24_div_3_not_div_5`)
    - `¬(3 ∣ N) ∧ 5 ∣ N`: `Ω(N) ≥ 24` (`qpn_bigOmega_ge_24_div_5_coprime_3`)
    - `gcd(N, 15) = 1`: `Ω(N) ≥ 32` (`qpn_bigOmega_ge_32_coprime_15`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_24 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    24 ≤ N.factorization.sum (fun _ k => k) := by
  by_cases h3 : 3 ∣ N
  · by_cases h5 : 5 ∣ N
    · have h15 : 15 ∣ N := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
      exact qpn_bigOmega_ge_24_div_15 h_qpn h15
    · exact qpn_bigOmega_ge_24_div_3_not_div_5 h_qpn h3 h5
  · have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm
    by_cases h5 : 5 ∣ N
    · exact qpn_bigOmega_ge_24_div_5_coprime_3 h_qpn h_cop3 h5
    · have h_cop5 : Nat.Coprime N 5 :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
      have h_cop15 : N.gcd 15 = 1 := Nat.Coprime.mul_right h_cop3 h_cop5
      exact le_trans (by omega) (qpn_bigOmega_ge_32_coprime_15 h_qpn h_cop15)

/-- Unconditional lower bound: `Ω(N) ≥ 22` for every quasiperfect number `N`
    (backward-compatible corollary of `qpn_bigOmega_ge_24`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_22 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    22 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_24 h_qpn)

/-- Unconditional lower bound: `Ω(N) ≥ 20` for every quasiperfect number `N`
    (backward-compatible corollary of `qpn_bigOmega_ge_22`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_20 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    20 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_22 h_qpn)

/-- Unconditional lower bound: `Ω(N) ≥ 16` for every quasiperfect number `N`
    (backward-compatible corollary of `qpn_bigOmega_ge_20`). -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    16 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_20 h_qpn)

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `τ(N) ≥ 25515 = 5 * 7 * 3^6`. -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_25515_div_15 {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N) :
    25515 ≤ N.divisors.card :=
  qpn_tau_ge_25515_div_15_of_refuted h_qpn h15
    qpn_div15_omega20_refuted qpn_div15_config_c_refuted qpn_div15_config_d_refuted
    qpn_div15_config_e_refuted qpn_div15_config_f_refuted

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `τ(N) ≥ 19845 = 5 * 7 * 7 * 3^4`
    (backward-compatible corollary of `qpn_tau_ge_25515_div_15`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_19845_div_15 {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N) :
    19845 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_25515_div_15 h_qpn h15)

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `τ(N) ≥ 14175 = 5 * 7 * 5 * 3^4`. -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_14175_div_15 {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N) :
    14175 ≤ N.divisors.card :=
  qpn_tau_ge_14175_div_15_of_refuted h_qpn h15 qpn_div15_omega20_refuted

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `τ(N) ≥ 8505 = 5 * 7 * 3^5`
    (backward-compatible corollary of `qpn_tau_ge_14175_div_15`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_8505_div_15 {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N) :
    8505 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_14175_div_15 h_qpn h15)

/-- Branch `3 ∣ N ∧ ¬(5 ∣ N)`: `τ(N) ≥ 30375 = 5 * 5 * 5 * 3^5`. -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_30375_div_3_not_div_5 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N)) :
    30375 ≤ N.divisors.card :=
  qpn_tau_ge_30375_div_3_not_div_5_of_omega h_qpn h3 h5
    (qpn_div_3_not_div_5_omega_ge_8 h_qpn h3 h5)

/-- Unconditional lower bound: `τ(N) ≥ 25515` for every quasiperfect number `N`,
    via the four-branch `(3 ∣ N, 5 ∣ N)` split:
    - `15 ∣ N`: `τ(N) ≥ 25515` (`qpn_tau_ge_25515_div_15`)
    - `3 ∣ N ∧ ¬(5 ∣ N)`: `τ(N) ≥ 30375` (`qpn_tau_ge_30375_div_3_not_div_5`)
    - `¬(3 ∣ N) ∧ 5 ∣ N`: `τ(N) ≥ 45927` (`qpn_tau_ge_45927_div_5_coprime_3`)
    - `gcd(N, 15) = 1`: `τ(N) ≥ 43046721` (`qpn_tau_ge_43046721_coprime_15`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_25515 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    25515 ≤ N.divisors.card := by
  by_cases h3 : 3 ∣ N
  · by_cases h5 : 5 ∣ N
    · have h15 : 15 ∣ N := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
      exact qpn_tau_ge_25515_div_15 h_qpn h15
    · exact le_trans (by omega) (qpn_tau_ge_30375_div_3_not_div_5 h_qpn h3 h5)
  · have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr h3).symm
    by_cases h5 : 5 ∣ N
    · exact le_trans (by omega) (qpn_tau_ge_45927_div_5_coprime_3 h_qpn h_cop3 h5)
    · have h_cop5 : Nat.Coprime N 5 :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr h5).symm
      have h_cop15 : N.gcd 15 = 1 := Nat.Coprime.mul_right h_cop3 h_cop5
      exact le_trans (by omega) (qpn_tau_ge_43046721_coprime_15 h_qpn h_cop15)

/-- Unconditional lower bound: `τ(N) ≥ 19845` for every quasiperfect number `N`
    (backward-compatible corollary of `qpn_tau_ge_25515`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_19845 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    19845 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_25515 h_qpn)

/-- Unconditional lower bound: `τ(N) ≥ 14175` for every quasiperfect number `N`
    (backward-compatible corollary of `qpn_tau_ge_19845`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_14175 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    14175 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_19845 h_qpn)

/-- Unconditional lower bound: `τ(N) ≥ 8505` for every quasiperfect number `N`
    (backward-compatible corollary of `qpn_tau_ge_14175`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_8505 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    8505 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_14175 h_qpn)

/-- Unconditional lower bound: `τ(N) ≥ 3645` for every quasiperfect number `N`
    (backward-compatible corollary of `qpn_tau_ge_8505`). -/
@[ualbf_core_theorem]
theorem qpn_tau_ge_3645 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    3645 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_8505 h_qpn)

/-- Any quasiperfect number with `15 ∣ N` and exact `3^4 * 5^6 ‖ N` cannot have only a
    single additional prime factor (`ω(N) ≥ 3` beyond `{3, 5}` is forced directly by
    `LeafPlugin.ellipticTail` via `qpn_one_prime_tail_closed_1125`). -/
theorem qpn_div15_not_one_prime_tail_1125 :
    ∀ p a : ℕ, p.Prime → 1 ≤ a → Nat.Coprime 1125 p →
      ¬ IsQuasiperfect (1125 ^ 2 * p ^ (2 * a)) :=
  UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_1125

end UALBF.QPN.MultiplicityBounds
