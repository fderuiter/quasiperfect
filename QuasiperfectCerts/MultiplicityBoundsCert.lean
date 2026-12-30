import Quasiperfect.MultiplicityBounds
import Quasiperfect.MultiplicityBoundsLifted
import QuasiperfectCerts.Coprime105Omega28Cert
import QuasiperfectCerts.Coprime1155Omega42Cert
import QuasiperfectCerts.Div3Omega8Cert
import QuasiperfectCerts.Div3Omega22Cert
import QuasiperfectCerts.Div15ConfigBCert
import QuasiperfectCerts.Div15Omega20Cert
import QuasiperfectCerts.Div15ConfigDECert
import QuasiperfectCerts.Div15ConfigCCert
import QuasiperfectCerts.Div15ConfigFCert
import QuasiperfectCerts.Div15Omega22Cert
import QuasiperfectCerts.EllipticTailCert
import QuasiperfectCerts.PrasadSunithaCert
import QuasiperfectCerts.QuadFormNeg2BottleneckCert
import QuasiperfectCerts.ValuationOrderCert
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
open UALBF.QPN.Div3Omega22
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigDE
open UALBF.QPN.Div15ConfigC
open UALBF.QPN.Div15ConfigF
open UALBF.QPN.Div15Omega22
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ValuationOrderCert
open UALBF.Certificate.QuadFormNeg2BottleneckCerts

@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_7 {N : ℕ} (h_qpn : IsQuasiperfect N) :
    7 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  qpn_two_mul_add_one_bigOmega_ge_7_of_cert omegaBoundsHyp h_qpn
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_10_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) : 10 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  qpn_two_mul_add_one_bigOmega_ge_10_coprime_3_of_cert omegaBoundsHyp h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_9_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) : 9 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_two_mul_add_one_bigOmega_ge_10_coprime_3 h_qpn h_coprime)
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_8_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) : 8 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_two_mul_add_one_bigOmega_ge_9_coprime_3 h_qpn h_coprime)
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_16_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 16 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  qpn_two_mul_add_one_bigOmega_ge_16_coprime_15_of_cert omegaBoundsHyp h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_15_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 15 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_two_mul_add_one_bigOmega_ge_16_coprime_15 h_qpn h_coprime)
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_12_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) : 12 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  qpn_two_mul_add_one_bigOmega_ge_12_coprime_21_of_cert omegaBoundsHyp h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_28_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) : 28 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (UALBF.QPN.HagisCohen.qpn_coprime_105_omega_ge_28 h_qpn h_coprime)
    (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_27_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) : 27 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_two_mul_add_one_bigOmega_ge_28_coprime_105 h_qpn h_coprime)
@[ualbf_core_theorem]
theorem qpn_two_mul_add_one_bigOmega_ge_42_coprime_1155 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 1155 = 1) : 42 ≤ (2 * N + 1).factorization.sum (fun _ k => k) :=
  le_trans (UALBF.QPN.HagisCohen.qpn_coprime_1155_omega_ge_42 h_qpn h_coprime)
    (qpn_omega_le_two_mul_add_one_bigOmega h_qpn)
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_16_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    16 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_16_div_3_of_cert omegaBoundsHyp h_qpn h3
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_36_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) : 36 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_36_div_5_coprime_3_of_cert improvedPrimeFloorTable_valid h_qpn h_coprime h5
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_20_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) : 20 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_20_coprime_3_of_cert omegaBoundsHyp h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_24_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) : 24 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_36_div_5_coprime_3 h_qpn h_coprime h5)
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_22_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) : 22 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_24_div_5_coprime_3 h_qpn h_coprime h5)
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_20_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) : 20 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_22_div_5_coprime_3 h_qpn h_coprime h5)
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_84_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 84 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_84_coprime_15_of_cert improvedPrimeFloorTable_valid h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_32_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 32 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_84_coprime_15 h_qpn h_coprime)
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_30_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 30 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_32_coprime_15 h_qpn h_coprime)
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_bigOmega_ge_36_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) : 36 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_36_coprime_21_of_cert improvedPrimeFloorTable_valid h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_24_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) : 24 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_36_coprime_21 h_qpn h_coprime)
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_bigOmega_ge_84_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) : 84 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_84_coprime_105_of_cert improvedPrimeFloorTable_valid h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_54_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) : 54 ≤ N.factorization.sum (fun _ k => k) :=
  le_trans (by omega) (qpn_bigOmega_ge_84_coprime_105 h_qpn h_coprime)
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_bigOmega_ge_84_coprime_1155 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 1155 = 1) : 84 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_84_coprime_1155_of_cert
    (fun hq hc => UALBF.QPN.HagisCohen.qpn_coprime_1155_omega_ge_42 hq hc) h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_tau_ge_3645_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    3645 ≤ N.divisors.card :=
  qpn_tau_ge_3645_div_3_of_cert omegaBoundsHyp h_qpn h3
@[ualbf_core_theorem]
theorem qpn_tau_ge_126413_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) : 126413 ≤ N.divisors.card :=
  qpn_tau_ge_126413_div_5_coprime_3_of_cert improvedPrimeFloorTable_valid h_qpn h_coprime h5
@[ualbf_core_theorem]
theorem qpn_tau_ge_59049_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) : 59049 ≤ N.divisors.card :=
  qpn_tau_ge_59049_coprime_3_of_cert omegaBoundsHyp h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_tau_ge_137781_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) : 137781 ≤ N.divisors.card :=
  qpn_tau_ge_137781_div_5_coprime_3_of_cert omegaBoundsHyp h_qpn h_coprime h5
@[ualbf_core_theorem]
theorem qpn_tau_ge_45927_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) : 45927 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_137781_div_5_coprime_3 h_qpn h_coprime h5)
@[ualbf_core_theorem]
theorem qpn_tau_ge_15309_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 3 = 1) (h5 : 5 ∣ N) : 15309 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_45927_div_5_coprime_3 h_qpn h_coprime h5)
@[ualbf_core_theorem]
theorem qpn_tau_ge_342566866811_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 342566866811 ≤ N.divisors.card :=
  qpn_tau_ge_342566866811_coprime_15_of_cert improvedPrimeFloorTable_valid h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_tau_ge_43046721_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 43046721 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_342566866811_coprime_15 h_qpn h_coprime)
@[ualbf_core_theorem]
theorem qpn_tau_ge_14348907_coprime_15 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) : 14348907 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_43046721_coprime_15 h_qpn h_coprime)
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_tau_ge_1240029_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) : 1240029 ≤ N.divisors.card :=
  qpn_tau_ge_1240029_coprime_21_of_cert omegaBoundsHyp improvedPrimeFloorTable_valid h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_tau_ge_531441_coprime_21 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 21 = 1) : 531441 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_1240029_coprime_21 h_qpn h_coprime)
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_tau_ge_22876792454961_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) : 22876792454961 ≤ N.divisors.card :=
  qpn_tau_ge_22876792454961_coprime_105_of_cert
    (fun hq hc => UALBF.QPN.HagisCohen.qpn_coprime_105_omega_ge_28 hq hc) h_qpn h_coprime
@[ualbf_core_theorem]
theorem qpn_tau_ge_7625597484987_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 105 = 1) : 7625597484987 ≤ N.divisors.card :=
  le_trans (by omega) (qpn_tau_ge_22876792454961_coprime_105 h_qpn h_coprime)
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem qpn_tau_ge_109418989131512359209_coprime_1155 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 1155 = 1) : 109418989131512359209 ≤ N.divisors.card :=
  qpn_tau_ge_109418989131512359209_coprime_1155_of_cert
    (fun hq hc => UALBF.QPN.HagisCohen.qpn_coprime_1155_omega_ge_42 hq hc) h_qpn h_coprime

/-- Unconditional small-prime valuation bump for obstructed `q ∈ {7, 11, 13, 19, 23, 29, 31, 37, 43}`
    dividing a quasiperfect number `N` with `15 ∣ N`. -/
@[ualbf_core_theorem]
theorem qpn_div15_small_prime_valuation_bump {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h15 : 15 ∣ N) (hq_dvd : q ∣ N)
    (hq_mem : q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨
      q = 42 + 1) :
    12 ≤ N.factorization 3 ∨ 16 ≤ N.factorization 5 ∨ 4 ≤ N.factorization q :=
  qpn_div15_small_prime_valuation_bump_of_cert quadFormNeg2_obstructed_primes_refuted
    h_qpn h15 hq_dvd hq_mem

/-- Direct `Ω(N) ≥ 22` lower bound for `15 ∣ N` whenever any obstructed small prime
    `q ∈ {7, 11, 13, 19, 23, 29, 31, 37, 43}` divides `N`, bypassing `Div15Omega20Refuted`
    via `qpn_div15_small_prime_valuation_bump`. -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_22_div_15_of_small_prime {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h15 : 15 ∣ N) (hq_dvd : q ∣ N)
    (hq_mem : q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨
      q = 42 + 1) :
    22 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_22_div_15_of_small_prime_of_cert omegaBoundsHyp
    quadFormNeg2_obstructed_primes_refuted
    h_qpn h15 hq_dvd hq_mem

/-- Branch `15 ∣ N` (`3 ∣ N ∧ 5 ∣ N`): `Ω(N) ≥ 24`. -/
@[ualbf_core_theorem]
theorem qpn_bigOmega_ge_24_div_15 {N : ℕ} (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N) :
    24 ≤ N.factorization.sum (fun _ k => k) :=
  qpn_bigOmega_ge_24_div_15_of_refuted omegaBoundsHyp h_qpn h15
    qpn_div15_omega20_refuted qpn_div15_config_b_refuted qpn_div15_omega22_refuted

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
  qpn_bigOmega_ge_24_div_3_not_div_5_of_omega improvedPrimeFloorTable_valid h_qpn h3 h5
    (qpn_div_3_not_div_5_omega_ge_8 h_qpn h3 h5)
    qpn_div3_not_div5_omega8_bigOmega22_refuted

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
  qpn_tau_ge_25515_div_15_of_refuted omegaBoundsHyp h_qpn h15
    qpn_div15_omega20_refuted qpn_div15_config_b_refuted qpn_div15_config_c_refuted
    qpn_div15_config_d_refuted qpn_div15_config_e_refuted qpn_div15_config_f_refuted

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
  qpn_tau_ge_14175_div_15_of_refuted omegaBoundsHyp h_qpn h15 qpn_div15_omega20_refuted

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
  qpn_tau_ge_30375_div_3_not_div_5_of_omega improvedPrimeFloorTable_valid h_qpn h3 h5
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

/-- Any quasiperfect number with `15 ∣ N` and exact `3^4 * 5^6 ‖ N` (`m₀ = 1125`)
    has neither a one-prime nor a two-prime cofactor tail (`ω(N / 1125^2) ≥ 3`),
    combining `qpn_one_prime_tail_closed_1125` and `qpn_two_prime_tail_closed_1125`
    with `qpn_tau_ge_19845_div_15`. -/
@[ualbf_core_theorem]
theorem qpn_div15_exact_1125_not_le_two_prime_tail {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_dvd : 1125 ^ 2 ∣ N) (h_cop : Nat.Coprime 1125 (N / 1125 ^ 2)) :
    3 ≤ (N / 1125 ^ 2).primeFactors.card := by
  set K := N / 1125 ^ 2
  have hN_eq : N = 1125 ^ 2 * K := (Nat.mul_div_cancel' h_dvd).symm
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have hK_ne : K ≠ 0 := fun h0 => hN_ne (by rw [hN_eq, h0, mul_zero])
  have hK_info : ∀ p ∈ K.primeFactors,
      p.Prime ∧ Nat.Coprime 1125 p ∧ ∃ a : ℕ, 1 ≤ a ∧ K.factorization p = 2 * a := by
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd_K := (Nat.mem_primeFactors.mp hp).2.1
    have hp_dvd_N : p ∣ N := dvd_trans hp_dvd_K (by rw [hN_eq]; exact dvd_mul_left K (1125 ^ 2))
    have hp_N : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_N, hN_ne⟩
    have hcop_p : Nat.Coprime 1125 p := h_cop.coprime_dvd_right hp_dvd_K
    have hp_ndvd : ¬ p ∣ 1125 := fun hd => by
      have h1 : p ∣ Nat.gcd 1125 p := Nat.dvd_gcd hd dvd_rfl
      rw [hcop_p.gcd_eq_one] at h1; exact hp_prime.not_dvd_one h1
    have hfac_m0 : (1125 ^ 2).factorization p = 0 := by
      rw [Nat.factorization_pow]; simp [Nat.factorization_eq_zero_of_not_dvd hp_ndvd]
    have hfac_eq : K.factorization p = N.factorization p := by
      have hmul : N.factorization p = (1125 ^ 2).factorization p + K.factorization p := by
        rw [hN_eq, Nat.factorization_mul (by decide) hK_ne]; rfl
      omega
    obtain ⟨a, ha⟩ := UALBF.QPN.BasicProperties.qpn_factorization_even h_qpn p
    have hge2 := UALBF.QPN.BasicProperties.qpn_factorization_ge_two h_qpn hp_N
    exact ⟨hp_prime, hcop_p, a, by omega, by omega⟩
  by_contra hlt
  have hlt' : K.primeFactors.card < 3 := Nat.lt_of_not_le hlt
  have hK_prod : ∏ p ∈ K.primeFactors, p ^ K.factorization p = K :=
    Nat.prod_factorization_pow_eq_self hK_ne
  interval_cases hcard : K.primeFactors.card
  · have h_empty : K.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    rw [h_empty, Finset.prod_empty] at hK_prod
    have hN_1125 : N = 1125 ^ 2 := by rw [hN_eq, ← hK_prod, mul_one]
    have hsig := h_qpn.2
    rw [hN_1125] at hsig
    have h1125 : (1125 ^ 2 : ℕ) = 3 ^ 4 * 5 ^ 6 := by decide
    have hval : sigma (1125 ^ 2) = 121 * 19531 := by
      have hsig_eq : sigma (1125 ^ 2) = ArithmeticFunction.sigma 1 (1125 ^ 2) := by
        simp [sigma, ArithmeticFunction.sigma_apply]
      rw [hsig_eq, h1125,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
          (by decide : Nat.Coprime (3 ^ 4) (5 ^ 6)),
        ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
        ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
      decide
    omega
  · obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hcard
    obtain ⟨hp_prime, hcop_p, a, ha1, hfac_p⟩ := hK_info p (by rw [hp_set]; simp)
    rw [hp_set, Finset.prod_singleton, hfac_p] at hK_prod
    exact UALBF.QPN.EllipticTailCert.qpn_one_prime_tail_closed_1125 p a hp_prime ha1 hcop_p
      ((by rw [hN_eq, ← hK_prod] : N = 1125 ^ 2 * p ^ (2 * a)) ▸ h_qpn)
  · obtain ⟨p, q, hne, hpq_set⟩ := Finset.card_eq_two.mp hcard
    obtain ⟨hp_prime, hcop_p, a, ha1, hfac_p⟩ := hK_info p (by rw [hpq_set]; simp)
    obtain ⟨hq_prime, hcop_q, b, hb1, hfac_q⟩ := hK_info q (by rw [hpq_set]; simp)
    rw [hpq_set, Finset.prod_pair hne, hfac_p, hfac_q] at hK_prod
    exact UALBF.QPN.EllipticTailCert.qpn_two_prime_tail_closed_1125 p a q b
      hp_prime hq_prime hne ha1 hb1 hcop_p hcop_q
      ((by rw [hN_eq, ← hK_prod, mul_assoc] : N = 1125 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) ▸ h_qpn)

end UALBF.QPN.MultiplicityBounds
