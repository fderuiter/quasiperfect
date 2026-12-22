import Lean
import Quasiperfect.Constants
import Search.ExportManifest.Types
import Search.ExportManifest.BoundVerifier

/-!
# Verified Bounds Catalog

Applies the strict MetaM verifiers in `Search.ExportManifest.BoundVerifier` to
every published bound theorem across `Quasiperfect` and `QuasiperfectCerts`
and discovers all pure-kernel certificate milestones.
-/

namespace Search.ExportManifest

open Lean

private def verifyPow2Pow4DecimalDigits (k : Nat) : MetaM Nat := do
  let n := 2 ^ (4 ^ k)
  let d := log10Floor n + 1
  if d == 0 || !(10 ^ (d - 1) ≤ n && n < 10 ^ d) then
    throwError "Bound verification failed: decimal digit check failed for 2^(4^{k}) (d={d})"
  return d

def verifyAllBounds (auditedRecords : Std.HashMap String TheoremRecord)
    (records : Array TheoremRecord) : MetaM VerifiedBoundsBundle := do
  -- 1. Cross-verify omega_bounds against compiled theorems and Quasiperfect.Constants
  let omegaPrasadSunitha ← verifyCrossCheckedConstant
    (← verifyLeLowerBound auditedRecords `UALBF.QPN.HagisCohen.qpn_coprime_15_omega_ge_16
      (some `Nat.primeFactors) .coprime15)
    "UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND"
    UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND
  let omegaDiv5Coprime3 ← verifyCrossCheckedConstant
    (← verifyLeLowerBound auditedRecords `UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_10
      (some `Nat.primeFactors) .coprime3)
    "UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND"
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND
  let omegaHagis1982 ← verifyCrossCheckedConstant
    (← verifyLeLowerBound auditedRecords `UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound
      (some `Nat.primeFactors) .unconditional)
    "UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND"
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND
  let omegaNotDiv15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.PrasadSunitha.qpn_not_div_15_omega_ge_8
      (some `Nat.primeFactors) .notDiv15

  -- 1b. Higher coprime-partition omega bounds
  let omegaCoprime21 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.HagisCohen.qpn_coprime_21_omega_ge_12
      (some `Nat.primeFactors) .coprime21
  let omegaCoprime105 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.PrasadSunitha.qpn_coprime_105_omega_bound
      (some `Nat.primeFactors) .coprime105
  let omegaCoprime1155 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.HagisCohen.qpn_coprime_1155_omega_ge_42
      (some `Nat.primeFactors) .coprime1155
  let omegaCoprime15015 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.PrasadSunitha.qpn_coprime_15015_omega_bound
      (some `Nat.primeFactors) .coprime15015

  -- 2. Analytical lower bounds
  let lbUnconditional ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_unconditional
      none .unconditional true
  let lbDiv3 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_div_3
      none .div3 true
  let lbCoprime3 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_3
      none .coprime3 true
  let lbCoprime15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_coprime_15
      none .coprime15 true
  let lbCoprime21 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.HagisCohen.qpn_lower_bound_coprime_21_sq
      none .coprime21 true
  let lbCoprime105 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.PrasadSunitha.qpn_lower_bound_coprime_105_sq
      none .coprime105 true
  let lbCoprime1155 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.HagisCohen.qpn_lower_bound_coprime_1155_sq
      none .coprime1155 true
  let lbCoprime15015 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.PrasadSunitha.qpn_lower_bound_coprime_15015_sq
      none .coprime15015 true

  -- 3. Prime factor bounds
  let lpfN ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_ge_101
      (some `UALBF.QPN.LargestPrimeFactor.largestPrimeFactor) .unconditional
  let secondLpfN ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.LargestPrimeFactor.secondLargestPrimeFactor_ge_67
      (some `UALBF.QPN.LargestPrimeFactor.secondLargestPrimeFactor) .unconditional
  let lpfProduct ←
    verifyLeLowerBound auditedRecords
      `UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_mul_secondLargestPrimeFactor_ge_6499
      (some `UALBF.QPN.LargestPrimeFactor.secondLargestPrimeFactor) .unconditional
  let thirdLpfN ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.LargestPrimeFactor.thirdLargestPrimeFactor_ge_29
      (some `UALBF.QPN.LargestPrimeFactor.thirdLargestPrimeFactor) .unconditional
  let lpfTripleProduct ←
    verifyLeLowerBound auditedRecords
      `UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_mul_second_mul_third_ge_188471
      (some `UALBF.QPN.LargestPrimeFactor.thirdLargestPrimeFactor) .unconditional
  let lpfSigmaPrimary ←
    verifyExistsPrimeFactorGeBound auditedRecords `UALBF.QPN.SmoothnessBound.qpn_sigma_largest_prime_factor_ge_281
  let lpfSigmaEquiv ←
    verifyExistsPrimeFactorGeBound auditedRecords `UALBF.QPN.SmoothnessBound.qpn_two_mul_add_one_prime_factor_ge_281
  if lpfSigmaPrimary.value != lpfSigmaEquiv.value then
    throwError "Bound verification failed: {lpfSigmaPrimary.theoremName} ({lpfSigmaPrimary.value}) != {lpfSigmaEquiv.theoremName} ({lpfSigmaEquiv.value})"
  let lpfSigma : VerifiedSigmaPrimeBound := {
    primary := lpfSigmaPrimary
    equivalentTheorem := lpfSigmaEquiv.theoremName
  }

  -- 4. Multiplicity bounds
  let bigOmegaUncond ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_22
      (some `Nat.factorization) .unconditional
  let bigOmegaDiv15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_22_div_15
      (some `Nat.factorization) .div15
  let bigOmegaDiv3Not5 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_22_div_3_not_div_5
      (some `Nat.factorization) .div3NotDiv5
  let bigOmegaDiv5Cop3 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_22_div_5_coprime_3
      (some `Nat.factorization) .div5Coprime3
  let bigOmegaCop15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_bigOmega_ge_32_coprime_15
      (some `Nat.factorization) .coprime15
  let bigOmegaN : VerifiedBranchedNatBound := {
    unconditional := bigOmegaUncond
    branches := [
      ("div_15", bigOmegaDiv15),
      ("div_3_not_div_5", bigOmegaDiv3Not5),
      ("div_5_coprime_3", bigOmegaDiv5Cop3),
      ("coprime_15", bigOmegaCop15)
    ]
  }

  let bigOmega2N1Uncond ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_7
      (some `Nat.factorization) .unconditional
  let bigOmega2N1NotDiv15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_8_not_div_15
      (some `Nat.factorization) .notDiv15
  let bigOmega2N1Cop3 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_10_coprime_3
      (some `Nat.factorization) .coprime3
  let bigOmega2N1Cop15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_two_mul_add_one_bigOmega_ge_16_coprime_15
      (some `Nat.factorization) .coprime15
  let bigOmegaTwoNPlusOne : VerifiedBranchedNatBound := {
    unconditional := bigOmega2N1Uncond
    branches := [
      ("not_div_15", bigOmega2N1NotDiv15),
      ("coprime_3", bigOmega2N1Cop3),
      ("coprime_15", bigOmega2N1Cop15)
    ]
  }

  -- 5. Divisor count bounds
  let tauUncond ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_tau_ge_14175
      (some `Nat.divisors) .unconditional
  let tauDiv15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_tau_ge_14175_div_15
      (some `Nat.divisors) .div15
  let tauDiv3Not5 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_tau_ge_30375_div_3_not_div_5
      (some `Nat.divisors) .div3NotDiv5
  let tauDiv5Cop3 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_tau_ge_137781_div_5_coprime_3
      (some `Nat.divisors) .div5Coprime3
  let tauCop15 ←
    verifyLeLowerBound auditedRecords `UALBF.QPN.MultiplicityBounds.qpn_tau_ge_43046721_coprime_15
      (some `Nat.divisors) .coprime15
  let tauN : VerifiedBranchedNatBound := {
    unconditional := tauUncond
    branches := [
      ("div_15", tauDiv15),
      ("div_3_not_div_5", tauDiv3Not5),
      ("div_5_coprime_3", tauDiv5Cop3),
      ("coprime_15", tauCop15)
    ]
  }

  -- 6. Effective omega upper bounds
  let upperByOmega ←
    verifyTheoremShape auditedRecords `UALBF.QPN.UpperBoundByOmega.qpn_upper_bound_by_omega
      `UALBF.QPN.UpperBoundByOmega.omegaUpperBound
  let upperOfOmegaLe ←
    verifyTheoremShape auditedRecords `UALBF.QPN.UpperBoundByOmega.qpn_upper_bound_of_omega_le
      `UALBF.QPN.UpperBoundByOmega.omegaUpperBound
  let finiteOfOmegaLe ←
    verifyTheoremShape auditedRecords `UALBF.QPN.UpperBoundByOmega.qpn_finite_of_omega_le
      `Set.Finite
  let _ ← verifyPureTheorem auditedRecords `UALBF.QPN.UpperBoundByOmega.omegaUpperBound_eq_small
  let _ ← verifyPureTheorem auditedRecords `UALBF.QPN.UpperBoundByOmega.omegaUpperBound_eq_large
  let omegaUpperK7Digits ← verifyPow2Pow4DecimalDigits 7
  let omegaUpperK8Digits ← verifyPow2Pow4DecimalDigits 8

  -- 7. Sharded certificate bounds verified purely from compiled Lean Expr types
  let optionalBound10Cert ←
    verifyOptionalBoundCert auditedRecords `UALBF.Certificate.Bound10Cert.no_qpn_le_10_10
  let discoveredCertMilestones ← discoverVerifiedCertBounds auditedRecords records

  return {
    omegaPrasadSunitha := omegaPrasadSunitha
    omegaDiv5Coprime3 := omegaDiv5Coprime3
    omegaHagis1982 := omegaHagis1982
    omegaNotDiv15 := omegaNotDiv15
    omegaCoprime21 := omegaCoprime21
    omegaCoprime105 := omegaCoprime105
    omegaCoprime1155 := omegaCoprime1155
    omegaCoprime15015 := omegaCoprime15015
    lbUnconditional := lbUnconditional
    lbDiv3 := lbDiv3
    lbCoprime3 := lbCoprime3
    lbCoprime15 := lbCoprime15
    lbCoprime21 := lbCoprime21
    lbCoprime105 := lbCoprime105
    lbCoprime1155 := lbCoprime1155
    lbCoprime15015 := lbCoprime15015
    lpfN := lpfN
    secondLpfN := secondLpfN
    lpfProduct := lpfProduct
    thirdLpfN := thirdLpfN
    lpfTripleProduct := lpfTripleProduct
    lpfSigma := lpfSigma
    bigOmegaN := bigOmegaN
    bigOmegaTwoNPlusOne := bigOmegaTwoNPlusOne
    tauN := tauN
    upperByOmega := upperByOmega
    upperOfOmegaLe := upperOfOmegaLe
    finiteOfOmegaLe := finiteOfOmegaLe
    omegaUpperK7Digits := omegaUpperK7Digits
    omegaUpperK8Digits := omegaUpperK8Digits
    optionalBound10Cert := optionalBound10Cert
    discoveredCertMilestones := discoveredCertMilestones
  }

end Search.ExportManifest
