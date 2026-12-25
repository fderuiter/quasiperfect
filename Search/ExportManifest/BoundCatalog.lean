import Lean
import Quasiperfect.Constants
import Search.ExportManifest.Types
import Search.ExportManifest.BoundVerifier
import Search.ExportManifest.BoundDiscovery

/-!
# Verified Bounds Catalog

Uses the strict MetaM environment discovery engine in
`Search.ExportManifest.BoundDiscovery` to select the strongest pure-kernel
`@[ualbf_core_theorem]` bound for every published `(family, branch)` slot across
`Quasiperfect` and `QuasiperfectCerts`, cross-checks `Quasiperfect.Constants`,
verifies structured PR #958 / #982 theorem groups, enforces complete coverage of
`@[ualbf_manifest_bound]` declarations, and discovers all pure-kernel certificate
milestones.
-/

namespace Search.ExportManifest

open Lean

private def verifyPow2Pow4DecimalDigits (k : Nat) : MetaM Nat := do
  let n := 2 ^ (4 ^ k)
  let d := log10Floor n + 1
  if d == 0 || !(10 ^ (d - 1) ≤ n && n < 10 ^ d) then
    throwError "Bound verification failed: decimal digit check failed for 2^(4^{k}) (d={d})"
  return d

private def recordHandled (handled : IO.Ref (Std.HashSet Name)) (names : Array Name) : MetaM Unit :=
  handled.modify fun s => names.foldl (fun acc n => acc.insert n) s

def verifyAllBounds (auditedRecords : Std.HashMap String TheoremRecord)
    (records : Array TheoremRecord) : MetaM VerifiedBoundsBundle := do
  let handledRef ← IO.mkRef ({} : Std.HashSet Name)
  let discover (slot : BoundSlot) : MetaM VerifiedNatBound := do
    let res ← discoverStrongestSlot auditedRecords records slot
    recordHandled handledRef res.matchedNames
    return res.winner
  let verifyRef (declName expectedConst : Name) : MetaM VerifiedTheoremRef := do
    let r ← verifyTheoremShape auditedRecords declName expectedConst
    recordHandled handledRef #[declName]
    return r

  -- 1. Cross-verify omega_bounds against strongest discovered theorems and Quasiperfect.Constants
  let omegaPrasadSunitha ← verifyCrossCheckedConstant
    (← discover {
      slotId := "omega.coprime_15", branch := .coprime15, target := .omegaN,
      pinned? := some `UALBF.QPN.HagisCohen.qpn_coprime_15_omega_ge_16 })
    "UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND"
    UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND
  let omegaDiv5Coprime3 ← verifyCrossCheckedConstant
    (← discover {
      slotId := "omega.coprime_3", branch := .coprime3, target := .omegaN,
      pinned? := some `UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_10 })
    "UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND"
    UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND
  let omegaHagis1982 ← verifyCrossCheckedConstant
    (← discover {
      slotId := "omega.unconditional", branch := .unconditional, target := .omegaN,
      pinned? := some `UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound })
    "UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND"
    UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND
  let omegaNotDiv15 ← discover {
    slotId := "omega.not_div_15", branch := .notDiv15, target := .omegaN }

  -- 1b. Higher coprime-partition omega bounds
  let omegaCoprime21 ← discover {
    slotId := "omega.coprime_21", branch := .coprime21, target := .omegaN }
  let omegaCoprime105 ← discover {
    slotId := "omega.coprime_105", branch := .coprime105, target := .omegaN }
  let omegaCoprime1155 ← discover {
    slotId := "omega.coprime_1155", branch := .coprime1155, target := .omegaN }
  let omegaCoprime15015 ← discover {
    slotId := "omega.coprime_15015", branch := .coprime15015, target := .omegaN }

  -- 2. Analytical lower bounds (including PR #954, #958 mod-9/mod-27, and PR #1037 div_3_5_17)
  let lbUnconditional ← discover {
    slotId := "lb.unconditional", branch := .unconditional, target := .selfN, includeLog10 := true }
  let lbDiv3 ← discover {
    slotId := "lb.div_3", branch := .div3, target := .selfN, includeLog10 := true }
  let lbDiv5Coprime3 ← discover {
    slotId := "lb.div_5_coprime_3", branch := .div5Coprime3, target := .selfN, includeLog10 := true }
  let lbDiv3Div5Div17 ← discover {
    slotId := "lb.div_3_5_17", branch := .div3Div5Div17, target := .selfN, includeLog10 := true }
  let lbCoprime3 ← discover {
    slotId := "lb.coprime_3", branch := .coprime3, target := .selfN, includeLog10 := true }
  let lbCoprime15 ← discover {
    slotId := "lb.coprime_15", branch := .coprime15, target := .selfN, includeLog10 := true }
  let lbCoprime21 ← discover {
    slotId := "lb.coprime_21", branch := .coprime21, target := .selfN, includeLog10 := true }
  let lbCoprime105 ← discover {
    slotId := "lb.coprime_105", branch := .coprime105, target := .selfN, includeLog10 := true }
  let lbCoprime1155 ← discover {
    slotId := "lb.coprime_1155", branch := .coprime1155, target := .selfN, includeLog10 := true }
  let lbCoprime15015 ← discover {
    slotId := "lb.coprime_15015", branch := .coprime15015, target := .selfN, includeLog10 := true }
  let lbCoprime15Mod9 ← discover {
    slotId := "lb.coprime_15_mod_9", branch := .coprime15Mod9OneOrSeven,
    target := .selfN, includeLog10 := true }
  let lbCoprime15Mod27 ← discover {
    slotId := "lb.coprime_15_mod_27", branch := .coprime15Mod27FourOrTwentyTwo,
    target := .selfN, includeLog10 := true }
  let lbDiv5Coprime3Mod9 ← discover {
    slotId := "lb.div_5_coprime_3_mod_9", branch := .div5Coprime3Mod9OneOrSeven,
    target := .selfN, includeLog10 := true }

  -- 3. Prime factor bounds (including PR #1024 P_3^+, P_4^+, 4-prime product & PR #1025 omega=7 upper bounds)
  let cP1 := `UALBF.QPN.LargestPrimeFactor.largestPrimeFactor
  let cP2 := `UALBF.QPN.LargestPrimeFactor.secondLargestPrimeFactor
  let cP3 := `UALBF.QPN.LargestPrimeFactor.thirdLargestPrimeFactor
  let cP4 := `UALBF.QPN.LargestPrimeFactor.fourthLargestPrimeFactor
  let lpfN ← discover {
    slotId := "lpf.p1", branch := .unconditional, target := .unaryFn cP1 }
  let secondLpfN ← discover {
    slotId := "lpf.p2", branch := .unconditional, target := .unaryFn cP2 }
  let lpfProduct ← discover {
    slotId := "lpf.prod2", branch := .unconditional, target := .mulConsts #[cP1, cP2] #[cP3, cP4] }
  let thirdLpfN ← discover {
    slotId := "lpf.p3", branch := .unconditional, target := .unaryFn cP3 }
  let lpfTripleProduct ← discover {
    slotId := "lpf.prod3", branch := .unconditional, target := .mulConsts #[cP1, cP2, cP3] #[cP4] }
  let fourthLpfN ← discover {
    slotId := "lpf.p4", branch := .unconditional, target := .unaryFn cP4 }
  let lpfQuadProduct ← discover {
    slotId := "lpf.prod4", branch := .unconditional, target := .mulConsts #[cP1, cP2, cP3, cP4] #[] }
  let omega7SecondPrimeUpper ← discover {
    slotId := "lpf.omega7_p2_upper", branch := .omegaEq7, direction := .upper,
    target := .unaryFn `UALBF.QPN.SmallestPrimeBound.secondPrime }
  let omega7ThirdPrimeUpper ← discover {
    slotId := "lpf.omega7_p3_upper", branch := .omegaEq7, direction := .upper,
    target := .unaryFn `UALBF.QPN.SmallestPrimeBound.thirdPrime }
  let lpfSigmaPrimary ← discover {
    slotId := "lpf.sigma", branch := .unconditional, target := .existsSigmaPrime }
  let lpfSigmaEquiv ← discover {
    slotId := "lpf.two_n_plus_one", branch := .unconditional, target := .existsTwoNPlusOnePrime }
  if lpfSigmaPrimary.value != lpfSigmaEquiv.value then
    throwError "Bound verification failed: {lpfSigmaPrimary.theoremName} ({lpfSigmaPrimary.value}) != {lpfSigmaEquiv.theoremName} ({lpfSigmaEquiv.value})"
  let lpfSigma : VerifiedSigmaPrimeBound := {
    primary := lpfSigmaPrimary
    equivalentTheorem := lpfSigmaEquiv.theoremName
  }

  -- 4. Multiplicity bounds (including PR #944, #1021, #1025 coprime partitions)
  let bigOmegaUncond ← discover {
    slotId := "big_omega_n.unconditional", branch := .unconditional, target := .bigOmegaN }
  let bigOmegaDiv15 ← discover {
    slotId := "big_omega_n.div_15", branch := .div15, target := .bigOmegaN }
  let bigOmegaDiv3Not5 ← discover {
    slotId := "big_omega_n.div_3_not_div_5", branch := .div3NotDiv5, target := .bigOmegaN }
  let bigOmegaDiv5Cop3 ← discover {
    slotId := "big_omega_n.div_5_coprime_3", branch := .div5Coprime3, target := .bigOmegaN }
  let bigOmegaCop15 ← discover {
    slotId := "big_omega_n.coprime_15", branch := .coprime15, target := .bigOmegaN }
  let bigOmegaCop21 ← discover {
    slotId := "big_omega_n.coprime_21", branch := .coprime21, target := .bigOmegaN }
  let bigOmegaCop105 ← discover {
    slotId := "big_omega_n.coprime_105", branch := .coprime105, target := .bigOmegaN }
  let bigOmegaCop1155 ← discover {
    slotId := "big_omega_n.coprime_1155", branch := .coprime1155, target := .bigOmegaN }
  let bigOmegaCop15015 ← discover {
    slotId := "big_omega_n.coprime_15015", branch := .coprime15015, target := .bigOmegaN }
  let bigOmegaN : VerifiedBranchedNatBound := {
    unconditional := bigOmegaUncond
    branches := [
      ("div_15", bigOmegaDiv15),
      ("div_3_not_div_5", bigOmegaDiv3Not5),
      ("div_5_coprime_3", bigOmegaDiv5Cop3),
      ("coprime_15", bigOmegaCop15),
      ("coprime_21", bigOmegaCop21),
      ("coprime_105", bigOmegaCop105),
      ("coprime_1155", bigOmegaCop1155),
      ("coprime_15015", bigOmegaCop15015)
    ]
  }

  let bigOmega2N1Uncond ← discover {
    slotId := "big_omega_2n1.unconditional", branch := .unconditional, target := .bigOmegaTwoNPlusOne }
  let bigOmega2N1NotDiv15 ← discover {
    slotId := "big_omega_2n1.not_div_15", branch := .notDiv15, target := .bigOmegaTwoNPlusOne }
  let bigOmega2N1Cop3 ← discover {
    slotId := "big_omega_2n1.coprime_3", branch := .coprime3, target := .bigOmegaTwoNPlusOne }
  let bigOmega2N1Cop15 ← discover {
    slotId := "big_omega_2n1.coprime_15", branch := .coprime15, target := .bigOmegaTwoNPlusOne }
  let bigOmegaTwoNPlusOne : VerifiedBranchedNatBound := {
    unconditional := bigOmega2N1Uncond
    branches := [
      ("not_div_15", bigOmega2N1NotDiv15),
      ("coprime_3", bigOmega2N1Cop3),
      ("coprime_15", bigOmega2N1Cop15)
    ]
  }

  -- 5. Divisor count bounds (including PR #944, #1021, #1025 coprime partitions)
  let tauUncond ← discover {
    slotId := "tau_n.unconditional", branch := .unconditional, target := .tauN }
  let tauDiv15 ← discover {
    slotId := "tau_n.div_15", branch := .div15, target := .tauN }
  let tauDiv3Not5 ← discover {
    slotId := "tau_n.div_3_not_div_5", branch := .div3NotDiv5, target := .tauN }
  let tauDiv5Cop3 ← discover {
    slotId := "tau_n.div_5_coprime_3", branch := .div5Coprime3, target := .tauN }
  let tauCop15 ← discover {
    slotId := "tau_n.coprime_15", branch := .coprime15, target := .tauN }
  let tauCop21 ← discover {
    slotId := "tau_n.coprime_21", branch := .coprime21, target := .tauN }
  let tauCop105 ← discover {
    slotId := "tau_n.coprime_105", branch := .coprime105, target := .tauN }
  let tauCop1155 ← discover {
    slotId := "tau_n.coprime_1155", branch := .coprime1155, target := .tauN }
  let tauCop15015 ← discover {
    slotId := "tau_n.coprime_15015", branch := .coprime15015, target := .tauN }
  let tauN : VerifiedBranchedNatBound := {
    unconditional := tauUncond
    branches := [
      ("div_15", tauDiv15),
      ("div_3_not_div_5", tauDiv3Not5),
      ("div_5_coprime_3", tauDiv5Cop3),
      ("coprime_15", tauCop15),
      ("coprime_21", tauCop21),
      ("coprime_105", tauCop105),
      ("coprime_1155", tauCop1155),
      ("coprime_15015", tauCop15015)
    ]
  }

  -- 6. Effective omega upper bounds
  let upperByOmega ← verifyRef
    `UALBF.QPN.UpperBoundByOmega.qpn_upper_bound_by_omega
    `UALBF.QPN.UpperBoundByOmega.omegaUpperBound
  let upperOfOmegaLe ← verifyRef
    `UALBF.QPN.UpperBoundByOmega.qpn_upper_bound_of_omega_le
    `UALBF.QPN.UpperBoundByOmega.omegaUpperBound
  let finiteOfOmegaLe ← verifyRef
    `UALBF.QPN.UpperBoundByOmega.qpn_finite_of_omega_le
    `Set.Finite
  let _ ← verifyPureTheorem auditedRecords `UALBF.QPN.UpperBoundByOmega.omegaUpperBound_eq_small
  let _ ← verifyPureTheorem auditedRecords `UALBF.QPN.UpperBoundByOmega.omegaUpperBound_eq_large
  let omegaUpperK7Digits ← verifyPow2Pow4DecimalDigits 7
  let omegaUpperK8Digits ← verifyPow2Pow4DecimalDigits 8

  -- 7. Structured PR #958 mod-9 head-product ceilings & PR #982 BHV/Ljunggren bounds
  let structuralBounds : VerifiedStructuralBounds := {
    mod9HeadProductBase := ← verifyRef
      `UALBF.QPN.AbundancyBound.head_product_bound_mod_nine_one_or_seven_ge7_251 `Finset.prod
    mod9HeadProductCert := ← verifyRef
      `UALBF.QPN.AbundancyBound.head_product_bound_mod_nine_one_or_seven_cert_ge7_251 `Finset.prod
    mod9HeadProductNotDiv7 := ← verifyRef
      `UALBF.QPN.AbundancyBound.head_product_bound_mod_nine_not_div_7_ge7_251 `Finset.prod
    mod9HeadProductDiv19 := ← verifyRef
      `UALBF.QPN.AbundancyBound.head_product_bound_mod_nine_div_19_ge7_251 `Finset.prod
    bhvSigmaLpfSixMulAddSeven := ← verifyRef
      `UALBF.QPN.LargestPrimeFactor.largestPrimeFactor_sigma_ge_six_mul_add_seven cP1
    ljunggrenOddValCattaneoGeSix := ← verifyRef
      `UALBF.QPN.LjunggrenBridge.qpn_card_odd_val_cattaneo_components_ge_six `Finset.card
    ljunggrenComponentSigmaNotSquare := ← verifyRef
      `UALBF.QPN.SigmaDiophantine.qpn_component_sigma_not_square `False
    bhvTwoNPlusOneOmegaGeThreeOfTauGeFour := ← verifyRef
      `UALBF.QPN.SigmaDiophantine.qpn_two_mul_add_one_omega_ge_three_of_tau_ge_four `Nat.primeFactors
  }

  -- 8. Fail-closed audit: every @[ualbf_manifest_bound] declaration must be verified & exported
  verifyManifestBoundCoverage auditedRecords records (← handledRef.get)

  -- 9. Sharded certificate bounds verified purely from compiled Lean Expr types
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
    lbDiv5Coprime3 := lbDiv5Coprime3
    lbDiv3Div5Div17 := lbDiv3Div5Div17
    lbCoprime3 := lbCoprime3
    lbCoprime15 := lbCoprime15
    lbCoprime21 := lbCoprime21
    lbCoprime105 := lbCoprime105
    lbCoprime1155 := lbCoprime1155
    lbCoprime15015 := lbCoprime15015
    lbCoprime15Mod9 := lbCoprime15Mod9
    lbCoprime15Mod27 := lbCoprime15Mod27
    lbDiv5Coprime3Mod9 := lbDiv5Coprime3Mod9
    lpfN := lpfN
    secondLpfN := secondLpfN
    lpfProduct := lpfProduct
    thirdLpfN := thirdLpfN
    lpfTripleProduct := lpfTripleProduct
    fourthLpfN := fourthLpfN
    lpfQuadProduct := lpfQuadProduct
    omega7SecondPrimeUpper := omega7SecondPrimeUpper
    omega7ThirdPrimeUpper := omega7ThirdPrimeUpper
    lpfSigma := lpfSigma
    bigOmegaN := bigOmegaN
    bigOmegaTwoNPlusOne := bigOmegaTwoNPlusOne
    tauN := tauN
    upperByOmega := upperByOmega
    upperOfOmegaLe := upperOfOmegaLe
    finiteOfOmegaLe := finiteOfOmegaLe
    omegaUpperK7Digits := omegaUpperK7Digits
    omegaUpperK8Digits := omegaUpperK8Digits
    structuralBounds := structuralBounds
    optionalBound10Cert := optionalBound10Cert
    discoveredCertMilestones := discoveredCertMilestones
  }

end Search.ExportManifest
