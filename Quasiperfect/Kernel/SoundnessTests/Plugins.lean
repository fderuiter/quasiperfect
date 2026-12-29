import Quasiperfect.Kernel.CompressionCore
import Quasiperfect.Kernel.Div15ConfigBCore
import Quasiperfect.Kernel.Div15Omega20Core
import Quasiperfect.Kernel.Div3Omega22Core
import Quasiperfect.Kernel.QuadFormNeg2CertCore
import Quasiperfect.Kernel.RefutationTree.Soundness
import Quasiperfect.Kernel.SigmaSmoothnessBHVCore
import Quasiperfect.Kernel.SigmaSmoothnessCore
import Quasiperfect.Kernel.SoundnessTests.Core
import Quasiperfect.Kernel.ValuationOrderCore

namespace UALBF.Certificate.SoundnessTests

open UALBF UALBF.Certificate UALBF.Certificate.Soundness
open UALBF.Kernel

/-! ## Conditioned Mod-72, Mod-5, and Special-Factor Parity Kernel Self-Tests -/

/-- Positive kernel test: `touchardMod72` with `3 ∣ N` refutes `σ(N) ≡ 43 (mod 72)`
    (which passes unconditioned mod-24 since `43 ≡ 19 (mod 24)`). -/
theorem positive_touchardMod72_div3_mod9_refuted :
    checkLeaf .touchardMod72
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 43, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Positive kernel test: `touchardMod72` with `3 ∣ N` and no fixed suffix refutes `3 ∣ σ(N_L)`. -/
theorem positive_touchardMod72_div3_open_refuted :
    checkLeaf .touchardMod72
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 21, fixedSuffix := none }
      1000 = true := by
  decide

/-- Positive kernel test: `touchardMod72` with `3 ∤ N` refutes `σ(N) ≡ 19 (mod 24)`. -/
theorem positive_touchardMod72_coprime3_refuted :
    checkLeaf .touchardMod72
      { excluded := [3], prefixProd := 25, sigmaPrefix := 19, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Negative kernel test: `touchardMod72` with `3 ∣ N` rejects `σ(N) ≡ 19 (mod 72)`. -/
theorem negative_touchardMod72_div3_valid_rejected :
    checkLeaf .touchardMod72
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 19, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Negative kernel test: `touchardMod72` with `3 ∤ N` rejects `σ(N) ≡ 3 (mod 24)`. -/
theorem negative_touchardMod72_coprime3_valid_rejected :
    checkLeaf .touchardMod72
      { excluded := [3], prefixProd := 25, sigmaPrefix := 3, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Positive kernel test: `mod5Reachability` with `5 ∣ N` refutes `σ(N) ≡ 3 (mod 5)`. -/
theorem positive_mod5Reachability_div5_refuted :
    checkLeaf .mod5Reachability
      { exactVals := [(5, 1)], prefixProd := 25, sigmaPrefix := 3, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Positive kernel test: `mod5Reachability` refutes `5 ∣ σ(N_L)` with open suffix. -/
theorem positive_mod5Reachability_open_zero_refuted :
    checkLeaf .mod5Reachability
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 25, fixedSuffix := none }
      1000 = true := by
  decide

/-- Positive kernel test: `mod5Reachability` with `5 ∤ N` refutes `σ(N) ≡ 2 (mod 5)`. -/
theorem positive_mod5Reachability_coprime5_refuted :
    checkLeaf .mod5Reachability
      { excluded := [5], prefixProd := 81, sigmaPrefix := 2, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Negative kernel test: `mod5Reachability` with `5 ∣ N` rejects `σ(N) ≡ 1 (mod 5)`. -/
theorem negative_mod5Reachability_div5_valid_rejected :
    checkLeaf .mod5Reachability
      { exactVals := [(5, 1)], prefixProd := 25, sigmaPrefix := 31, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Negative kernel test: `mod5Reachability` with `5 ∤ N` rejects `σ(N) ≡ 3 (mod 5)`. -/
theorem negative_mod5Reachability_coprime5_valid_rejected :
    checkLeaf .mod5Reachability
      { excluded := [5], prefixProd := 81, sigmaPrefix := 13, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Positive kernel test: `specialFactorParity` refutes `fixedSuffix = some 1` with 0 special factors. -/
theorem positive_specialFactorParity_fixed1_even_refuted :
    checkLeaf .specialFactorParity
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Positive kernel test: `specialFactorParity` refutes `fixedSuffix = some 5` with 1 special factor in prefix (total 2). -/
theorem positive_specialFactorParity_fixed5_even_refuted :
    checkLeaf .specialFactorParity
      { exactVals := [(13, 1)], prefixProd := 169, sigmaPrefix := 183, fixedSuffix := some 5 }
      5000 = true := by
  decide

/-- Positive kernel test: `specialFactorParity` refutes open branch with 0 special factors when no `p ≡ 1 (mod 4)` fits below bound. -/
theorem positive_specialFactorParity_open_no_fit_refuted :
    checkLeaf .specialFactorParity
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121,
        excluded := [5], minPrime := 7, fixedSuffix := none }
      13000 = true := by
  decide

/-- Negative kernel test: `specialFactorParity` rejects `fixedSuffix = some 1` with 1 (odd) special factor. -/
theorem negative_specialFactorParity_fixed1_odd_rejected :
    checkLeaf .specialFactorParity
      { exactVals := [(5, 1)], prefixProd := 25, sigmaPrefix := 31, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Negative kernel test: `specialFactorParity` rejects open branch when `p = 13 ≡ 1 (mod 4)` still fits (`81 * 169 = 13689 ≤ 14000`). -/
theorem negative_specialFactorParity_open_fits_rejected :
    checkLeaf .specialFactorParity
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121,
        excluded := [5], minPrime := 7, fixedSuffix := none }
      14000 = false := by
  decide

/-- Negative kernel test: `specialFactorParity` rejects open branch when `higherDivs` contains `p = 5 ≡ 1 (mod 4)`. -/
theorem negative_specialFactorParity_higher_mod4_eq1_rejected :
    checkLeaf .specialFactorParity
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121,
        higherDivs := [(5, 4)], minPrime := 7, fixedSuffix := none }
      100000 = false := by
  decide

/-- Positive kernel test: `mod16Conservation` refutes weight-2 witness `3^4` (`σ(81) = 121 ≡ 9 mod 16`) with `fixedSuffix = some 1`. -/
theorem positive_mod16Conservation_weight2_fixed1_refuted :
    checkLeaf .mod16Conservation
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121, fixedSuffix := some 1 }
      1000 = true := by
  decide

/-- Positive kernel test: `mod16Conservation` refutes weight-3 witness `5^6` (`σ(15625) = 19531 ≡ 11 mod 16`) on open branch when no unassigned prime fits. -/
theorem positive_mod16Conservation_weight3_open_no_fit_refuted :
    checkLeaf .mod16Conservation
      { exactVals := [(5, 3)], prefixProd := 15625, sigmaPrefix := 19531,
        excluded := [3], minPrime := 7, fixedSuffix := none }
      700000 = true := by
  decide

/-- Positive kernel test: `mod16Conservation` refutes weight-2 witness `7^2` (`σ(49) = 57 ≡ 9 mod 16, ≡ 1 mod 4`) when no `q ≡ 1 (mod 4)` fits. -/
theorem positive_mod16Conservation_weight2_open_no_mod4_eq1_refuted :
    checkLeaf .mod16Conservation
      { exactVals := [(7, 1)], prefixProd := 49, sigmaPrefix := 57,
        excluded := [3, 5], minPrime := 11, fixedSuffix := none }
      8200 = true := by
  decide

/-- Negative kernel test: `mod16Conservation` rejects `fixedSuffix = some 1` when `σ(N_L) ≡ 3 (mod 16)` (`17^2`, `σ = 307 ≡ 3 mod 16`). -/
theorem negative_mod16Conservation_fixed1_mod16_eq3_rejected :
    checkLeaf .mod16Conservation
      { exactVals := [(17, 1)], prefixProd := 289, sigmaPrefix := 307, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-- Negative kernel test: `mod16Conservation` rejects weight-3 witness `5^6` on open branch when `7^2` still fits (`15625 * 49 = 765625 ≤ 800000`). -/
theorem negative_mod16Conservation_weight3_open_fits_rejected :
    checkLeaf .mod16Conservation
      { exactVals := [(5, 3)], prefixProd := 15625, sigmaPrefix := 19531,
        excluded := [3], minPrime := 7, fixedSuffix := none }
      800000 = false := by
  decide

/-! ## Witness-Checked Primality, Factorization & Adaptive Multi-Level Shard Kernel Tests -/

/-- Valid Pocklington primality certificate for `4294967311 = 2^32 + 15 > 2^32`. -/
private def samplePocklingtonPrimeAbove2Pow32 : PrimalityCert :=
  .pocklington 4294967311 3 95443718 45
    [(2, 1), (131, 1), (364289, 1)]
    [.smallPrime 2, .smallPrime 131, .smallPrime 364289]

/-- Positive kernel test: `isPrimeWithWitness` accepts Pocklington witness for prime `> 2^32`. -/
theorem positive_pocklington_prime_above_2pow32 :
    isPrimeWithWitness 4294967311 (some samplePocklingtonPrimeAbove2Pow32) = true := by
  decide

/-- Positive kernel theorem: `4294967311 > 2^32` is prime via `isPrimeWithWitness_sound`. -/
theorem prime_4294967311_via_pocklington : Nat.Prime 4294967311 :=
  WitnessSoundness.isPrimeWithWitness_sound 4294967311
    (some samplePocklingtonPrimeAbove2Pow32) positive_pocklington_prime_above_2pow32

/-- Negative kernel test: large prime `> 2^32` without witness is rejected by `isPrimeWithWitness`. -/
theorem negative_large_prime_without_witness_rejected :
    isPrimeWithWitness 4294967311 none = false := by
  decide

/-- Negative kernel test: forged Pocklington witness for composite `4294967313 = 3 * 1431655771` is rejected. -/
theorem negative_forged_pocklington_witness_rejected :
    isPrimeWithWitness 4294967313
      (some (.pocklington 4294967313 3 95443718 45
        [(2, 1), (131, 1), (364289, 1)]
        [.smallPrime 2, .smallPrime 131, .smallPrime 364289])) = false := by
  decide

/-- Valid multi-witness Pocklington certificate for `193` using distinct bases (`a_2 = 5`, `a_3 = 2`;
    note `a = 2` fails for `q = 2` because `2^96 ≡ 1 (mod 193)`). -/
private def sampleMultiWitnessPocklington193 : PrimalityCert :=
  .pocklingtonMulti 193 192 1 [(2, 6, 5), (3, 1, 2)] [.smallPrime 2, .smallPrime 3]

/-- Positive kernel test: multi-witness Pocklington certificate passes `decide`. -/
theorem positive_multi_witness_pocklington_193 :
    checkPrimalityCert sampleMultiWitnessPocklington193 = true := by
  decide

/-- Positive kernel theorem: `193` is prime via Layer 1 `checkPrimalityCert_sound`. -/
theorem prime_193_via_multi_pocklington : Nat.Prime 193 :=
  NumberTheory.PrimalityCert.checkPrimalityCert_sound sampleMultiWitnessPocklington193
    positive_multi_witness_pocklington_193

/-- Valid multi-witness BLS (`F^3 > n - 1`, `r > f`) certificate for `211` using distinct bases
    (`a_2 = 2`, `a_5 = 3`). -/
private def sampleMultiWitnessBls211 : PrimalityCert :=
  .blsMulti 211 10 21 1 1 [(2, 1, 2), (5, 1, 3)] [.smallPrime 2, .smallPrime 5]

/-- Positive kernel test: multi-witness BLS certificate passes `decide`. -/
theorem positive_multi_witness_bls_211 :
    checkPrimalityCert sampleMultiWitnessBls211 = true := by
  decide

/-- Positive kernel theorem: `211` is prime via Layer 1 `checkPrimalityCert_sound`. -/
theorem prime_211_via_multi_bls : Nat.Prime 211 :=
  NumberTheory.PrimalityCert.checkPrimalityCert_sound sampleMultiWitnessBls211
    positive_multi_witness_bls_211

/-- Negative kernel test: forged multi-witness Pocklington certificate for composite `195` is rejected. -/
theorem negative_forged_multi_pocklington_rejected :
    checkPrimalityCert
      (.pocklingtonMulti 195 192 1 [(2, 6, 5), (3, 1, 2)] [.smallPrime 2, .smallPrime 3]) = false := by
  decide

/-- Negative kernel test: forged multi-witness BLS certificate for composite `213` is rejected. -/
theorem negative_forged_multi_bls_rejected :
    checkPrimalityCert
      (.blsMulti 213 10 21 1 1 [(2, 1, 2), (5, 1, 3)] [.smallPrime 2, .smallPrime 5]) = false := by
  decide

/-- Valid factorization witness for composite suffix root `z = 1155 = 3 * 5 * 7 * 11 > 1026`. -/
private def sampleFactorCert1155 : FactorCert :=
  { n := 1155
    factors := [(3, 1), (5, 1), (7, 1), (11, 1)]
    primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 7, .smallPrime 11] }

/-- Positive kernel test: `directCheck` with valid `FactorCert` verifies `z = 1155 > 1026`. -/
theorem positive_factorization_witness_1155_directCheck :
    checkLeaf (.directCheck (some sampleFactorCert1155))
      { exactVals := [], prefixProd := 1, sigmaPrefix := 1, fixedSuffix := some 1155 }
      2000000 = true := by
  decide

/-- Negative kernel test: large suffix `z = 1155 > 1026` without witness is rejected. -/
theorem negative_large_suffix_without_witness_rejected :
    checkLeaf (.directCheck none)
      { exactVals := [], prefixProd := 1, sigmaPrefix := 1, fixedSuffix := some 1155 }
      2000000 = false := by
  decide

/-- Negative kernel test: forged factorization witness (claiming `1155 = 1155^1` is prime) is rejected. -/
theorem negative_forged_factorization_witness_rejected :
    checkLeaf (.directCheck (some {
      n := 1155
      factors := [(1155, 1)]
      primeCerts := [.smallPrime 1155]
    }))
      { exactVals := [], prefixProd := 1, sigmaPrefix := 1, fixedSuffix := some 1155 }
      2000000 = false := by
  decide

/-- Multi-level adaptive sharded certificate for `N ≤ 100` where `shard_0000` (level 1)
    is an adaptive sub-skeleton referencing leaf shards `shard_0000_0` and `shard_0000_1` (level 0). -/
private def sampleAdaptiveSpecs100 : List ShardSpec :=
  [ { shardId := "shard_0000"
      file := "shards/shard_0000.json"
      sha256 := ""
      expectedCtx := BranchCtx.root.withExcluded 3
      level := 1 },
    { shardId := "shard_0000_0"
      file := "shards/shard_0000_0.json"
      sha256 := ""
      expectedCtx := (BranchCtx.root.withExcluded 3).withExcluded 5
      level := 0 },
    { shardId := "shard_0000_1"
      file := "shards/shard_0000_1.json"
      sha256 := ""
      expectedCtx := (BranchCtx.root.withExcluded 3).withHigher 5 1
      level := 0 },
    { shardId := "shard_0001"
      file := "shards/shard_0001.json"
      sha256 := ""
      expectedCtx := BranchCtx.root.withHigher 3 1
      level := 0 } ]

private def sampleAdaptiveMap100 : String → Option CertTree
  | "shard_0000" =>
    some (.splitPrimePower 5 1
      (.shardRef "shard_0000_0")
      (.leaf (.sieveMod8 5 1 31))
      (.shardRef "shard_0000_1"))
  | "shard_0000_0" => some (.leaf (.abundancyTailBound 1))
  | "shard_0000_1" => some (.leaf .targetBound)
  | "shard_0001" =>
    some (.splitPrimePower 3 2
      (.leaf .targetBound)
      (.leaf (.abundancyTailBound 0))
      (.leaf .targetBound))
  | _ => none

/-- Positive kernel test: multi-level adaptive sharded bundle passes `checkShardedCert`. -/
theorem positive_adaptive_multilevel_sharded100_passes :
    checkShardedCert sampleShardedSkeleton100 100 sampleAdaptiveSpecs100 sampleAdaptiveMap100 = true := by
  decide

/-- Positive kernel theorem derived from `checkShardedCert_sound` on the multi-level adaptive bundle. -/
theorem no_qpn_le_100_adaptive_sharded (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp) :
    ∀ N ≤ 100, ¬ IsQuasiperfect N :=
  checkShardedCert_sound_of_omega h_omega sampleShardedSkeleton100 100 sampleAdaptiveSpecs100 sampleAdaptiveMap100
    positive_adaptive_multilevel_sharded100_passes

/-- Negative kernel test: equal-level/cyclic shard reference (`child.level >= parent.level`) is rejected. -/
theorem negative_adaptive_cyclic_level_rejected :
    checkShardedCert sampleShardedSkeleton100 100
      [ { shardId := "shard_0000"
          file := "shards/shard_0000.json"
          sha256 := ""
          expectedCtx := BranchCtx.root.withExcluded 3
          level := 1 },
        { shardId := "shard_0001"
          file := "shards/shard_0001.json"
          sha256 := ""
          expectedCtx := BranchCtx.root.withHigher 3 1
          level := 0 } ]
      (fun id =>
        if id == "shard_0000" then some (.shardRef "shard_0000")
        else sampleAdaptiveMap100 id) = false := by
  decide


/-! ## Polymorphic `RefutationTree` and Per-Verifier Leaf Soundness Tests -/

/-- `RefutationTree` monolithic soundness test via `checkRefutationTree_sound`. -/
theorem refutationTree_schema_100_passes :
    checkRefutationTree checkLeaf sampleValidTree100 100 = true := by
  decide

theorem no_qpn_le_100_via_refutationTree (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp) :
    ∀ N ≤ 100, ¬ IsQuasiperfect N :=
  checkRefutationTree_sound checkLeaf (fun r ctx bound N => @checkLeaf_sound h_omega r ctx bound N)
    sampleValidTree100 100 refutationTree_schema_100_passes

/-- `RefutationTree` sharded soundness test via `checkShardedRefutationTree_sound`. -/
theorem refutationTree_sharded_100_passes :
    checkShardedRefutationTree checkLeaf sampleShardedSkeleton100 100
      sampleShardSpecs100 sampleShardMap100 = true := by
  decide

theorem no_qpn_le_100_sharded_via_refutationTree (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp) :
    ∀ N ≤ 100, ¬ IsQuasiperfect N :=
  checkShardedRefutationTree_sound checkLeaf (fun r ctx bound N => @checkLeaf_sound h_omega r ctx bound N)
    sampleShardedSkeleton100 100 sampleShardSpecs100 sampleShardMap100
    refutationTree_sharded_100_passes

/-- `FarkasCert` pure-kernel self-test via `checkFarkasCert`. -/
theorem leafPlugin_farkas_passes :
    UALBF.Certificate.FarkasLP.checkFarkasCert UALBF.Certificate.FarkasLP.div3Omega8Cert = true := by
  decide

/-- `LRAT` pure-kernel self-test via `checkLRAT`. -/
theorem leafPlugin_lrat_passes :
    UALBF.Certificate.LRATBridge.checkLRAT
      UALBF.Certificate.LRATBridge.coupledDemoCNF
      UALBF.Certificate.LRATBridge.coupledDemoProof = true := by
  decide

/-- `PrimeFloorEntry` table pure-kernel self-test via `checkFloorTable`. -/
theorem leafPlugin_primeFloorTable_passes :
    UALBF.QPN.ValuationOrder.checkFloorTable
      UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true := by
  decide

/-- `QuadFormNeg2Cert` pure-kernel self-test via `checkQuadFormNeg2Cert`. -/
theorem leafPlugin_quadFormNeg2_passes :
    UALBF.Certificate.QuadFormNeg2Cert.checkQuadFormNeg2Cert
      (.mod8Obstruction 15 403
        { n := 15, factors := [(3, 1), (5, 1)],
          primeCerts := [.smallPrime 3, .smallPrime 5] }
        13 (.smallPrime 13)) = true := by
  decide

/-- `Div15Omega20Check` positive pure-kernel self-test (lightweight overflow check). -/
theorem leafPlugin_div15Omega20_overflow_passes :
    UALBF.QPN.Div15Omega20.checkDiv15Omega20 (.quadNoRoot 10 25) = true := by
  decide

/-- `Div15Omega20Check` positive pure-kernel self-test (lightweight quadratic bracket check). -/
theorem leafPlugin_div15Omega20_quad_passes :
    UALBF.QPN.Div15Omega20.checkDiv15Omega20 (.quadNoRoot 10 19) = true := by
  decide

/-- `Div15Omega20Check` negative pure-kernel self-test (exact integer root `k + 1 = 2`). -/
theorem negative_leafPlugin_div15Omega20_root_rejected :
    UALBF.QPN.Div15Omega20.checkDiv15Omega20 (.quadNoRoot 6 7) = false := by
  decide

/-- `SigmaSmoothnessLeaf` positive pure-kernel self-test over `[17, 25)` for `[3, 5]`. -/
theorem leafPlugin_sigmaSmoothnessRange_small_passes :
    UALBF.QPN.SigmaSmoothness281.checkSigmaSmoothnessLeaf ⟨[3, 5], 17, 2⟩ = true := by
  decide

/-- `SigmaSmoothnessLeaf` positive pure-kernel self-test over `[17, 21)` for all `R281`. -/
theorem leafPlugin_sigmaSmoothnessRange_R281_passes :
    UALBF.QPN.SigmaSmoothness281.checkSigmaSmoothnessLeaf
      ⟨UALBF.QPN.SigmaSmoothness281.R281, 17, 1⟩ = true := by
  decide

/-- `SigmaSmoothnessLeaf` positive pure-kernel self-test for allowed exceptions `(7, 3)` and `(3, 5)`. -/
theorem leafPlugin_sigmaSmoothnessRange_exceptions_pass :
    (UALBF.QPN.SigmaSmoothness281.checkSigmaSmoothnessLeaf ⟨[3], 7, 0⟩ &&
     UALBF.QPN.SigmaSmoothness281.checkSigmaSmoothnessLeaf ⟨[5], 3, 0⟩) = true := by
  decide

/-- `SigmaSmoothnessLeaf` negative pure-kernel self-test: `p = 1, r = 3` has
    `σ(1^2) = 3` which is `DForR281 3`-smooth and not an allowed exception. -/
theorem negative_leafPlugin_sigmaSmoothnessRange_smooth_rejected :
    UALBF.QPN.SigmaSmoothness281.checkSigmaSmoothnessLeaf ⟨[3], 1, 0⟩ = false := by
  decide

/-- `Div15ConfigBCheck` positive pure-kernel self-test (`quadNoRoot` and `quarticNoRoot`). -/
theorem leafPlugin_div15ConfigB_quad_passes :
    UALBF.QPN.Div15ConfigB.checkDiv15ConfigB (.quadNoRoot 10 19) = true := by
  decide

/-- `Div15ConfigBCheck` negative pure-kernel self-test (`quadNoRoot` rejects exact integer root). -/
theorem negative_leafPlugin_div15ConfigB_quad_rejected :
    UALBF.QPN.Div15ConfigB.checkDiv15ConfigB (.quadNoRoot 6 7) = false := by
  decide

/-- `Div3Omega22Check` positive pure-kernel self-test (`quadNoRoot` bracket check). -/
theorem leafPlugin_div3Omega22_quad_passes :
    UALBF.QPN.Div3Omega22.checkDiv3Omega22 (.quadNoRoot 10 19) = true := by
  decide

/-- `Div3Omega22Check` negative pure-kernel self-test (`quadNoRoot` rejects exact integer root). -/
theorem negative_leafPlugin_div3Omega22_quad_rejected :
    UALBF.QPN.Div3Omega22.checkDiv3Omega22 (.quadNoRoot 6 7) = false := by
  decide

/-- `SigmaSmoothnessBHVLeaf` positive pure-kernel self-test (`bhvExpAllowed` accepts `v = 4` at `B = 281`). -/
theorem leafPlugin_sigmaSmoothnessBHV_exp_passes :
    UALBF.QPN.SigmaSmoothnessBHV.checkSigmaSmoothnessBHVLeaf (.bhvExpAllowed 281 4) = true := by
  decide

/-- `SigmaSmoothnessBHVLeaf` negative pure-kernel self-test (`bhvExpAllowed` rejects `v = 46 ≡ 2 mod 4` at `B = 281`). -/
theorem negative_leafPlugin_sigmaSmoothnessBHV_exp_rejected :
    UALBF.QPN.SigmaSmoothnessBHV.checkSigmaSmoothnessBHVLeaf (.bhvExpAllowed 281 46) = false := by
  decide

end UALBF.Certificate.SoundnessTests
