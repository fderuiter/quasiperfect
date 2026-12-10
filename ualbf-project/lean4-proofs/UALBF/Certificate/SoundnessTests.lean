import UALBF.Certificate.Soundness

/-!
# UALBF Proof-Tree Certificate Kernel Self-Tests

Positive and negative pure-kernel `decide` regression tests covering monolithic
certificates, sharded certificates, and all certificate leaf rules. Kept outside
`UALBF.lean` and `Bound10Cert.lean`'s import path so test updates do not trigger
recompilation of `Bound10Cert` or alter `Soundness.lean`'s manifest checksum.
-/

namespace UALBF.Certificate.SoundnessTests

open UALBF UALBF.Certificate UALBF.Certificate.Soundness

/-! ## Kernel Self-Tests (Positive & Negative) -/

/-- Positive kernel check: `N ≤ 100` ruled out by prime-power splits and `abundancyTailBound`. -/
private def sampleValidTree100 : CertTree :=
  .splitPrimePower 3 1
    (.splitPrimePower 5 1
      (.leaf (.abundancyTailBound 1))
      (.leaf (.sieveMod8 5 1 31))
      (.leaf .targetBound))
    (.leaf (.abundancyTailBound 0))
    (.splitPrimePower 3 2
      (.leaf .targetBound)
      (.leaf (.abundancyTailBound 0))
      (.leaf .targetBound))

theorem sampleValidTree100_passes : checkCert sampleValidTree100 100 = true := by
  decide

theorem no_qpn_le_100 : ∀ N ≤ 100, ¬ IsQuasiperfect N :=
  checkCert_sound sampleValidTree100 100 sampleValidTree100_passes

/-- Positive kernel check: `N ≤ 1000` ruled out using `splitMinPrime` and `abundancyTailBound`. -/
private def sampleSplitMinPrimeTree1000 : CertTree :=
  .splitMinPrime 5
    (.leaf .directCheck)
    [ (3, .splitPrimePower 3 1
        (.leaf .targetBound)
        (.leaf (.abundancyTailBound 1))
        (.splitPrimePower 3 2
          (.leaf .targetBound)
          (.leaf (.abundancyTailBound 0))
          (.splitPrimePower 3 3
            (.leaf .targetBound)
            (.leaf (.abundancyTailBound 0))
            (.leaf .targetBound)))),
      (5, .splitPrimePower 5 1
        (.leaf .targetBound)
        (.leaf (.sieveMod8 5 1 31))
        (.splitPrimePower 5 2
          (.leaf .targetBound)
          (.leaf (.sieveMod8 5 2 71))
          (.leaf .targetBound))) ]
    (.leaf (.abundancyTailBound 1))

theorem sampleSplitMinPrimeTree1000_passes :
    checkCert sampleSplitMinPrimeTree1000 1000 = true := by
  decide

theorem no_qpn_le_1000 : ∀ N ≤ 1000, ¬ IsQuasiperfect N :=
  checkCert_sound sampleSplitMinPrimeTree1000 1000 sampleSplitMinPrimeTree1000_passes

/-- Positive kernel check: `singlePrimeQuadratic` reduces directly via `decide` using pure `natSqrt`. -/
theorem sampleSinglePrimeQuadratic_passes :
    checkNode (.leaf .singlePrimeQuadratic) (BranchCtx.root.withExact 3 1) 100 = true := by
  decide

/-- Positive kernel check: `lastPrimeDiscriminant` reduces directly via `decide`. -/
theorem sampleLastPrimeDiscriminant_passes :
    checkNode (.leaf .lastPrimeDiscriminant) (BranchCtx.root.withExact 3 1) 100 = true := by
  decide

/-- Negative kernel check: `lastPrimeDiscriminant` rejects when `prefixProd * m^4 ≤ bound`. -/
theorem negative_lastPrimeDiscriminant_rejected :
    checkCert (.leaf .lastPrimeDiscriminant) 100 = false := by
  decide

/-- Positive kernel check: `abundancyOverflow` accepts strict overflow `σ(N_L) > 2 N_L + 1`. -/
theorem sampleAbundancyOverflow_strict_passes :
    checkLeaf .abundancyOverflow { prefixProd := 10, sigmaPrefix := 22 } 1000 = true := by
  decide

/-- Positive kernel check: `abundancyOverflow` accepts `σ(N_L) > 2 N_L` when `higherDivs` is non-empty. -/
theorem sampleAbundancyOverflow_higher_passes :
    checkLeaf .abundancyOverflow
      { prefixProd := 10, sigmaPrefix := 21, higherDivs := [(7, 2)] } 1000 = true := by
  decide

/-- Negative kernel check: `abundancyOverflow` rejects `σ(N_L) = 2 N_L + 1` when `higherDivs` is empty. -/
theorem negative_abundancyOverflow_empty_higher_rejected :
    checkLeaf .abundancyOverflow { prefixProd := 10, sigmaPrefix := 21 } 1000 = false := by
  decide

/-- Positive kernel check: `abundancyStarvation` accepts a starved branch. -/
theorem sampleAbundancyStarvation_passes :
    checkLeaf (.abundancyStarvation 0) (BranchCtx.root.withExact 3 1) 100 = true := by
  decide

/-- Negative kernel check: `abundancyStarvation` rejects insufficient `kMax`. -/
theorem negative_abundancyStarvation_rejected :
    checkCert (.leaf (.abundancyStarvation 0)) 100 = false := by
  decide

/-- Positive kernel check: `prefixSigmaCoprime` accepts common divisor `d = 7` of `N_L` and `σ(N_L)`. -/
theorem samplePrefixSigmaCoprime_passes :
    checkLeaf (.prefixSigmaCoprime 7) { prefixProd := 49, sigmaPrefix := 56 } 1000 = true := by
  decide

/-- Negative kernel check: `prefixSigmaCoprime` rejects `d = 1` and non-divisors. -/
theorem negative_prefixSigmaCoprime_d1_rejected :
    checkLeaf (.prefixSigmaCoprime 1) { prefixProd := 49, sigmaPrefix := 56 } 1000 = false := by
  decide

theorem negative_prefixSigmaCoprime_nondivisor_rejected :
    checkLeaf (.prefixSigmaCoprime 3) { prefixProd := 49, sigmaPrefix := 56 } 1000 = false := by
  decide

/-- Positive kernel check: `branchNextPrime` rules out `N ≤ 1000` via `decide`. -/
private def sampleBranchNextPrimeTree1000 : CertTree :=
  .branchNextPrime 5
    (.leaf .directCheck)
    [ (3, .splitPrimePower 3 1
        (.leaf .targetBound)
        (.leaf (.abundancyStarvation 1))
        (.splitPrimePower 3 2
          (.leaf .targetBound)
          (.leaf (.abundancyStarvation 0))
          (.splitPrimePower 3 3
            (.leaf .targetBound)
            (.leaf (.abundancyStarvation 0))
            (.leaf .targetBound)))),
      (5, .splitPrimePower 5 1
        (.leaf .targetBound)
        (.leaf (.sieveMod8 5 1 31))
        (.splitPrimePower 5 2
          (.leaf .targetBound)
          (.leaf (.sieveMod8 5 2 71))
          (.leaf .targetBound))) ]
    (.leaf (.abundancyStarvation 1))

theorem sampleBranchNextPrimeTree1000_passes :
    checkCert sampleBranchNextPrimeTree1000 1000 = true := by
  decide

/-- Negative kernel check: `branchNextPrime` rejects missing prime `5` in `[3, 5]`. -/
theorem negative_branchNextPrime_missing_prime_rejected :
    checkCert (.branchNextPrime 5
      (.leaf .directCheck)
      [ (3, .leaf .targetBound) ]
      (.leaf (.abundancyStarvation 1))) 1000 = false := by
  decide

/-- Negative test: `abundancyTailBound` with insufficient `kMax` is rejected. -/
theorem negative_abundancy_tail_insufficient_kmax_rejected :
    checkCert (.leaf (.abundancyTailBound 0)) 100 = false := by
  decide

/-- Negative test: `singlePrimeQuadratic` when `prefixProd * m^4 ≤ bound` is rejected. -/
theorem negative_single_prime_quadratic_too_large_bound_rejected :
    checkCert (.leaf .singlePrimeQuadratic) 100 = false := by
  decide

/-- Negative test: deleting a required suffix child branch causes rejection. -/
theorem negative_missing_child_rejected :
    checkCert (.splitBipartition 10 []) 100 = false := by
  decide

/-- Negative test: altering a prime witness (31 -> 29, which does not divide σ(25)=31) causes rejection. -/
theorem negative_altered_witness_rejected :
    checkCert (.splitPrimePower 5 1
      (.leaf .targetBound)
      (.leaf (.sieveMod8 5 1 29))
      (.leaf .targetBound)) 100 = false := by
  decide

/-- Negative test: emitting `cdg_forced_cascade` causes rejection. -/
theorem negative_cdg_forced_cascade_rejected :
    checkCert (.leaf (.unsound "cdg_forced_cascade")) 100 = false := by
  decide

/-- Negative test: emitting unverified `ruleB_pruning` causes rejection. -/
theorem negative_ruleB_pruning_rejected :
    checkCert (.leaf (.unsound "ruleB_pruning")) 100 = false := by
  decide

/-- Positive kernel test exercising `mod8ExpBound`, `coprime3Omega8`, and `div3Omega7`. -/
private def sampleNewRulesTree100 : CertTree :=
  .splitPrimePower 3 1
    (.leaf (.coprime3Omega8 10 [5, 7]))
    (.leaf (.mod8ExpBound 3 1))
    (.leaf (.div3Omega7 10 [3, 5, 7]))

theorem sampleNewRulesTree100_passes : checkCert sampleNewRulesTree100 100 = true := by
  decide

/-- Positive kernel test exercising `eulerCeiling` on `{3, 5, 7, 11}` (`3/2*5/4*7/6*11/10 = 77/32 = 2.40625 >= 20522/10000`). -/
theorem sampleEulerCeiling_passes :
    checkLeaf .eulerCeiling
      { exactVals := [(3, 2), (5, 3), (7, 2), (11, 2)] } 1000000000000 = true := by
  decide

/-- Negative kernel test: `eulerCeiling` rejects `{3, 5}` (`3/2 * 5/4 = 15/8 = 1.875 < 2.0522`). -/
theorem negative_eulerCeiling_rejected :
    checkLeaf .eulerCeiling
      { exactVals := [(3, 2), (5, 3)] } 1000000000000 = false := by
  decide

/-- Negative kernel test: `mod8ExpBound` rejects valid exponent `e = 2` (`2e = 4`) for `p = 3`. -/
theorem negative_mod8ExpBound_rejected :
    checkLeaf (.mod8ExpBound 3 2) { exactVals := [(3, 2)] } 1000 = false := by
  decide

/-- Positive kernel test: `mod8ExpBound` accepts invalid exponent `e = 2` (`2e = 4`) for `p = 17 ≡ 1 (mod 8)`. -/
theorem positive_mod8ExpBound_p17_e2_accepted :
    checkLeaf (.mod8ExpBound 17 2) { exactVals := [(17, 2)] } 1000 = true := by
  decide

/-- Positive kernel test: `mod8ExpBound` accepts invalid exponent `e = 3` (`2e = 6`) for `p = 17 ≡ 1 (mod 8)`. -/
theorem positive_mod8ExpBound_p17_e3_accepted :
    checkLeaf (.mod8ExpBound 17 3) { exactVals := [(17, 3)] } 1000 = true := by
  decide

/-- Negative kernel test: `mod8ExpBound` rejects valid exponent `e = 1` (`2e = 2`) for `p = 17 ≡ 1 (mod 8)`. -/
theorem negative_mod8ExpBound_p17_e1_rejected :
    checkLeaf (.mod8ExpBound 17 1) { exactVals := [(17, 1)] } 1000 = false := by
  decide

/-- Negative kernel test: `mod8ExpBound` rejects valid exponent `e = 4` (`2e = 8`) for `p = 17 ≡ 1 (mod 8)`. -/
theorem negative_mod8ExpBound_p17_e4_rejected :
    checkLeaf (.mod8ExpBound 17 4) { exactVals := [(17, 4)] } 1000 = false := by
  decide

/-! ## Sharded Certificate Kernel Self-Tests (Positive & Negative) -/

private def sampleShardedSkeleton100 : CertTree :=
  .splitPrimePower 3 1
    (.shardRef "shard_0000")
    (.leaf (.abundancyTailBound 0))
    (.shardRef "shard_0001")

private def sampleShardSpecs100 : List ShardSpec :=
  [ { shardId := "shard_0000"
      file := "shards/shard_0000.json"
      sha256 := ""
      expectedCtx := BranchCtx.root.withExcluded 3 },
    { shardId := "shard_0001"
      file := "shards/shard_0001.json"
      sha256 := ""
      expectedCtx := BranchCtx.root.withHigher 3 1 } ]

private def sampleShardMap100 : String → Option CertTree
  | "shard_0000" =>
    some (.splitPrimePower 5 1
      (.leaf (.abundancyTailBound 1))
      (.leaf (.sieveMod8 5 1 31))
      (.leaf .targetBound))
  | "shard_0001" =>
    some (.splitPrimePower 3 2
      (.leaf .targetBound)
      (.leaf (.abundancyTailBound 0))
      (.leaf .targetBound))
  | _ => none

/-- Positive kernel check: sharded certificate for `N ≤ 100` passes `checkShardedCert`. -/
theorem sampleSharded100_passes :
    checkShardedCert sampleShardedSkeleton100 100 sampleShardSpecs100 sampleShardMap100 = true := by
  decide

/-- Positive kernel theorem derived directly from `checkShardedCert_sound`. -/
theorem no_qpn_le_100_sharded : ∀ N ≤ 100, ¬ IsQuasiperfect N :=
  checkShardedCert_sound sampleShardedSkeleton100 100 sampleShardSpecs100 sampleShardMap100
    sampleSharded100_passes

/-- Negative test: monolithic `checkCert` unconditionally rejects `.shardRef`. -/
theorem negative_monolithic_shardRef_rejected :
    checkCert sampleShardedSkeleton100 100 = false := by
  decide

/-- Negative test: missing shard in shard map is rejected by `checkShardedCert`. -/
theorem negative_sharded_missing_shard_rejected :
    checkShardedCert sampleShardedSkeleton100 100 sampleShardSpecs100
      (fun id => if id == "shard_0000" then sampleShardMap100 id else none) = false := by
  decide

/-- Negative test: mismatched `expectedCtx` in shard spec is rejected. -/
theorem negative_sharded_ctx_mismatch_rejected :
    checkShardedCert sampleShardedSkeleton100 100
      [ { shardId := "shard_0000"
          file := "shards/shard_0000.json"
          sha256 := ""
          expectedCtx := BranchCtx.root },
        { shardId := "shard_0001"
          file := "shards/shard_0001.json"
          sha256 := ""
          expectedCtx := BranchCtx.root.withHigher 3 1 } ]
      sampleShardMap100 = false := by
  decide

/-- Negative test: unsound leaf inside a shard is rejected by `checkShardedCert`. -/
theorem negative_sharded_unsound_leaf_rejected :
    checkShardedCert sampleShardedSkeleton100 100 sampleShardSpecs100
      (fun id =>
        if id == "shard_0000" then some (.leaf (.unsound "cdg_forced_cascade"))
        else sampleShardMap100 id) = false := by
  decide

/-- Positive kernel test: `findShardSpecSorted` locates entries in `O(log S)` and returns `none` when absent,
    and `checkShardedCert` succeeds even when `specs` is supplied in unsorted order. -/
theorem positive_findShardSpecSorted_binary_search :
    (findShardSpecSorted (sortShardSpecs sampleShardSpecs100.reverse) "shard_0000").isSome = true ∧
    (findShardSpecSorted (sortShardSpecs sampleShardSpecs100.reverse) "shard_0001").isSome = true ∧
    (findShardSpecSorted (sortShardSpecs sampleShardSpecs100.reverse) "shard_9999").isNone = true ∧
    checkShardedCert sampleShardedSkeleton100 100 sampleShardSpecs100.reverse sampleShardMap100 = true := by
  decide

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



end UALBF.Certificate.SoundnessTests
