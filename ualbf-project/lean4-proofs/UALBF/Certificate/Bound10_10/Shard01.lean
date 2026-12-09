import UALBF.Certificate.Core

/-!
# Auto-generated Pure-Kernel Certificate Shard `Shard01` (`shard_000001`)

Imports ONLY `UALBF.Certificate.Core` (zero Mathlib) and discharges this
subtree directly inside the Lean 4 kernel via `decide`.
-/

namespace UALBF.Certificate.Bound10_10.Shard01

open UALBF.Certificate

def shardCtx : BranchCtx :=
  { exactVals := [], prefixProd := 1, sigmaPrefix := 1, excluded := [], higherDivs := [(3, 6)], minPrime := 5, fixedSuffix := none }

def shardTree : CertTree :=
  (.splitPrimePower 3 3
    (.leaf .targetBound)
    (.leaf (.mod8ExpBound 3 3))
    (.splitPrimePower 3 4
      (.leaf .targetBound)
      (.leaf (.sieveMod8 3 4 13))
      (.splitPrimePower 3 5
        (.leaf .targetBound)
        (.leaf (.mod8ExpBound 3 5))
        (.splitPrimePower 3 6
          (.leaf .targetBound)
          (.branchNextPrime 5
            (.leaf .suffixCongruence)
            [
              (5, (.splitPrimePower 5 1
                (.leaf .targetBound)
                (.leaf (.lastPrimeDiscriminant 28187684))
                (.leaf (.abundancyStarvation 0))))
            ]
            (.leaf (.abundancyStarvation 2)))
          (.splitPrimePower 3 7
            (.leaf .targetBound)
            (.leaf (.mod8ExpBound 3 7))
            (.leaf (.abundancyStarvation 1)))))))

theorem shard_ok : checkShardTree shardTree shardCtx (10 ^ 10) = true := by
  decide

end UALBF.Certificate.Bound10_10.Shard01
