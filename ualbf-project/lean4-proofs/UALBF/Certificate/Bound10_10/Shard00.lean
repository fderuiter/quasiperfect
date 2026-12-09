import UALBF.Certificate.Core

/-!
# Auto-generated Pure-Kernel Certificate Shard `Shard00` (`shard_000000`)

Imports ONLY `UALBF.Certificate.Core` (zero Mathlib) and discharges this
subtree directly inside the Lean 4 kernel via `decide`.
-/

namespace UALBF.Certificate.Bound10_10.Shard00

open UALBF.Certificate

def shardCtx : BranchCtx :=
  { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121, excluded := [], higherDivs := [], minPrime := 5, fixedSuffix := none }

def shardTree : CertTree :=
  (.branchNextPrime 9
    (.leaf .suffixCongruence)
    [
      (5, (.splitPrimePower 5 1
        (.leaf .targetBound)
        (.leaf (.mod8ExpBound 5 1))
        (.splitPrimePower 5 2
          (.leaf .targetBound)
          (.leaf (.mod8ExpBound 5 2))
          (.splitPrimePower 5 3
            (.leaf .targetBound)
            (.leaf (.twoPrimeTerminal 9))
            (.splitPrimePower 5 4
              (.leaf .targetBound)
              (.leaf (.lastPrimeDiscriminant 66955828))
              (.leaf (.abundancyStarvation 0))))))),
      (7, (.splitPrimePower 7 1
        (.leaf .targetBound)
        (.leaf (.prefixSigmaCoprime 3))
        (.splitPrimePower 7 2
          (.leaf .targetBound)
          (.leaf (.twoPrimeTerminal (14 + 1)))
          (.leaf (.abundancyStarvation 1)))))
    ]
    (.leaf (.abundancyStarvation 3)))

theorem shard_ok : checkShardTree shardTree shardCtx (10 ^ 10) = true := by
  decide

end UALBF.Certificate.Bound10_10.Shard00
