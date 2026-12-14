import Quasiperfect.Kernel.Core
/-! Auto-generated pure-kernel certificate shard `shard_000002` for `N ≤ 10000000000`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `decide`. -/

namespace UALBF.Certificate.Bound10CertShard2

open UALBF.Certificate

def shardCtx : BranchCtx :=
  { exactVals := []
    prefixProd := 1
    sigmaPrefix := 1
    excluded := []
    higherDivs := [(3, 8)]
    minPrime := 5
    fixedSuffix := none }

def shardTree : CertTree :=
  (.splitPrimePower 3 4
    (.leaf .targetBound)
    (.leaf (.sieveMod8 3 4 13))
    (.splitPrimePower 3 5
      (.leaf .targetBound)
      (.leaf (.mod8ExpBound 3 5))
      (.splitPrimePower 3 6
        (.leaf .targetBound)
        (.splitMinPrime 5
          (.leaf .suffixCongruence)
          [
            (5,
              (.splitPrimePower 5 1
                (.leaf .targetBound)
                (.leaf (.mod8ExpBound 5 1))
                (.leaf (.abundancyTailBound 0))))
          ]
          (.leaf (.abundancyTailBound 2)))
        (.splitPrimePower 3 7
          (.leaf .targetBound)
          (.leaf (.mod8ExpBound 3 7))
          (.leaf (.abundancyTailBound 1))))))

theorem shard_ok : checkShardTree shardTree shardCtx 10000000000 = true := by
  decide

end UALBF.Certificate.Bound10CertShard2
