import UALBF.Certificate.Core

/-! Auto-generated pure-kernel certificate shard `shard_000000` for `N ≤ 10000000000`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `decide`. -/

namespace UALBF.Certificate.Bound10CertShard0

open UALBF.Certificate

def shardCtx : BranchCtx :=
  { exactVals := [(3, 2)]
    prefixProd := 81
    sigmaPrefix := 121
    excluded := []
    higherDivs := []
    minPrime := 5
    fixedSuffix := none }

def shardTree : CertTree :=
  (.splitMinPrime 7
    (.leaf .suffixCongruence)
    [
      (5,
        (.splitPrimePower 5 1
          (.leaf .targetBound)
          (.leaf (.mod8ExpBound 5 1))
          (.splitPrimePower 5 2
            (.leaf .targetBound)
            (.leaf (.mod8ExpBound 5 2))
            (.splitPrimePower 5 3
              (.leaf .targetBound)
              (.leaf (.twoPrimeTerminal 10 9))
              (.splitPrimePower 5 4
                (.leaf .targetBound)
                (.leaf (.sieveMod8 5 4 31))
                (.leaf (.abundancyTailBound [] 7))))))),
      (7,
        (.splitPrimePower 7 1
          (.leaf .targetBound)
          (.leaf (.sieveMod3 7 1))
          (.splitPrimePower 7 2
            (.leaf .targetBound)
            (.leaf (.twoPrimeTerminal 9 15))
            (.leaf (.abundancyTailBound [11] 12)))))
    ]
    (.leaf (.abundancyTailBound [11, 13, 17] 18)))

theorem shard_ok : checkShardTree shardTree shardCtx 10000000000 = true := by
  decide

end UALBF.Certificate.Bound10CertShard0
