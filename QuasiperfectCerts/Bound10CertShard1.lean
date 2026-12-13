import Quasiperfect.Kernel.Core
/-! Auto-generated pure-kernel certificate shard `shard_000001` for `N ≤ 10000000000`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `decide`. -/

namespace UALBF.Certificate.Bound10CertShard1

open UALBF.Certificate

def shardCtx : BranchCtx :=
  { exactVals := [(3, 2)]
    prefixProd := 81
    sigmaPrefix := 121
    excluded := []
    higherDivs := [(7, 2)]
    minPrime := 9
    fixedSuffix := none }

def shardTree : CertTree :=
  (.splitPrimePower 7 1
    (.leaf .targetBound)
    (.leaf (.sieveMod3 7 1))
    (.splitPrimePower 7 2
      (.leaf .targetBound)
      (.leaf (.twoPrimeTerminal 15))
      (.leaf (.abundancyTailBound 1))))

theorem shard_ok : checkShardTree shardTree shardCtx 10000000000 = true := by
  decide

end UALBF.Certificate.Bound10CertShard1
