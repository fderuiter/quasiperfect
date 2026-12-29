import Quasiperfect.Kernel.Soundness
import QuasiperfectCerts.PrasadSunithaCert
import QuasiperfectCerts.Bound10CertShard0
import QuasiperfectCerts.Bound10CertShard1
import QuasiperfectCerts.Bound10CertShard2
/-! Auto-generated pure-kernel sharded certificate assembly for `N ≤ 10000000000`.
    Verified strictly by Lean 4 kernel `decide` (zero `native_decide`, zero `sorry`). -/

namespace UALBF.Certificate.Bound10Cert

open UALBF.Certificate
open UALBF.Certificate.Soundness

def skeleton : CertTree :=
  (.splitMinPrime 3
    (.leaf .touchardMod24)
    [
      (3,
        (.splitPrimePower 3 1
          (.leaf .targetBound)
          (.leaf (.mod8ExpBound 3 1))
          (.splitPrimePower 3 2
            (.leaf .targetBound)
            (.splitMinPrime 9
              (.leaf .suffixCongruence)
              [
                (5,
                  (.shardRef "shard_000000")),
                (7,
                  (.shardRef "shard_000001"))
              ]
              (.leaf (.abundancyTailBound 3)))
            (.splitPrimePower 3 3
              (.leaf .targetBound)
              (.leaf (.mod8ExpBound 3 3))
              (.shardRef "shard_000002")))))
    ]
    (.leaf (.abundancyTailBound 5)))

def shardSpecs : List ShardSpec :=
  [ { shardId := "shard_000000"
      file := "Bound10CertShard0.lean"
      sha256 := ""
      expectedCtx := UALBF.Certificate.Bound10CertShard0.shardCtx },
    { shardId := "shard_000001"
      file := "Bound10CertShard1.lean"
      sha256 := ""
      expectedCtx := UALBF.Certificate.Bound10CertShard1.shardCtx },
    { shardId := "shard_000002"
      file := "Bound10CertShard2.lean"
      sha256 := ""
      expectedCtx := UALBF.Certificate.Bound10CertShard2.shardCtx } ]

def shardMap : String → Option CertTree
  | "shard_000000" => some UALBF.Certificate.Bound10CertShard0.shardTree
  | "shard_000001" => some UALBF.Certificate.Bound10CertShard1.shardTree
  | "shard_000002" => some UALBF.Certificate.Bound10CertShard2.shardTree
  | _ => none

theorem skeleton_ok :
    checkSkeletonNode skeleton BranchCtx.root 10000000000 shardSpecs = true := by
  decide

theorem sharded_ok :
    checkShardedCert skeleton 10000000000 shardSpecs shardMap = true := by
  unfold checkShardedCert checkShardedRefutationTree
  dsimp only
  rw [show checkRefutationSkeletonSorted checkLeaf skeleton BranchCtx.root 10000000000
      (sortShardSpecs shardSpecs) = true from skeleton_ok]
  simp only [shardSpecs, shardMap, List.all_cons, List.all_nil, Bool.true_and, Bool.and_true,
    Nat.beq_refl, cond_true]
  change checkShardTree UALBF.Certificate.Bound10CertShard0.shardTree
      UALBF.Certificate.Bound10CertShard0.shardCtx 10000000000 &&
    (checkShardTree UALBF.Certificate.Bound10CertShard1.shardTree
      UALBF.Certificate.Bound10CertShard1.shardCtx 10000000000 &&
     checkShardTree UALBF.Certificate.Bound10CertShard2.shardTree
      UALBF.Certificate.Bound10CertShard2.shardCtx 10000000000) = true
  rw [UALBF.Certificate.Bound10CertShard0.shard_ok,
    UALBF.Certificate.Bound10CertShard1.shard_ok,
    UALBF.Certificate.Bound10CertShard2.shard_ok]
  rfl

/-- Pure-kernel machine-checked lower bound: no quasiperfect number `N ≤ 10^10` exists. -/
theorem no_qpn_le_10_10 : ∀ N ≤ 10 ^ 10, ¬ IsQuasiperfect N :=
  checkShardedCert_sound skeleton 10000000000 shardSpecs shardMap sharded_ok

/-- Pure-kernel machine-checked lower bound: no quasiperfect number `N < 10^10` exists. -/
theorem no_qpn_lt_10_10 : ∀ N < 10 ^ 10, ¬ IsQuasiperfect N :=
  fun N hN => no_qpn_le_10_10 N (Nat.le_of_lt hN)

end UALBF.Certificate.Bound10Cert
