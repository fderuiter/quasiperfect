import UALBF.Certificate.Soundness
import UALBF.Certificate.Bound10_10.Shard00
import UALBF.Certificate.Bound10_10.Shard01

/-!
# Auto-generated Pure-Kernel Sharded Certificate Assembly (`UALBF.Certificate.Bound10_10`)

Combines independently verified pure-kernel shard theorems with the root
skeleton via `UALBF.Certificate.Soundness.checkShardedCert_sound`.
-/

namespace UALBF.Certificate.Bound10_10

open UALBF.Certificate
open UALBF.Certificate.Soundness

private def skeletonTree : CertTree :=
  (.branchNextPrime 3
    (.leaf .touchardMod24)
    [
      (3, (.splitPrimePower 3 1
        (.leaf .targetBound)
        (.leaf (.mod8ExpBound 3 1))
        (.splitPrimePower 3 2
          (.leaf .targetBound)
          (.shardRef "shard_000000")
          (.shardRef "shard_000001"))))
    ]
    (.leaf (.abundancyStarvation 5)))

private def shardSpecs : List ShardSpec :=
  [
    { shardId := "shard_000000", file := "Shard00.lean", sha256 := "", expectedCtx := Shard00.shardCtx },
    { shardId := "shard_000001", file := "Shard01.lean", sha256 := "", expectedCtx := Shard01.shardCtx }
  ]

private def shardMap : String → Option CertTree
  | "shard_000000" => some Shard00.shardTree
  | "shard_000001" => some Shard01.shardTree
  | _ => none

private theorem skeleton_ok : checkSkeletonNode skeletonTree BranchCtx.root (10 ^ 10) shardSpecs = true := by
  decide

private theorem sharded_cert_ok : checkShardedCert skeletonTree (10 ^ 10) shardSpecs shardMap = true := by
  unfold checkShardedCert
  rw [skeleton_ok]
  simp only [shardSpecs, shardMap, List.all_cons, List.all_nil, Bool.and_true,
    Shard00.shard_ok, Shard01.shard_ok]

/-- Pure-kernel theorem: no quasiperfect number `N ≤ (10 ^ 10)` exists. -/
theorem no_qpn_le_bound : ∀ N ≤ (10 ^ 10), ¬ IsQuasiperfect N :=
  checkShardedCert_sound skeletonTree (10 ^ 10) shardSpecs shardMap sharded_cert_ok

/-- Pure-kernel theorem: no quasiperfect number `N < (10 ^ 10)` exists. -/
theorem no_qpn_lt_bound : ∀ N < (10 ^ 10), ¬ IsQuasiperfect N :=
  fun N hN => no_qpn_le_bound N (Nat.le_of_lt hN)

/-- Named pure-kernel theorem for `N ≤ 10^10`. -/
theorem no_qpn_le_10_10 : ∀ N ≤ 10 ^ 10, ¬ IsQuasiperfect N :=
  no_qpn_le_bound

/-- Named pure-kernel theorem for `N < 10^10`. -/
theorem no_qpn_lt_10_10 : ∀ N < 10 ^ 10, ¬ IsQuasiperfect N :=
  no_qpn_lt_bound

end UALBF.Certificate.Bound10_10
