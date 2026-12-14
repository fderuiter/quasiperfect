import Quasiperfect.Kernel.Soundness.Context
import Quasiperfect.Kernel.Soundness.LeafModular
import Quasiperfect.Kernel.Soundness.LeafAbundancy
import Quasiperfect.Kernel.Soundness.Leaves
import Quasiperfect.Kernel.Soundness.Tree
/-!
# UALBF Proof-Tree Certificate Soundness (Public Facade)

Thin public facade re-exporting the global certificate soundness theorems from
the modular `UALBF.Certificate.Soundness.*` submodules:
- `UALBF.Certificate.Soundness.Context`: Pure-Init normalization, arithmetic helpers, and `CtxHolds`
- `UALBF.Certificate.Soundness.LeafModular`: Modular and local leaf refutation rules
- `UALBF.Certificate.Soundness.LeafAbundancy`: Abundancy, structural, and terminal leaf refutation rules
- `UALBF.Certificate.Soundness.Leaves`: Concise `checkLeaf_sound` dispatcher
- `UALBF.Certificate.Soundness.Tree`: Unified tree-traversal and sharded compositional soundness

Zero new axioms and zero `sorry`s are introduced.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate

/--
  Global Soundness Theorem for the UALBF Proof-Tree Certificate Checker.
  If `checkCert tree bound = true`, then no quasiperfect number `N ≤ bound` exists.
-/
@[ualbf_core_theorem]
theorem checkCert_sound (tree : CertTree) (bound : Nat)
    (h : checkCert tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  Tree.checkCert_sound tree bound h

/--
  Global Compositional Soundness Theorem for Sharded Proof-Tree Certificate Bundles
  (covering witness-checked primality/divisor-sum evaluation and multi-level adaptive skeletons).
  If `checkShardedCert root bound specs shards = true`, then no quasiperfect
  number `N ≤ bound` exists.
-/
@[ualbf_core_theorem]
theorem checkShardedCert_sound (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (h : checkShardedCert root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  Tree.checkShardedCert_sound root bound specs shards h

/--
  Global Compositional Soundness Theorem for Streaming Sharded Proof-Tree Bundles.
  If the skeleton passes `checkSkeletonNode` and every shard's event stream passes
  `UALBF.Certificate.StreamChecker.runStreamCheck`, then no quasiperfect number
  `N ≤ bound` exists.
-/
@[ualbf_core_theorem]
theorem checkShardedStreamCert_sound (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shardEvents : String → Option (List StreamChecker.ShardEvent))
    (hskel : checkSkeletonNode root BranchCtx.root bound specs = true)
    (hstreams : ∀ spec ∈ specs,
      ∃ evs, shardEvents spec.shardId = some evs ∧
        StreamChecker.runStreamCheck spec.expectedCtx bound (sortShardSpecs specs) spec.level evs = .ok ()) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  Tree.checkShardedStreamCert_sound root bound specs shardEvents hskel hstreams

end UALBF.Certificate.Soundness
