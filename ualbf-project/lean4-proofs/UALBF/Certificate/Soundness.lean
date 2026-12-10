import UALBF.Certificate.Soundness.Context
import UALBF.Certificate.Soundness.LeafModular
import UALBF.Certificate.Soundness.LeafAbundancy
import UALBF.Certificate.Soundness.Leaves
import UALBF.Certificate.Soundness.Tree

/-!
# UALBF Proof-Tree Certificate Soundness

Thin public facade re-exporting the global monolithic and sharded proof-tree
certificate soundness theorems:
- `UALBF.Certificate.Soundness.checkCert_sound`
- `UALBF.Certificate.Soundness.checkShardedCert_sound`

Implementation is modularized across `UALBF/Certificate/Soundness/`:
- `Context.lean`: Pure-Init normalization, arithmetic helper soundness, and `CtxHolds`
- `LeafModular.lean`: modular, sieve, valuation, congruence, and direct-check leaf lemmas
- `LeafAbundancy.lean`: abundancy, component-bound, and 1-to-2-prime terminal leaf lemmas
- `Leaves.lean`: `checkLeaf_sound` dispatcher over all 23 `LeafReason` constructors
- `Tree.lean`: unified tree-induction proof `checkSkeletonNode_sound_of` and corollaries

Zero custom axioms, zero `sorry`, and zero `native_decide` are used.
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate

/--
  Global Soundness Theorem for the UALBF Proof-Tree Certificate Checker.
  If `checkCert tree bound = true`, then no quasiperfect number `N ≤ bound` exists.
-/
theorem checkCert_sound (tree : CertTree) (bound : Nat)
    (h : checkCert tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  Tree.checkCert_sound tree bound h

/--
  Global Compositional Soundness Theorem for Sharded Proof-Tree Certificate Bundles.
  If `checkShardedCert root bound specs shards = true`, then no quasiperfect
  number `N ≤ bound` exists.
-/
theorem checkShardedCert_sound (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (h : checkShardedCert root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  Tree.checkShardedCert_sound root bound specs shards h

end UALBF.Certificate.Soundness
