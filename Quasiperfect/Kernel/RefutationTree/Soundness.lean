import Quasiperfect.Kernel.Soundness.Tree
/-!
# Polymorphic RefutationTree Compositional Soundness

Exports the unified compositional soundness theorems for polymorphic
`UALBF.Kernel.RefutationTree α`:
- `checkRefutationTree_sound`: monolithic tree soundness parameterized by any
  leaf type `α` and sound verifier `checkLeaf : α → BranchCtx → Nat → Bool`;
- `checkShardedRefutationTree_sound`: multi-level sharded soundness
  parameterized by any leaf type `α` and sound verifier
  `checkLeaf : α → BranchCtx → Nat → Bool`.

Each verifier family (`HagisCohenVerifier`, `Div3Omega8Verifier`,
`SmoothnessStraddleVerifier`, `SecondLargestVerifier`, `FarkasLP`, `LRATBridge`,
`QuadFormNeg2CertVerifier`, `EllipticTailVerifier`, `Quasiperfect.Kernel.ValuationOrderVerifier`,
`SigmaSmoothnessVerifier`, `SigmaSmoothnessBHVVerifier`, `Div15Omega20Verifier`,
`Div15ConfigBVerifier`, `Div3Omega22Verifier`) owns its own concrete leaf
type and soundness theorem without coupling unrelated verifier families.
-/

namespace UALBF.Kernel

open UALBF UALBF.Certificate UALBF.Certificate.Soundness

/-! ## Unified Monolithic and Sharded RefutationTree Soundness -/

/-- **Unified Monolithic RefutationTree Soundness**:
    Given any leaf type `α` and sound leaf verifier `checkLeaf`, if
    `checkRefutationTree` accepts `tree` for `bound`, then no quasiperfect
    number `N ≤ bound` exists. -/
@[ualbf_core_theorem]
theorem checkRefutationTree_sound {α : Type}
    (checkLeaf : α → BranchCtx → Nat → Bool)
    (hleaf : ∀ plugin ctx bound N, checkLeaf plugin ctx bound = true →
      CtxHolds ctx N → N ≤ bound → IsQuasiperfect N → False)
    (tree : RefutationTree α) (bound : Nat)
    (h : checkRefutationTree checkLeaf tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkRefutationTree_sound_gen checkLeaf hleaf tree bound h

/-- **Unified Sharded RefutationTree Soundness**:
    Given any leaf type `α` and sound leaf verifier `checkLeaf`, if
    `checkShardedRefutationTree` accepts a root skeleton and multi-level shard
    bundle for `bound`, then no quasiperfect number `N ≤ bound` exists. -/
@[ualbf_core_theorem]
theorem checkShardedRefutationTree_sound {α : Type}
    (checkLeaf : α → BranchCtx → Nat → Bool)
    (hleaf : ∀ plugin ctx bound N, checkLeaf plugin ctx bound = true →
      CtxHolds ctx N → N ≤ bound → IsQuasiperfect N → False)
    (root : RefutationTree α) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option (RefutationTree α))
    (h : checkShardedRefutationTree checkLeaf root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkShardedRefutationTree_sound_gen checkLeaf hleaf root bound specs shards h

end UALBF.Kernel
