import Quasiperfect.Kernel.Soundness.TreeInduction
/-!
# Certificate Soundness: Unified & Sharded Compositional Soundness

Derives monolithic and multi-level sharded soundness theorems for
`checkRefutationTree` and `checkShardedRefutationTree` (parameterized by any
leaf type `α` and sound verifier `checkLeaf : α → BranchCtx → Nat → Bool`),
together with backward-compatible specializations for `LeafReason`
(`checkNode_sound`, `checkSkeletonNode_sound`, `Tree.checkCert_sound`,
`Tree.checkShardedCert_sound`).
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate UALBF.QPN.BasicProperties

attribute [local simp] nat_add_eq nat_sub_eq nat_mul_eq nat_div_eq nat_mod_eq nat_pow_eq
  nat_beq_eq_beq nat_ble_eq_decide nat_blt_eq_decide cond_eq_ite

/-! ## Generic Leaf-Parameterized Sharded Soundness -/

/-- Structural step for `checkRefutationShardWithSpecs`: given a sound leaf
    oracle `hleaf` and a refutation oracle `href` for all strictly lower-level
    shards in `specs`, any accepted shard tree at `level` refutes `N`. -/
private theorem checkRefutationShardWithSpecs_step {α : Type}
    (checkLeafFn : α → BranchCtx → Nat → Bool)
    (tree : UALBF.Kernel.RefutationTree α) (ctx : BranchCtx) (bound N : Nat)
    (specs : Array ShardSpec) (level : Nat)
    (hcheck : checkRefutationShardWithSpecs checkLeafFn tree ctx bound specs level = true)
    (hleaf : ∀ plugin ctx', checkLeafFn plugin ctx' bound = true →
      CtxHolds ctx' N → N ≤ bound → IsQuasiperfect N → False)
    (href : ∀ spec ∈ specs.toList, spec.level < level → CtxHolds spec.expectedCtx N → False)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkRefutationShardWithSpecs at hcheck
  refine checkRefutationTreeWith_sound_of checkLeafFn _ tree ctx bound N
    hcheck hleaf ?_ hctx hN_le h_qpn
  intro shardId ctx' hon hctx'
  rw [cond_eq_ite, nat_beq_eq_beq] at hon
  split at hon
  · simp at hon
  · cases hfind : findShardSpecSorted specs shardId with
    | none =>
      rw [hfind] at hon
      simp at hon
    | some spec =>
      rw [hfind] at hon
      simp only [Bool.and_eq_true, nat_blt_eq_decide, decide_eq_true_eq] at hon
      have hctx_eq : spec.expectedCtx = ctx' := branchCtx_beq_eq hon.1
      have hmem : spec ∈ specs.toList := (findShardSpecSorted_mem hfind).1
      exact href spec hmem hon.2 (by rw [hctx_eq]; exact hctx')

/-- Multi-level adaptive sharded soundness by strong induction on hierarchy `level`. -/
theorem checkRefutationShardWithSpecs_sound {α : Type}
    (checkLeafFn : α → BranchCtx → Nat → Bool)
    (maxLevel : Nat) (bound N : Nat)
    (specs : Array ShardSpec) (shards : String → Option (UALBF.Kernel.RefutationTree α))
    (hleaf : ∀ plugin ctx', checkLeafFn plugin ctx' bound = true →
      CtxHolds ctx' N → N ≤ bound → IsQuasiperfect N → False)
    (hshards : ∀ spec ∈ specs.toList, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkRefutationShardWithSpecs checkLeafFn shardTree spec.expectedCtx bound specs spec.level = true)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    ∀ spec ∈ specs.toList, spec.level ≤ maxLevel → CtxHolds spec.expectedCtx N → False := by
  induction maxLevel with
  | zero =>
    intro spec hmem hle hctx
    rcases hshards spec hmem with ⟨shardTree, _, hok⟩
    exact checkRefutationShardWithSpecs_step checkLeafFn shardTree spec.expectedCtx bound N specs
      spec.level hok hleaf (fun _ _ hlt _ => by omega) hctx hN_le h_qpn
  | succ k ih =>
    intro spec hmem hle hctx
    rcases hshards spec hmem with ⟨shardTree, _, hok⟩
    exact checkRefutationShardWithSpecs_step checkLeafFn shardTree spec.expectedCtx bound N specs
      spec.level hok hleaf
      (fun childSpec hcmem hclt hcctx => ih childSpec hcmem (by omega) hcctx)
      hctx hN_le h_qpn

/-- Structural compositional soundness of `checkRefutationSkeletonSorted`. -/
theorem checkRefutationSkeletonSorted_sound {α : Type}
    (checkLeafFn : α → BranchCtx → Nat → Bool)
    (tree : UALBF.Kernel.RefutationTree α) (ctx : BranchCtx) (bound N : Nat)
    (specs : Array ShardSpec) (shards : String → Option (UALBF.Kernel.RefutationTree α))
    (hskel : checkRefutationSkeletonSorted checkLeafFn tree ctx bound specs = true)
    (hleaf : ∀ plugin ctx', checkLeafFn plugin ctx' bound = true →
      CtxHolds ctx' N → N ≤ bound → IsQuasiperfect N → False)
    (hshards : ∀ spec ∈ specs.toList, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkRefutationShardWithSpecs checkLeafFn shardTree spec.expectedCtx bound specs spec.level = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkRefutationSkeletonSorted at hskel
  refine checkRefutationTreeWith_sound_of checkLeafFn _ tree ctx bound N
    hskel hleaf ?_ hctx hN_le h_qpn
  intro shardId ctx' hon hctx'
  cases hfind : findShardSpecSorted specs shardId with
  | none =>
    rw [hfind] at hon
    simp at hon
  | some spec =>
    rw [hfind] at hon
    have hctx_eq : spec.expectedCtx = ctx' := branchCtx_beq_eq hon
    have hmem : spec ∈ specs.toList := (findShardSpecSorted_mem hfind).1
    exact checkRefutationShardWithSpecs_sound checkLeafFn spec.level bound N specs shards
      hleaf hshards hN_le h_qpn spec hmem (le_refl _) (by rw [hctx_eq]; exact hctx')

/-- Global monolithic soundness for `checkRefutationTree` parameterized by any leaf type `α`
    and sound verifier `checkLeafFn`. -/
theorem checkRefutationTree_sound_gen {α : Type}
    (checkLeafFn : α → BranchCtx → Nat → Bool)
    (hleaf : ∀ plugin ctx bound N, checkLeafFn plugin ctx bound = true →
      CtxHolds ctx N → N ≤ bound → IsQuasiperfect N → False)
    (tree : UALBF.Kernel.RefutationTree α) (bound : Nat)
    (h : checkRefutationTree checkLeafFn tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N := by
  intro N hN_le h_qpn
  exact checkRefutationTreeWith_sound_of checkLeafFn (fun _ _ => false) tree BranchCtx.root
    bound N h (fun plugin ctx' hp hc hle hq => hleaf plugin ctx' bound N hp hc hle hq)
    (fun _ _ hf _ => Bool.false_ne_true hf)
    (ctxHolds_root (qpn_is_odd_square h_qpn).1) hN_le h_qpn

/-- Global sharded compositional soundness for `checkShardedRefutationTree` parameterized
    by any leaf type `α` and sound verifier `checkLeafFn`. -/
theorem checkShardedRefutationTree_sound_gen {α : Type}
    (checkLeafFn : α → BranchCtx → Nat → Bool)
    (hleaf : ∀ plugin ctx bound N, checkLeafFn plugin ctx bound = true →
      CtxHolds ctx N → N ≤ bound → IsQuasiperfect N → False)
    (root : UALBF.Kernel.RefutationTree α) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option (UALBF.Kernel.RefutationTree α))
    (h : checkShardedRefutationTree checkLeafFn root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N := by
  unfold checkShardedRefutationTree at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hskel, hspecs⟩
  have hshards : ∀ spec ∈ (sortShardSpecs specs).toList,
      ∃ shardTree, shards spec.shardId = some shardTree ∧
        checkRefutationShardWithSpecs checkLeafFn shardTree spec.expectedCtx bound
          (sortShardSpecs specs) spec.level = true := by
    intro spec hmem
    have hsp := hspecs spec (sortShardSpecs_mem hmem)
    cases hlookup : shards spec.shardId with
    | none =>
      rw [hlookup] at hsp
      simp at hsp
    | some st =>
      rw [hlookup] at hsp
      dsimp only at hsp
      rw [cond_eq_ite] at hsp
      split at hsp
      · exact ⟨st, rfl, checkRefutationTreeWith_mono
          (fun _ _ hf => Bool.false_ne_true hf |>.elim) st spec.expectedCtx bound hsp⟩
      · exact ⟨st, rfl, hsp⟩
  intro N hN_le h_qpn
  exact checkRefutationSkeletonSorted_sound checkLeafFn root BranchCtx.root bound N
    (sortShardSpecs specs) shards hskel
    (fun plugin ctx' hp hc hle hq => hleaf plugin ctx' bound N hp hc hle hq)
    hshards (ctxHolds_root (qpn_is_odd_square h_qpn).1) hN_le h_qpn

/-! ## Backward-Compatible `LeafReason` Specializations -/

/-- Monolithic `checkNode` coincides with `checkSkeletonNode` on an empty shard list. -/
theorem checkNode_eq_checkSkeletonNode_nil (tree : CertTree) (ctx : BranchCtx) (bound : Nat) :
    checkNode tree ctx bound = checkSkeletonNode tree ctx bound [] := by
  unfold checkNode checkSkeletonNode checkSkeletonNodeSorted checkRefutationSkeletonSorted
  apply checkRefutationTreeWith_congr
  intro shardId ctx'
  simp [sortShardSpecs, mergeSortShardSpecsAux, findShardSpecSorted, findShardSpecSortedAux]

/-- Generalized skeleton soundness theorem parameterized by a shard-refutation oracle `href`. -/
theorem checkSkeletonNode_sound_of (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : List ShardSpec)
    (hskel : checkSkeletonNode tree ctx bound specs = true)
    (href : ∀ spec ∈ specs, CtxHolds spec.expectedCtx N → False)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkSkeletonNode checkSkeletonNodeSorted checkRefutationSkeletonSorted at hskel
  refine checkRefutationTreeWith_sound_of checkLeaf _ tree ctx bound N
    hskel (fun p c hp hc hle hq => checkLeaf_sound h_omega hp hc hle hq)
    ?_ hctx hN_le h_qpn
  intro shardId ctx' hon hctx'
  cases hfind : findShardSpecSorted (sortShardSpecs specs) shardId with
  | none =>
    rw [hfind] at hon
    simp at hon
  | some spec =>
    rw [hfind] at hon
    have hctx_eq : spec.expectedCtx = ctx' := branchCtx_beq_eq hon
    have hmem : spec ∈ specs := sortShardSpecs_mem (findShardSpecSorted_mem hfind).1
    exact href spec hmem (by rw [hctx_eq]; exact hctx')

/-- Structural soundness of `checkNode` for any valid `BranchCtx`. -/
theorem checkNode_sound (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (hcheck : checkNode tree ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  rw [checkNode_eq_checkSkeletonNode_nil] at hcheck
  exact checkSkeletonNode_sound_of h_omega tree ctx bound N [] hcheck (by simp) hctx hN_le h_qpn

/-- Multi-level adaptive sharded soundness for `checkShardTreeWithSpecs`. -/
theorem checkShardTreeWithSpecs_sound (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (maxLevel : Nat) (bound N : Nat)
    (specs : Array ShardSpec) (shards : String → Option CertTree)
    (hshards : ∀ spec ∈ specs.toList, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTreeWithSpecs shardTree spec.expectedCtx bound specs spec.level = true)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    ∀ spec ∈ specs.toList, spec.level ≤ maxLevel → CtxHolds spec.expectedCtx N → False :=
  checkRefutationShardWithSpecs_sound checkLeaf maxLevel bound N specs shards
    (fun _ _ hp hc hle hq => checkLeaf_sound h_omega hp hc hle hq)
    hshards hN_le h_qpn

/-- Structural compositional soundness of `checkSkeletonNodeSorted`. -/
theorem checkSkeletonNodeSorted_sound (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : Array ShardSpec) (shards : String → Option CertTree)
    (hskel : checkSkeletonNodeSorted tree ctx bound specs = true)
    (hshards : ∀ spec ∈ specs.toList, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTreeWithSpecs shardTree spec.expectedCtx bound specs spec.level = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False :=
  checkRefutationSkeletonSorted_sound checkLeaf tree ctx bound N specs shards hskel
    (fun _ _ hp hc hle hq => checkLeaf_sound h_omega hp hc hle hq)
    hshards hctx hN_le h_qpn

/-- Structural compositional soundness of `checkSkeletonNode`. -/
theorem checkSkeletonNode_sound (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (tree : CertTree) (ctx : BranchCtx) (bound N : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (hskel : checkSkeletonNode tree ctx bound specs = true)
    (hshards : ∀ spec ∈ specs, ∃ shardTree, shards spec.shardId = some shardTree ∧
      checkShardTreeWithSpecs shardTree spec.expectedCtx bound (sortShardSpecs specs) spec.level = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False :=
  checkSkeletonNodeSorted_sound h_omega tree ctx bound N (sortShardSpecs specs) shards hskel
    (fun spec hmem => hshards spec (sortShardSpecs_mem hmem)) hctx hN_le h_qpn

namespace Tree

/-- Global soundness corollary for monolithic `checkCert`, parameterized by `OmegaBoundsHyp`. -/
theorem checkCert_sound_of_omega (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (tree : CertTree) (bound : Nat)
    (h : checkCert tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkRefutationTree_sound_gen checkLeaf
    (fun _ _ _ _ hp hc hle hq => checkLeaf_sound h_omega hp hc hle hq) tree bound h

/-- Global compositional soundness corollary for sharded `checkShardedCert`, parameterized by `OmegaBoundsHyp`. -/
theorem checkShardedCert_sound_of_omega (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree)
    (h : checkShardedCert root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkShardedRefutationTree_sound_gen checkLeaf
    (fun _ _ _ _ hp hc hle hq => checkLeaf_sound h_omega hp hc hle hq) root bound specs shards h

end Tree

end UALBF.Certificate.Soundness
