/-!
# UALBF Proof-Tree Certificate Schema

Inductive schema for standalone, machine-checkable proof-tree certificates
ruling out all quasiperfect numbers `N ≤ B`.

Every internal node partitions the remaining search space exhaustively:
- `splitPrimePower p e notDiv exact higher`: partitions odd perfect squares by
  prime-power exact valuation (`¬ (p ∣ N)`, `p^(2e) || N`, or `p^(2e+2) ∣ N`).
- `splitBipartition zMax children`: partitions remaining coprime odd-square suffixes
  `N_R = z^2` with `N_L * z^2 ≤ B` into explicit `UALBF.Bipartition` cases.

Every leaf node names a formally verified refutation rule (or `unsound`, which
the checker unconditionally rejects).
-/

namespace UALBF.Certificate

/-- Leaf refutation witnesses backed by proven Lean theorems.
    Any unproven or unsound pruning rule (e.g. `cdg_forced_cascade`,
    `ruleB_pruning`) is represented by `unsound` and unconditionally rejected. -/
inductive LeafReason where
  | targetBound
  | sieveMod8 (p e q : Nat)
  | sieveMod3 (p e : Nat)
  | sieveMod5 (p e : Nat)
  | touchardMod24
  | prasadSunitha (primeLimit : Nat) (components : List Nat)
  | suffixCongruence
  | directCheck
  | unsound (reason : String)
  deriving Repr, BEq, Inhabited

/-- Branch context maintained during top-down verification of a `CertTree`. -/
structure BranchCtx where
  /-- Exact prime-power valuations `(p, e)` meaning `p^(2*e) || N`, with
      pairwise distinct odd primes `p` and `e ≥ 1`. -/
  exactVals : List (Nat × Nat) := []
  /-- Product `N_L = ∏ p^(2*e)` over `exactVals`. -/
  prefixProd : Nat := 1
  /-- Product `σ(N_L) = ∏ σ(p^(2*e))` over `exactVals`. -/
  sigmaPrefix : Nat := 1
  /-- Odd primes known not to divide `N`. -/
  excluded : List Nat := []
  /-- Lower-bound prime-power divisibilities `(p, k)` meaning `p^k ∣ N`,
      with pairwise distinct odd primes `p` disjoint from `exactVals` and `excluded`. -/
  higherDivs : List (Nat × Nat) := []
  /-- Optional fixed odd suffix root `z` meaning `N_R = z^2` and `N = N_L * z^2`. -/
  fixedSuffix : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Inductive proof-tree encoding exhaustive case splits, leaf refutations,
    and shard references for sharded certificate bundles. -/
inductive CertTree where
  | leaf (reason : LeafReason)
  | shardRef (shardId : String)
  | splitPrimePower (p e : Nat) (notDiv : CertTree) (exact : CertTree) (higher : CertTree)
  | splitBipartition (zMax : Nat) (children : List (Nat × CertTree))
  deriving Repr, BEq, Inhabited

/-- Top-level certificate artifact certifying `∀ N ≤ bound, ¬ IsQuasiperfect N`. -/
structure CertFile where
  bound : Nat
  tree : CertTree
  deriving Repr, BEq, Inhabited

/-- Manifest specification for a single independently verifiable proof-tree shard.
    Maps `shardId` to its expected `BranchCtx` and SHA-256 digest. -/
structure ShardSpec where
  shardId : String
  ctx : BranchCtx
  sha256 : String
  file : String := ""
  deriving Repr, BEq, Inhabited

/-- Merkle-indexed bundle manifest for a sharded proof-tree certificate. -/
structure BundleManifest where
  bound : Nat
  rootFile : String := "root.json"
  rootSha256 : String
  shards : List ShardSpec
  deriving Repr, BEq, Inhabited

/-- Standalone shard certificate file verified independently against its `BranchCtx`. -/
structure ShardFile where
  shardId : String
  bound : Nat
  ctx : BranchCtx
  tree : CertTree
  deriving Repr, BEq, Inhabited

end UALBF.Certificate
