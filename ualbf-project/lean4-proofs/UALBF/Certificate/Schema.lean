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

/-- Machine-checkable primality certificate tree:
    - `smallPrime n`: directly checked by deterministic trial division below `1026^2`.
    - `pocklington n a f r factors subCerts`: Pocklington `F^2 > n - 1` certificate.
    - `bls n a f r blsS blsR factors subCerts`: Brillhart–Lehmer–Selfridge `F^3 > n - 1` certificate. -/
inductive PrimalityCert where
  | smallPrime (n : Nat)
  | pocklington (n a f r : Nat) (factors : List (Nat × Nat)) (subCerts : List PrimalityCert)
  | bls (n a f r blsS blsR : Nat) (factors : List (Nat × Nat)) (subCerts : List PrimalityCert)
  deriving Repr, BEq, Inhabited

/-- Target integer `n` whose primality is certified by `cert`. -/
def PrimalityCert.target : PrimalityCert → Nat
  | .smallPrime n => n
  | .pocklington n _ _ _ _ _ => n
  | .bls n _ _ _ _ _ _ _ => n

/-- Machine-checkable prime-power factorization witness for a suffix root `z`,
    enabling multiplicative `σ(z^2) = ∏ σ(p^(2e))` evaluation without `O(z^2)` trial division. -/
structure FactorizationWitness where
  z : Nat
  factors : List (Nat × Nat)
  primeCerts : List PrimalityCert
  deriving Repr, BEq, Inhabited

/-- Leaf refutation witnesses backed by proven Lean theorems.
    Any unproven or unsound pruning rule (e.g. `cdg_forced_cascade`,
    `ruleB_pruning`) is represented by `unsound` and unconditionally rejected. -/
inductive LeafReason where
  | targetBound
  | sieveMod8 (p e q : Nat) (qCert : Option PrimalityCert := none)
  | sieveMod3 (p e : Nat)
  | sieveMod5 (p e : Nat)
  | touchardMod24 (zWitness : Option FactorizationWitness := none)
  | touchardMod72 (zWitness : Option FactorizationWitness := none)
  | mod5Reachability (zWitness : Option FactorizationWitness := none)
  | specialFactorParity (zWitness : Option FactorizationWitness := none)
  | mod16Conservation (zWitness : Option FactorizationWitness := none)
  | prasadSunitha (primeLimit : Nat) (components : List Nat)
  | eulerCeiling
  | coprime3Omega8 (primeLimit : Nat) (components : List Nat)
  | div3Omega7 (primeLimit : Nat) (components : List Nat)
  | mod8ExpBound (p e : Nat)
  | suffixCongruence
  | directCheck (zWitness : Option FactorizationWitness := none)
  | abundancyOverflow
  | abundancyStarvation (kMax : Nat)
  | abundancyTailBound (kMax : Nat)
  | prefixSigmaCoprime (d : Nat)
  | lastPrimeDiscriminant
  | singlePrimeQuadratic
  | twoPrimeTerminal (pMax : Nat)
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
  /-- Lower bound on every unassigned odd prime factor of `N`
      (i.e. primes not in `exactVals` and not in `higherDivs`). -/
  minPrime : Nat := 3
  /-- Optional fixed odd suffix root `z` meaning `N_R = z^2` and `N = N_L * z^2`. -/
  fixedSuffix : Option Nat := none
  deriving Repr, BEq, Inhabited

/-- Initial root context for verifying all `N ≤ bound`. -/
def BranchCtx.root : BranchCtx := {}

/-- Inductive proof-tree encoding exhaustive case splits, leaf refutations,
    and external shard references (permitted only in sharded skeletons and
    higher-level adaptive sub-skeleton shards). -/
inductive CertTree where
  | leaf (reason : LeafReason)
  | shardRef (shardId : String)
  | splitPrimePower (p e : Nat) (notDiv : CertTree) (exact : CertTree) (higher : CertTree)
      (pCert : Option PrimalityCert := none)
  | splitMinPrime (pMax : Nat) (noMore : CertTree) (children : List (Nat × CertTree)) (tail : CertTree)
  | branchNextPrime (pMax : Nat) (noMore : CertTree) (children : List (Nat × CertTree)) (tail : CertTree)
  | splitBipartition (zMax : Nat) (children : List (Nat × CertTree))
  deriving Repr, BEq, Inhabited

/-- Top-level certificate artifact certifying `∀ N ≤ bound, ¬ IsQuasiperfect N`. -/
structure CertFile where
  bound : Nat
  tree : CertTree
  deriving Repr, BEq, Inhabited

/-- Metadata entry in a sharded certificate bundle manifest binding a `shardId`
    to its relative file path, SHA-256 hex digest, expected `BranchCtx`, and
    optional adaptive hierarchy `level` (`0` = leaf shard with no nested `.shardRef`,
    `k + 1` = adaptive sub-skeleton shard whose `.shardRef`s target strictly lower levels). -/
structure ShardSpec where
  shardId : String
  file : String
  sha256 : String
  expectedCtx : BranchCtx
  level : Nat := 0
  deriving Repr, BEq, Inhabited

/-- Bundle manifest indexing a root skeleton and independently verifiable shards
    by SHA-256 digest. -/
structure BundleManifest where
  bound : Nat
  rootFile : String
  rootSha256 : String
  shards : List ShardSpec
  deriving Repr, BEq, Inhabited

/-- Standalone shard file discharging a single `BranchCtx` subtree. -/
structure ShardFile where
  shardId : String
  bound : Nat
  ctx : BranchCtx
  tree : CertTree
  deriving Repr, BEq, Inhabited

end UALBF.Certificate
