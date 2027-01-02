import NumberTheory.PrimalityCert
import Quasiperfect.Kernel.CompressionLeafCore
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

abbrev PrimalityCert := NumberTheory.PrimalityCert.PrimalityCert
abbrev FactorCert := NumberTheory.PrimalityCert.FactorCert

/-- Leaf refutation witnesses backed by proven Lean theorems.
    Any unproven or unsound pruning rule (e.g. `cdg_forced_cascade`,
    `ruleB_pruning`) is represented by `unsound` and unconditionally rejected. -/
inductive LeafReason where
  | targetBound
  | sieveMod8 (p e q : Nat) (qCert : Option PrimalityCert := none)
  | sieveMod3 (p e : Nat)
  | sieveMod5 (p e : Nat)
  | touchardMod24 (zWitness : Option FactorCert := none)
  | touchardMod72 (zWitness : Option FactorCert := none)
  | mod5Reachability (zWitness : Option FactorCert := none)
  | specialFactorParity (zWitness : Option FactorCert := none)
  | mod16Conservation (zWitness : Option FactorCert := none)
  | prasadSunitha (primeLimit : Nat) (components : List Nat)
  | eulerCeiling
  | coprime3Omega8 (primeLimit : Nat) (components : List Nat)
  | div3Omega7 (primeLimit : Nat) (components : List Nat)
  | mod8ExpBound (p e : Nat)
  | suffixCongruence
  | directCheck (zWitness : Option FactorCert := none)
  | abundancyOverflow
  | abundancyStarvation (kMax : Nat)
  | abundancyTailBound (kMax : Nat)
  | prefixSigmaCoprime (d : Nat)
  | lastPrimeDiscriminant
  | singlePrimeQuadratic
  | twoPrimeTerminal (pMax : Nat)
  | omegaCeiling (primeLimit : Nat) (components : List Nat)
  | cofactorPowDvd (p e : Nat) (zWitness : Option FactorCert := none)
  | compression (leaf : CompressionLeaf)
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

end UALBF.Certificate
