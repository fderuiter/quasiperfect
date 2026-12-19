import Quasiperfect.Kernel.Core.Leaves
import Quasiperfect.Kernel.RefutationTree.Core
/-!
# UALBF Pure-Kernel Certificate Core — Unified RefutationTree Checkers

Defines `CertTree := UALBF.Kernel.RefutationTree`, shard-spec sorting/lookup,
and one unified recursive tree checker `checkRefutationTreeWith` parameterized
by a `LeafPlugin` checker and a shard-reference checker, eliminating the former
three-way duplication of `checkNode`, `checkSkeletonNodeSorted`, and
`checkShardTreeWithSpecs`.
-/

namespace UALBF.Certificate

/-- Unified `RefutationTree` alias replacing the standalone `CertTree` AST. -/
abbrev CertTree := UALBF.Kernel.RefutationTree

abbrev CertTree.leaf (reason : LeafReason) : CertTree :=
  UALBF.Kernel.RefutationTree.leaf (.schema reason)
abbrev CertTree.shardRef (shardId : String) : CertTree :=
  UALBF.Kernel.RefutationTree.shardRef shardId
abbrev CertTree.splitPrimePower (p e : Nat) (notDiv exact higher : CertTree)
    (pCert : Option PrimalityCert := none) : CertTree :=
  UALBF.Kernel.RefutationTree.splitPrimePower p e notDiv exact higher pCert
abbrev CertTree.splitMinPrime (pMax : Nat) (noMore : CertTree)
    (children : List (Nat × CertTree)) (tail : CertTree) : CertTree :=
  UALBF.Kernel.RefutationTree.splitMinPrime pMax noMore children tail
abbrev CertTree.branchNextPrime (pMax : Nat) (noMore : CertTree)
    (children : List (Nat × CertTree)) (tail : CertTree) : CertTree :=
  UALBF.Kernel.RefutationTree.branchNextPrime pMax noMore children tail
abbrev CertTree.splitBipartition (zMax : Nat) (children : List (Nat × CertTree)) : CertTree :=
  UALBF.Kernel.RefutationTree.splitBipartition zMax children

/-- Top-level certificate artifact certifying `∀ N ≤ bound, ¬ IsQuasiperfect N`. -/
structure CertFile where
  bound : Nat
  tree : CertTree
  deriving Repr, Inhabited

/-- Standalone shard file discharging a single `BranchCtx` subtree. -/
structure ShardFile where
  shardId : String
  bound : Nat
  ctx : BranchCtx
  tree : CertTree
  deriving Repr, Inhabited

/-! ### Shard Specification Lookup and Sorting -/

/-- Look up a shard specification by `shardId` via linear scan. -/
def findShardSpec (specs : List ShardSpec) (shardId : String) : Option ShardSpec :=
  specs.find? (fun s => s.shardId == shardId)

/-- Fuel-bounded pure-`Init` binary search over a sorted `Array ShardSpec` in `O(log S)` time. -/
def findShardSpecSortedAux (specs : Array ShardSpec) (shardId : String)
    (lo hi : Nat) : Nat → Option ShardSpec
  | 0 => none
  | fuel + 1 =>
    if _ : lo < hi then
      let mid := Nat.div (Nat.add lo hi) 2
      if hmid : mid < specs.size then
        let spec := specs[mid]'hmid
        if spec.shardId == shardId then
          some spec
        else if decide (spec.shardId < shardId) then
          findShardSpecSortedAux specs shardId (Nat.add mid 1) hi fuel
        else
          findShardSpecSortedAux specs shardId lo mid fuel
      else
        none
    else
      none

/-- Pure-`Init` `O(log S)` binary search for `shardId` in an `Array ShardSpec` sorted by `shardId`. -/
def findShardSpecSorted (specs : Array ShardSpec) (shardId : String) : Option ShardSpec :=
  findShardSpecSortedAux specs shardId 0 specs.size specs.size

/-- Fuel-bounded merge of two `ShardSpec` lists ordered by `shardId`. -/
def mergeShardSpecs : Nat → List ShardSpec → List ShardSpec → List ShardSpec
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | fuel + 1, x :: xs, y :: ys =>
    if decide (y.shardId < x.shardId) then
      y :: mergeShardSpecs fuel (x :: xs) ys
    else
      x :: mergeShardSpecs fuel xs (y :: ys)

/-- Split a list of `ShardSpec` entries into two halves by alternating elements in `O(S)` time. -/
def splitShardSpecs : List ShardSpec → List ShardSpec × List ShardSpec
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
    let (l, r) := splitShardSpecs rest
    (x :: l, y :: r)

/-- Fuel-bounded pure-`Init` `O(S log S)` merge sort over `List ShardSpec`. -/
def mergeSortShardSpecsAux : Nat → List ShardSpec → List ShardSpec
  | 0, xs => xs
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | fuel + 1, xs =>
    let (l, r) := splitShardSpecs xs
    let sl := mergeSortShardSpecsAux fuel l
    let sr := mergeSortShardSpecsAux fuel r
    mergeShardSpecs (Nat.add sl.length sr.length) sl sr

/-- Pure-`Init` total `O(S log S)` sort of `ShardSpec` entries by `shardId` into an `Array`. -/
def sortShardSpecs (specs : List ShardSpec) : Array ShardSpec :=
  (mergeSortShardSpecsAux specs.length specs).toArray

/-! ### Unified Parameterized RefutationTree Checker -/

/-- Default `LeafPlugin` checker for bounded QPN proof trees (`schema` leaves). -/
def checkSchemaLeafPlugin (plugin : UALBF.Kernel.LeafPlugin) (ctx : BranchCtx) (bound : Nat) :
    Bool :=
  match plugin with
  | .schema reason => checkLeaf reason ctx bound
  | _ => false

/-- Unified recursive proof-tree checker over `UALBF.Kernel.RefutationTree`,
    parameterized by a leaf-plugin verifier `checkPlugin` and a shard-reference
    verifier `checkShard`. -/
def checkRefutationTreeWith
    (checkPlugin : UALBF.Kernel.LeafPlugin → BranchCtx → Nat → Bool)
    (checkShard : String → BranchCtx → Bool)
    (tree : UALBF.Kernel.RefutationTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match tree with
  | UALBF.Kernel.RefutationTree.leaf plugin => checkPlugin plugin ctx bound
  | UALBF.Kernel.RefutationTree.shardRef shardId => checkShard shardId ctx
  | UALBF.Kernel.RefutationTree.splitPrimePower p e notDiv exact higher pCert =>
    cond (!(isPrimeWithWitness p pCert && Nat.beq (Nat.mod p 2) 1 && Nat.ble 1 e &&
        !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => Nat.beq q p)))) false
      (cond (ctx.hasHigherDiv p (Nat.mul 2 e))
        (checkRefutationTreeWith checkPlugin checkShard exact (ctx.withExact p e) bound &&
         checkRefutationTreeWith checkPlugin checkShard higher (ctx.withHigher p e) bound)
        (cond (Nat.beq e 1)
          (cond (ctx.hasAnyHigherPrime p) false
            (checkRefutationTreeWith checkPlugin checkShard notDiv (ctx.withExcluded p) bound &&
             checkRefutationTreeWith checkPlugin checkShard exact (ctx.withExact p 1) bound &&
             checkRefutationTreeWith checkPlugin checkShard higher (ctx.withHigher p 1) bound))
          false))
  | UALBF.Kernel.RefutationTree.splitMinPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkRefutationTreeWith checkPlugin checkShard noMore (ctx.withFixedSuffix 1) bound &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound m pMax &&
       checkRefutationTreeWith checkPlugin checkShard tail (ctx.withMinPrime (Nat.add pMax 1)) bound)
  | UALBF.Kernel.RefutationTree.branchNextPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkRefutationTreeWith checkPlugin checkShard noMore (ctx.withFixedSuffix 1) bound &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound m pMax &&
       checkRefutationTreeWith checkPlugin checkShard tail (ctx.withMinPrime (Nat.add pMax 1)) bound)
  | UALBF.Kernel.RefutationTree.splitBipartition zMax children =>
    cond (Nat.beq ctx.prefixProd 0) false
      (let zm1 := Nat.add zMax 1
       Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul zm1 zm1) &&
       allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
       checkChildren children ctx bound)
  | _ => false
where
  checkMinPrimeChildren :
      List (Nat × UALBF.Kernel.RefutationTree) → BranchCtx → Nat → Nat → Nat → Bool
    | [], _, _, _, _ => true
    | (p, child) :: rest, ctx, bound, m, pMax =>
      isPrimeBool p &&
      Nat.beq (Nat.mod p 2) 1 &&
      Nat.ble m p &&
      Nat.ble p pMax &&
      !ctx.hasExactPrime p &&
      !(ctx.excluded.any (fun q => Nat.beq q p)) &&
      checkRefutationTreeWith checkPlugin checkShard child (ctx.withMinPrimeChoice p) bound &&
      checkMinPrimeChildren rest ctx bound m pMax
  checkChildren : List (Nat × UALBF.Kernel.RefutationTree) → BranchCtx → Nat → Bool
    | [], _, _ => true
    | (z, child) :: rest, ctx, bound =>
      checkRefutationTreeWith checkPlugin checkShard child (ctx.withFixedSuffix z) bound &&
      checkChildren rest ctx bound

/-- Monolithic `RefutationTree` checker parameterized by a leaf-plugin verifier. -/
def checkRefutationTree
    (checkPlugin : UALBF.Kernel.LeafPlugin → BranchCtx → Nat → Bool)
    (tree : UALBF.Kernel.RefutationTree) (bound : Nat) : Bool :=
  checkRefutationTreeWith checkPlugin (fun _ _ => false) tree BranchCtx.root bound

/-- Sharded `RefutationTree` skeleton checker over a pre-sorted `Array ShardSpec`. -/
def checkRefutationSkeletonSorted
    (checkPlugin : UALBF.Kernel.LeafPlugin → BranchCtx → Nat → Bool)
    (tree : UALBF.Kernel.RefutationTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) : Bool :=
  checkRefutationTreeWith checkPlugin
    (fun shardId c =>
      match findShardSpecSorted specs shardId with
      | some spec => spec.expectedCtx == c
      | none => false)
    tree ctx bound

/-- Sharded `RefutationTree` shard checker at hierarchy level `level`. -/
def checkRefutationShardWithSpecs
    (checkPlugin : UALBF.Kernel.LeafPlugin → BranchCtx → Nat → Bool)
    (tree : UALBF.Kernel.RefutationTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) (level : Nat) : Bool :=
  checkRefutationTreeWith checkPlugin
    (fun shardId c =>
      cond (Nat.beq level 0) false
        (match findShardSpecSorted specs shardId with
         | some spec => spec.expectedCtx == c && Nat.blt spec.level level
         | none => false))
    tree ctx bound

/-- Top-level sharded `RefutationTree` bundle checker parameterized by `checkPlugin`. -/
def checkShardedRefutationTree
    (checkPlugin : UALBF.Kernel.LeafPlugin → BranchCtx → Nat → Bool)
    (root : UALBF.Kernel.RefutationTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option UALBF.Kernel.RefutationTree) : Bool :=
  let sortedSpecs := sortShardSpecs specs
  checkRefutationSkeletonSorted checkPlugin root BranchCtx.root bound sortedSpecs &&
  specs.all fun spec =>
    match shards spec.shardId with
    | some shardTree =>
      cond (Nat.beq spec.level 0)
        (checkRefutationTreeWith checkPlugin (fun _ _ => false) shardTree spec.expectedCtx bound)
        (checkRefutationShardWithSpecs checkPlugin shardTree spec.expectedCtx bound
          sortedSpecs spec.level)
    | none => false

/-! ### Backward-Compatible `checkSchemaLeafPlugin` Specializations -/

def checkNode (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  checkRefutationTreeWith checkSchemaLeafPlugin (fun _ _ => false) tree ctx bound

def checkCert (tree : CertTree) (bound : Nat) : Bool :=
  checkRefutationTree checkSchemaLeafPlugin tree bound

def checkSkeletonNodeSorted (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) : Bool :=
  checkRefutationSkeletonSorted checkSchemaLeafPlugin tree ctx bound specs

def checkSkeletonNode (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : List ShardSpec) : Bool :=
  checkSkeletonNodeSorted tree ctx bound (sortShardSpecs specs)

def checkShardTree (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  checkNode tree ctx bound

def checkShardTreeWithSpecs (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) (level : Nat) : Bool :=
  checkRefutationShardWithSpecs checkSchemaLeafPlugin tree ctx bound specs level

def checkShardedCert (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree) : Bool :=
  checkShardedRefutationTree checkSchemaLeafPlugin root bound specs shards

end UALBF.Certificate
