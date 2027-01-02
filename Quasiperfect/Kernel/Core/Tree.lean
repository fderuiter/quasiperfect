import Quasiperfect.Kernel.Core.Leaves
import Quasiperfect.Kernel.RefutationTree.Core
/-!
# UALBF Pure-Kernel Certificate Core — Unified RefutationTree Checkers

Defines `CertTree := UALBF.Kernel.RefutationTree LeafReason`, shard-spec sorting/lookup,
and one unified recursive tree checker `checkRefutationTreeWith` parameterized
over any leaf type `α`, leaf checker `checkLeaf : α → BranchCtx → Nat → Bool`,
and shard-reference checker, eliminating the former three-way duplication of
`checkNode`, `checkSkeletonNodeSorted`, and `checkShardTreeWithSpecs`.
-/

namespace UALBF.Certificate

/-- Unified `RefutationTree` alias replacing the standalone `CertTree` AST. -/
abbrev CertTree := UALBF.Kernel.RefutationTree LeafReason

abbrev CertTree.leaf (reason : LeafReason) : CertTree :=
  UALBF.Kernel.RefutationTree.leaf reason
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

/-- Check whether `q` is already certified to divide `N` in `ctx` (`exactVals` or `higherDivs`). -/
def ctxHasPrime (ctx : BranchCtx) (q : Nat) : Bool :=
  ctx.hasExactPrime q || ctx.hasAnyHigherPrime q

/-- Check that every unassigned odd prime in `[cur, cur + 2 * steps)` is present in `exceptions`. -/
def allSweepPrimesInBTree {β : Type} (exceptions : NumberTheory.ReflectivePrimitives.BTree β)
    (ctx : BranchCtx) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, cur =>
    let covered :=
      !(isPrimeBool cur) ||
      ctx.hasExactPrime cur ||
      ctx.excluded.any (fun q => Nat.beq q cur) ||
      (NumberTheory.ReflectivePrimitives.lookupBTree cur exceptions).isSome
    covered && allSweepPrimesInBTree exceptions ctx steps (Nat.add cur 2)

/-- Unified recursive proof-tree checker over `UALBF.Kernel.RefutationTree α`,
    parameterized by a leaf verifier `checkLeaf` and a shard-reference
    verifier `checkShard`, handling all 13 `RefutationTree` constructors. -/
def checkRefutationTreeWith {α : Type}
    (checkLeaf : α → BranchCtx → Nat → Bool)
    (checkShard : String → BranchCtx → Bool)
    (tree : UALBF.Kernel.RefutationTree α) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match tree with
  | UALBF.Kernel.RefutationTree.leaf plugin => checkLeaf plugin ctx bound
  | UALBF.Kernel.RefutationTree.shardRef shardId => checkShard shardId ctx
  | UALBF.Kernel.RefutationTree.splitPrimePower p e notDiv exact higher pCert =>
    cond (!(isPrimeWithWitness p pCert && Nat.beq (Nat.mod p 2) 1 && Nat.ble 1 e &&
        !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => Nat.beq q p)))) false
      (cond (ctx.hasHigherDiv p (Nat.mul 2 e))
        (checkRefutationTreeWith checkLeaf checkShard exact (ctx.withExact p e) bound &&
         checkRefutationTreeWith checkLeaf checkShard higher (ctx.withHigher p e) bound)
        (cond (Nat.beq e 1)
          (cond (ctx.hasAnyHigherPrime p) false
            (checkRefutationTreeWith checkLeaf checkShard notDiv (ctx.withExcluded p) bound &&
             checkRefutationTreeWith checkLeaf checkShard exact (ctx.withExact p 1) bound &&
             checkRefutationTreeWith checkLeaf checkShard higher (ctx.withHigher p 1) bound))
          false))
  | UALBF.Kernel.RefutationTree.splitMinPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkRefutationTreeWith checkLeaf checkShard noMore (ctx.withFixedSuffix 1) bound &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound m pMax &&
       checkRefutationTreeWith checkLeaf checkShard tail (ctx.withMinPrime (Nat.add pMax 1)) bound)
  | UALBF.Kernel.RefutationTree.branchNextPrime pMax noMore children tail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m)) false
      (checkRefutationTreeWith checkLeaf checkShard noMore (ctx.withFixedSuffix 1) bound &&
       allUnassignedPrimesPresent (children.map Prod.fst) ctx m pMax &&
       checkMinPrimeChildren children ctx bound m pMax &&
       checkRefutationTreeWith checkLeaf checkShard tail (ctx.withMinPrime (Nat.add pMax 1)) bound)
  | UALBF.Kernel.RefutationTree.splitBipartition zMax children =>
    cond (Nat.beq ctx.prefixProd 0) false
      (let zm1 := Nat.add zMax 1
       Nat.blt (Nat.div bound ctx.prefixProd) (Nat.mul zm1 zm1) &&
       allAdmissiblePresent (children.map Prod.fst) ctx zMax &&
       checkChildren children ctx bound)
  | UALBF.Kernel.RefutationTree.splitExp idx eNext wits cEq cGe =>
    match ctx.higherDivs[idx]? with
    | none => false
    | some (p, k) =>
      Nat.beq (Nat.mod k 2) 0 &&
      Nat.ble 2 k &&
      Nat.beq (Nat.mod eNext 2) 0 &&
      Nat.blt k eNext &&
      !ctx.hasExactPrime p &&
      Nat.beq (Nat.mod p 2) 1 &&
      UALBF.QPN.ReflectiveCertCore.checkEvenRange (ctxHasPrime ctx 3) (ctxHasPrime ctx)
        p wits (Nat.sub (Nat.div (Nat.sub eNext k) 2) 1) (Nat.add k 2) &&
      checkRefutationTreeWith checkLeaf checkShard cEq (ctx.withExact p (Nat.div k 2)) bound &&
      checkRefutationTreeWith checkLeaf checkShard cGe
        (ctx.withHigher p (Nat.sub (Nat.div eNext 2) 1)) bound
  | UALBF.Kernel.RefutationTree.splitExpGap idx nextE gapWits loFixed hiGe =>
    match ctx.higherDivs[idx]? with
    | none => false
    | some (p, k) =>
      Nat.beq (Nat.mod k 2) 0 &&
      Nat.ble 2 k &&
      Nat.beq (Nat.mod nextE 2) 0 &&
      Nat.blt k nextE &&
      !ctx.hasExactPrime p &&
      Nat.beq (Nat.mod p 2) 1 &&
      UALBF.QPN.ReflectiveCertCore.checkExpGap (ctxHasPrime ctx 3) (ctxHasPrime ctx)
        p (Nat.add k 2) nextE gapWits &&
      checkRefutationTreeWith checkLeaf checkShard loFixed (ctx.withExact p (Nat.div k 2)) bound &&
      checkRefutationTreeWith checkLeaf checkShard hiGe
        (ctx.withHigher p (Nat.sub (Nat.div nextE 2) 1)) bound
  | UALBF.Kernel.RefutationTree.liftExp idx eNext wits c =>
    match ctx.higherDivs[idx]? with
    | none => false
    | some (p, k) =>
      Nat.beq (Nat.mod k 2) 0 &&
      Nat.ble 2 k &&
      Nat.beq (Nat.mod eNext 2) 0 &&
      Nat.ble k eNext &&
      !ctx.hasExactPrime p &&
      Nat.beq (Nat.mod p 2) 1 &&
      UALBF.QPN.ReflectiveCertCore.checkEvenRange (ctxHasPrime ctx 3) (ctxHasPrime ctx)
        p wits (Nat.div (Nat.sub eNext k) 2) k &&
      checkRefutationTreeWith checkLeaf checkShard c
        (ctx.withHigher p (Nat.sub (Nat.div eNext 2) 1)) bound
  | UALBF.Kernel.RefutationTree.branchNext ps T cTail =>
    let m := nextOdd ctx.minPrime
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m && !(Nat.beq ctx.sigmaPrefix (Nat.add (Nat.mul 2 ctx.prefixProd) 1)))) false
      (allUnassignedPrimesPresent (ps.map Prod.fst) ctx m T &&
       checkBranchNextChildren ps ctx bound m T &&
       checkRefutationTreeWith checkLeaf checkShard cTail (ctx.withMinPrime (Nat.add T 1)) bound)
  | UALBF.Kernel.RefutationTree.sweepRange _ _ _ _ lo hi _ exceptions =>
    let m := nextOdd ctx.minPrime
    let hi1 := Nat.add hi 1
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m && !(Nat.beq ctx.sigmaPrefix (Nat.add (Nat.mul 2 ctx.prefixProd) 1)) &&
        Nat.ble lo m && Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul hi1 hi1)))) false
      (let steps := cond (Nat.blt hi m) 0 (Nat.add (Nat.div (Nat.sub hi m) 2) 1)
       allSweepPrimesInBTree exceptions ctx steps m &&
       checkSweepExceptions exceptions ctx bound)
  | UALBF.Kernel.RefutationTree.pInterval pCands =>
    let m := nextOdd ctx.minPrime
    let hi := Nat.add m (Nat.mul 2 pCands.length)
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m && !(Nat.beq ctx.sigmaPrefix (Nat.add (Nat.mul 2 ctx.prefixProd) 1)) &&
        Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul hi hi)))) false
      (checkPCands pCands ctx bound m)
  | UALBF.Kernel.RefutationTree.p2Interval p2Hi p2Cands =>
    let m := nextOdd ctx.minPrime
    let hi := Nat.add m (Nat.mul 2 p2Cands.length)
    let p2Hi1 := Nat.add p2Hi 1
    cond (!(ctx.higherDivs.isEmpty && ctx.fixedSuffix.isNone && Nat.blt 0 ctx.prefixProd &&
        Nat.ble 3 m && !(Nat.beq ctx.sigmaPrefix (Nat.add (Nat.mul 2 ctx.prefixProd) 1)) &&
        Nat.blt p2Hi hi && Nat.blt bound (Nat.mul ctx.prefixProd (Nat.mul p2Hi1 p2Hi1)))) false
      (checkPCands p2Cands ctx bound m)
where
  checkMinPrimeChildren :
      List (Nat × UALBF.Kernel.RefutationTree α) → BranchCtx → Nat → Nat → Nat → Bool
    | [], _, _, _, _ => true
    | (p, child) :: rest, ctx, bound, m, pMax =>
      isPrimeBool p &&
      Nat.beq (Nat.mod p 2) 1 &&
      Nat.ble m p &&
      Nat.ble p pMax &&
      !ctx.hasExactPrime p &&
      !(ctx.excluded.any (fun q => Nat.beq q p)) &&
      checkRefutationTreeWith checkLeaf checkShard child (ctx.withMinPrimeChoice p) bound &&
      checkMinPrimeChildren rest ctx bound m pMax
  checkChildren : List (Nat × UALBF.Kernel.RefutationTree α) → BranchCtx → Nat → Bool
    | [], _, _ => true
    | (z, child) :: rest, ctx, bound =>
      checkRefutationTreeWith checkLeaf checkShard child (ctx.withFixedSuffix z) bound &&
      checkChildren rest ctx bound
  checkBranchNextChildren :
      List (Nat × Nat × List (Nat × UALBF.QPN.ReflectiveCertCore.ExpWitness) ×
        UALBF.Kernel.RefutationTree α) → BranchCtx → Nat → Nat → Nat → Bool
    | [], _, _, _, _ => true
    | (p, eInit, wits, child) :: rest, ctx, bound, m, T =>
      let ctxP := ctx.withMinPrimeChoice p
      isPrimeBool p &&
      Nat.beq (Nat.mod p 2) 1 &&
      Nat.ble m p &&
      Nat.ble p T &&
      !ctx.hasExactPrime p &&
      !(ctx.excluded.any (fun q => Nat.beq q p)) &&
      Nat.beq (Nat.mod eInit 2) 0 &&
      Nat.ble 2 eInit &&
      UALBF.QPN.ReflectiveCertCore.checkEvenRange (ctxHasPrime ctxP 3) (ctxHasPrime ctxP)
        p wits (Nat.div (Nat.sub eInit 2) 2) 2 &&
      checkRefutationTreeWith checkLeaf checkShard child
        (ctxP.withHigher p (Nat.sub (Nat.div eInit 2) 1)) bound &&
      checkBranchNextChildren rest ctx bound m T
  checkSweepExceptions :
      NumberTheory.ReflectivePrimitives.BTree
        (Nat × List (Nat × UALBF.QPN.ReflectiveCertCore.ExpWitness) ×
          UALBF.Kernel.RefutationTree α) → BranchCtx → Nat → Bool
    | .empty, _, _ => true
    | .node p (eInit, wits, child) l r, ctx, bound =>
      let ctxP := ctx.withMinPrimeChoice p
      isPrimeBool p &&
      Nat.beq (Nat.mod p 2) 1 &&
      !ctx.hasExactPrime p &&
      Nat.beq (Nat.mod eInit 2) 0 &&
      Nat.ble 2 eInit &&
      UALBF.QPN.ReflectiveCertCore.checkEvenRange (ctxHasPrime ctxP 3) (ctxHasPrime ctxP)
        p wits (Nat.div (Nat.sub eInit 2) 2) 2 &&
      checkRefutationTreeWith checkLeaf checkShard child
        (ctxP.withHigher p (Nat.sub (Nat.div eInit 2) 1)) bound &&
      checkSweepExceptions l ctx bound &&
      checkSweepExceptions r ctx bound
  checkPCands :
      List (UALBF.Kernel.PCandidateNode (UALBF.Kernel.RefutationTree α)) →
        BranchCtx → Nat → Nat → Bool
    | [], _, _, _ => true
    | .composite d :: rest, ctx, bound, cur =>
      Nat.ble 2 d && Nat.blt d cur && Nat.beq (Nat.mod cur d) 0 &&
      checkPCands rest ctx bound (Nat.add cur 2)
    | .primeRefute eP wits child :: rest, ctx, bound, cur =>
      let ctxP := ctx.withMinPrimeChoice cur
      isPrimeBool cur &&
      Nat.beq (Nat.mod cur 2) 1 &&
      !ctx.hasExactPrime cur &&
      Nat.beq (Nat.mod eP 2) 0 &&
      Nat.ble 2 eP &&
      UALBF.QPN.ReflectiveCertCore.checkExpGap (ctxHasPrime ctxP 3) (ctxHasPrime ctxP)
        cur 2 eP wits &&
      checkRefutationTreeWith checkLeaf checkShard child
        (ctxP.withHigher cur (Nat.sub (Nat.div eP 2) 1)) bound &&
      checkPCands rest ctx bound (Nat.add cur 2)

/-- Monolithic `RefutationTree` checker parameterized by a leaf verifier. -/
def checkRefutationTree {α : Type}
    (checkLeaf : α → BranchCtx → Nat → Bool)
    (tree : UALBF.Kernel.RefutationTree α) (bound : Nat) : Bool :=
  checkRefutationTreeWith checkLeaf (fun _ _ => false) tree BranchCtx.root bound

/-- Sharded `RefutationTree` skeleton checker over a pre-sorted `Array ShardSpec`. -/
def checkRefutationSkeletonSorted {α : Type}
    (checkLeaf : α → BranchCtx → Nat → Bool)
    (tree : UALBF.Kernel.RefutationTree α) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) : Bool :=
  checkRefutationTreeWith checkLeaf
    (fun shardId c =>
      match findShardSpecSorted specs shardId with
      | some spec => spec.expectedCtx == c
      | none => false)
    tree ctx bound

/-- Sharded `RefutationTree` shard checker at hierarchy level `level`. -/
def checkRefutationShardWithSpecs {α : Type}
    (checkLeaf : α → BranchCtx → Nat → Bool)
    (tree : UALBF.Kernel.RefutationTree α) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) (level : Nat) : Bool :=
  checkRefutationTreeWith checkLeaf
    (fun shardId c =>
      cond (Nat.beq level 0) false
        (match findShardSpecSorted specs shardId with
         | some spec => spec.expectedCtx == c && Nat.blt spec.level level
         | none => false))
    tree ctx bound

/-- Top-level sharded `RefutationTree` bundle checker parameterized by `checkLeaf`. -/
def checkShardedRefutationTree {α : Type}
    (checkLeaf : α → BranchCtx → Nat → Bool)
    (root : UALBF.Kernel.RefutationTree α) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option (UALBF.Kernel.RefutationTree α)) : Bool :=
  let sortedSpecs := sortShardSpecs specs
  checkRefutationSkeletonSorted checkLeaf root BranchCtx.root bound sortedSpecs &&
  specs.all fun spec =>
    match shards spec.shardId with
    | some shardTree =>
      cond (Nat.beq spec.level 0)
        (checkRefutationTreeWith checkLeaf (fun _ _ => false) shardTree spec.expectedCtx bound)
        (checkRefutationShardWithSpecs checkLeaf shardTree spec.expectedCtx bound
          sortedSpecs spec.level)
    | none => false

/-! ### Backward-Compatible `LeafReason` Specializations -/

def checkNode (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  checkRefutationTreeWith checkLeaf (fun _ _ => false) tree ctx bound

def checkCert (tree : CertTree) (bound : Nat) : Bool :=
  checkRefutationTree checkLeaf tree bound

def checkSkeletonNodeSorted (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) : Bool :=
  checkRefutationSkeletonSorted checkLeaf tree ctx bound specs

def checkSkeletonNode (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : List ShardSpec) : Bool :=
  checkSkeletonNodeSorted tree ctx bound (sortShardSpecs specs)

def checkShardTree (tree : CertTree) (ctx : BranchCtx) (bound : Nat) : Bool :=
  checkNode tree ctx bound

def checkShardTreeWithSpecs (tree : CertTree) (ctx : BranchCtx) (bound : Nat)
    (specs : Array ShardSpec) (level : Nat) : Bool :=
  checkRefutationShardWithSpecs checkLeaf tree ctx bound specs level

def checkShardedCert (root : CertTree) (bound : Nat)
    (specs : List ShardSpec) (shards : String → Option CertTree) : Bool :=
  checkShardedRefutationTree checkLeaf root bound specs shards

end UALBF.Certificate
