import Quasiperfect.Kernel.Core
import Quasiperfect.Kernel.Div3Omega8Core
import Quasiperfect.Kernel.SigmaSmoothnessCore
import Quasiperfect.Kernel.Div15Omega20Core

/-!
# Native Lean 4 Search & Shard-Partitioning Drivers (Non-TCB)

Total, bounded-fuel search and shard-partitioning drivers for active certificate
families on `main`, each self-verifying every synthesized artifact against the
exact `Quasiperfect/Kernel/` boolean checker before returning:

1. **Bounded `N ≤ B` (`BoundBundle`)**: DFS over `BranchCtx` (`Quasiperfect.Kernel.Core`)
   with shard partitioning verified by `checkShardTree` and `checkSkeletonNode`.
2. **`P^+(σ(N))` Smoothness (`SigmaSmoothnessBundle`)**: binary-tree shard
   partitioning verified by `SigmaSmoothness281.checkOddTree` / `checkOddCandidate`.
3. **`3 ∣ N, ω(N) = 7` (`Div3Omega8Bundle`)**: reflective `Div3Cert` search and
   shard partitioning verified by `Div3Omega8.checkConditionalShardTree` and
   `Div3Omega8.checkConditionalSkeletonNode`.
4. **`15 ∣ N, Ω(N) = 20` (`Div15Omega20Bundle`)**: mod-24 quadratic-bracket shard
   partitioning verified by `Div15Omega20.checkDiv15Omega20`.

All functions are strictly total (zero `partial`, zero `unsafe`, zero `sorry`)
and zero-Mathlib.
-/

namespace Search.CertSearch

/-! ### Part 1: Bounded `N ≤ B` Search & Shard Partitioner (`Bound10Cert*` Family) -/

section BoundFamily

open UALBF.Certificate

/-- A single verified shard for a bounded `N ≤ B` proof tree. -/
structure BoundShard where
  shardId : String
  ctx : BranchCtx
  tree : CertTree
  deriving Repr

/-- Complete self-verified bounded `N ≤ B` sharded certificate bundle. -/
structure BoundBundle where
  bound : Nat
  skeleton : CertTree
  shards : List BoundShard
  deriving Repr

/-- Try fast verified leaf refutations in priority order for `(ctx, bound)`. -/
def tryBoundLeaf (ctx : BranchCtx) (bound : Nat) : Option LeafReason := Id.run do
  let candidates : List LeafReason := [
    .targetBound,
    .touchardMod24 none,
    .abundancyOverflow,
    .suffixCongruence,
    .directCheck none,
    .lastPrimeDiscriminant,
    .singlePrimeQuadratic,
    .abundancyTailBound 0,
    .abundancyTailBound 1,
    .abundancyTailBound 2,
    .abundancyTailBound 3,
    .abundancyTailBound 4,
    .abundancyTailBound 5,
    .abundancyTailBound 6
  ]
  for r in candidates do
    if checkLeaf r ctx bound then
      return some r
  for (p, e) in ctx.exactVals do
    let rMod8 := LeafReason.mod8ExpBound p e
    if checkLeaf rMod8 ctx bound then
      return some rMod8
    let rMod3 := LeafReason.sieveMod3 p e
    if checkLeaf rMod3 ctx bound then
      return some rMod3
    let rMod5 := LeafReason.sieveMod5 p e
    if checkLeaf rMod5 ctx bound then
      return some rMod5
  return none

/-- Find the smallest odd prime `p ≥ start` not already in `ctx.exactVals` or `ctx.excluded`. -/
def nextUnassignedPrimeAux (ctx : BranchCtx) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, p =>
    if isPrimeBool p && Nat.beq (Nat.mod p 2) 1 &&
       !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => Nat.beq q p)) then
      some p
    else
      nextUnassignedPrimeAux ctx fuel (p + 2)

def nextUnassignedPrime (ctx : BranchCtx) : Option Nat :=
  let m := nextOdd (max 3 ctx.minPrime)
  nextUnassignedPrimeAux ctx 256 m

/-- Collect all unassigned odd primes in `[m, pMax]` for `splitMinPrime`. -/
def unassignedPrimesInRangeAux (ctx : BranchCtx) (pMax : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, p =>
    if p > pMax then []
    else
      let rest := unassignedPrimesInRangeAux ctx pMax fuel (p + 2)
      if isPrimeBool p && Nat.beq (Nat.mod p 2) 1 &&
         !ctx.hasExactPrime p && !(ctx.excluded.any (fun q => Nat.beq q p)) then
        p :: rest
      else
        rest

/-- Total bounded-fuel DFS synthesizer for `CertTree` refuting all QPNs `N ≤ bound`
    under context `ctx`. -/
def searchBoundTree : Nat → BranchCtx → Nat → Option CertTree
  | 0, ctx, bound =>
    match tryBoundLeaf ctx bound with
    | some r => some (.leaf r)
    | none => none
  | fuel + 1, ctx, bound =>
    match tryBoundLeaf ctx bound with
    | some r => some (.leaf r)
    | none =>
      match ctx.higherDivs with
      | (p, k) :: _ =>
        let e := k / 2
        match searchBoundTree fuel (ctx.withExact p e) bound,
              searchBoundTree fuel (ctx.withHigher p e) bound with
        | some tEq, some tHi =>
          some (.splitPrimePower p e (.leaf .targetBound) tEq tHi)
        | _, _ => none
      | [] =>
        match nextUnassignedPrime ctx with
        | none => none
        | some p =>
          -- Try `splitMinPrime p` first when `tail` closes immediately by abundancy/targetBound
          let noMoreCtx := ctx.withFixedSuffix 1
          let tailCtx := ctx.withMinPrime (p + 1)
          match tryBoundLeaf noMoreCtx bound, tryBoundLeaf tailCtx bound with
          | some rNo, some rTail =>
            match searchBoundTree fuel (ctx.withMinPrimeChoice p) bound with
            | some childTree =>
              some (.splitMinPrime p (.leaf rNo) [(p, childTree)] (.leaf rTail))
            | none => none
          | _, _ =>
            match searchBoundTree fuel (ctx.withExcluded p) bound,
                  searchBoundTree fuel (ctx.withExact p 1) bound,
                  searchBoundTree fuel (ctx.withHigher p 1) bound with
            | some tNot, some tEq, some tHi =>
              some (.splitPrimePower p 1 tNot tEq tHi)
            | _, _, _ => none

/-- Format zero-padded 6-digit shard ID `shard_000000`. -/
def formatShardId (idx : Nat) : String :=
  let s := toString idx
  let pad := String.ofList (List.replicate (6 - s.length) '0')
  s!"shard_{pad}{s}"

/-- Partition a verified `CertTree` at `splitDepth` into a skeleton and leaf shards. -/
def partitionBoundAux : Nat → CertTree → BranchCtx → Nat →
    (CertTree × List BoundShard × Nat)
  | 0, tree, ctx, nextIdx =>
    match tree with
    | UALBF.Kernel.RefutationTree.leaf _ => (tree, [], nextIdx)
    | _ =>
      let sid := formatShardId nextIdx
      (CertTree.shardRef sid, [{ shardId := sid, ctx := ctx, tree := tree }], nextIdx + 1)
  | d + 1, tree, ctx, nextIdx =>
    match tree with
    | UALBF.Kernel.RefutationTree.splitPrimePower p e notDiv exact higher pCert =>
      if ctx.hasHigherDiv p (Nat.mul 2 e) then
        let (eq', s1, i1) := partitionBoundAux d exact (ctx.withExact p e) nextIdx
        let (hi', s2, i2) := partitionBoundAux d higher (ctx.withHigher p e) i1
        (UALBF.Kernel.RefutationTree.splitPrimePower p e notDiv eq' hi' pCert, s1 ++ s2, i2)
      else
        let (nd', s0, i0) := partitionBoundAux d notDiv (ctx.withExcluded p) nextIdx
        let (eq', s1, i1) := partitionBoundAux d exact (ctx.withExact p 1) i0
        let (hi', s2, i2) := partitionBoundAux d higher (ctx.withHigher p 1) i1
        (UALBF.Kernel.RefutationTree.splitPrimePower p e nd' eq' hi' pCert, s0 ++ s1 ++ s2, i2)
    | UALBF.Kernel.RefutationTree.splitMinPrime pMax noMore children tail =>
      let (ch', sCh, iCh) := children.foldl
        (fun (accCh, accS, idx) (p, c) =>
          let (c', s', idx') := partitionBoundAux d c (ctx.withMinPrimeChoice p) idx
          (accCh ++ [(p, c')], accS ++ s', idx'))
        ([], [], nextIdx)
      let (tail', sT, iT) := partitionBoundAux d tail (ctx.withMinPrime (pMax + 1)) iCh
      (UALBF.Kernel.RefutationTree.splitMinPrime pMax noMore ch' tail', sCh ++ sT, iT)
    | _ => (tree, [], nextIdx)

/-- Synthesize, partition, and self-verify a sharded `BoundBundle` for `N ≤ bound`. -/
def synthesizeBoundBundle (bound : Nat) (splitDepth : Nat := 2) (fuel : Nat := 24) :
    Option BoundBundle :=
  match searchBoundTree fuel BranchCtx.root bound with
  | none => none
  | some fullTree =>
    let (skel, rawShards, _) := partitionBoundAux splitDepth fullTree BranchCtx.root 0
    -- Ensure at least one shard if the entire tree was a single split or shallow tree
    let (finalSkel, finalShards) :=
      if rawShards.isEmpty then
        (CertTree.shardRef (formatShardId 0),
         [{ shardId := formatShardId 0, ctx := BranchCtx.root, tree := fullTree }])
      else
        (skel, rawShards)
    let specs : List ShardSpec := finalShards.map fun sh =>
      { shardId := sh.shardId, file := "", sha256 := "", expectedCtx := sh.ctx }
    let skelOk := checkSkeletonNode finalSkel BranchCtx.root bound specs
    let shardsOk := finalShards.all fun sh => checkShardTree sh.tree sh.ctx bound
    if skelOk && shardsOk then
      some { bound := bound, skeleton := finalSkel, shards := finalShards }
    else
      none

end BoundFamily

/-! ### Part 2: `P^+(σ(N))` Smoothness Shard Partitioner (`SigmaSmoothness281Cert*` Family) -/

section SigmaSmoothnessFamily

open UALBF.QPN.SigmaSmoothness281

/-- A single verified binary-tree odd-range shard for `SigmaSmoothness281`. -/
structure SigmaShard where
  index : Nat
  lo : Nat
  depth : Nat
  deriving Repr

/-- Complete self-verified `SigmaSmoothness281` sharded bundle. -/
structure SigmaSmoothnessBundle where
  rs : List Nat
  lo : Nat
  totalDepth : Nat
  shardDepth : Nat
  smallPrefix : List Nat
  shards : List SigmaShard
  deriving Repr

/-- Partition `[lo, lo + 2 * 2^totalDepth)` into `2^(totalDepth - shardDepth)` shards of
    depth `shardDepth` and self-verify every shard against `checkOddTree` and
    `checkOddCandidate`. -/
def synthesizeSigmaSmoothnessBundle (rs : List Nat := R281) (lo : Nat := 17)
    (totalDepth : Nat := 5) (shardDepth : Nat := 3)
    (smallPrefix : List Nat := [3, 5, 7, 11, 13]) : Option SigmaSmoothnessBundle :=
  let effShardDepth := Nat.min shardDepth totalDepth
  let numShards := Nat.shiftLeft 1 (totalDepth - effShardDepth)
  let step := Nat.shiftLeft 1 (effShardDepth + 1)
  let shards : List SigmaShard := (List.range numShards).map fun i =>
    { index := i, lo := lo + i * step, depth := effShardDepth }
  let prefixOk := smallPrefix.all (checkOddCandidate rs)
  let shardsOk := shards.all fun sh => checkOddTree rs sh.lo sh.depth
  if prefixOk && shardsOk then
    some {
      rs := rs
      lo := lo
      totalDepth := totalDepth
      shardDepth := effShardDepth
      smallPrefix := smallPrefix
      shards := shards
    }
  else
    none

end SigmaSmoothnessFamily

/-! ### Part 3: `3 ∣ N, ω(N) = 7` Search & Shard Partitioner (`Div3Omega8Cert*` Family) -/

section Div3Omega8Family

open UALBF.QPN.Div3Omega8

/-- A single verified shard for `Div3Omega8`. -/
structure Div3Shard where
  shardId : String
  state : PartitionState
  tree : Div3Cert
  deriving Repr

/-- Complete self-verified `Div3Omega8` sharded certificate bundle. -/
structure Div3Omega8Bundle where
  rootState : PartitionState
  allowFermat : Bool
  skeleton : Div3Cert
  shards : List Div3Shard
  deriving Repr

/-- Collect the first `k` primes strictly greater than `lo` in increasing order. -/
def nextPrimesGtAux : Nat → Nat → Nat → List Nat
  | _, 0, _ => []
  | 0, _, _ => []
  | fuel + 1, rem, cur =>
    if isPrimeBool cur then
      cur :: nextPrimesGtAux fuel (rem - 1) (cur + 2)
    else
      nextPrimesGtAux fuel rem (cur + 2)

def nextPrimesGt (lo count : Nat) : List Nat :=
  let start := if lo % 2 == 0 then lo + 1 else lo + 2
  nextPrimesGtAux 512 count start

/-- Try fast verified `Div3Omega8` leaves for `st`. -/
def tryDiv3Leaf (allowFermat : Bool) (st : PartitionState) : Option Div3Cert := Id.run do
  let simpleLeaves : List LeafReason := [
    .abundant,
    .tailStarvation,
    .eulerCeiling,
    .omegaCeiling,
    .touchardMod24,
    .oddSpecialFactors
  ]
  for r in simpleLeaves do
    if checkLeaf r st then
      return some (Div3Cert.leaf r)
  if st.rem > 0 then
    let qs := nextPrimesGt st.lastP st.rem
    if qs.length == st.rem then
      let maxQ := qs.foldl Nat.max st.lastP
      let rStarve := LeafReason.abundancyStarvation qs (maxQ + 1)
      if checkLeaf rStarve st then
        return some (Div3Cert.leaf rStarve)
  if allowFermat && checkFermatHighExpState st then
    return some Div3Cert.assumeNotFermatHighExp
  return none

/-- Total bounded-fuel DFS synthesizer for `Div3Cert` from `st`. -/
def searchDiv3Tree : Nat → Bool → PartitionState → Option Div3Cert
  | 0, allowFermat, st => tryDiv3Leaf allowFermat st
  | fuel + 1, allowFermat, st =>
    match tryDiv3Leaf allowFermat st with
    | some leafCert => some leafCert
    | none =>
      if st.rem == 0 then
        none
      else
        let nextPs := nextPrimesGt st.lastP 1
        match nextPs with
        | [p] =>
          let eInit := minExpForDiv3 p
          let childSt : PartitionState := {
            entries := { p := p, e := eInit, fixed := false } :: st.entries
            lastP := p
            rem := st.rem - 1
          }
          let tailSt : PartitionState := { st with lastP := p }
          match searchDiv3Tree fuel allowFermat childSt,
                searchDiv3Tree fuel allowFermat tailSt with
          | some cChild, some cTail =>
            some (Div3Cert.branchNext [(p, eInit, [], cChild)] (p + 1) cTail)
          | _, _ => none
        | _ => none

/-- Default representative `Div3Omega8` root state (`3^4 ‖ N`, `lastP = 13`, `rem = 6`)
    that synthesizes a multi-branch sharded `Div3Cert` rapidly in memory. -/
def defaultDiv3RootState : PartitionState :=
  { entries := [{ p := 3, e := 4, fixed := true }], lastP := 13, rem := 6 }

/-- Synthesize, partition, and self-verify a `Div3Omega8Bundle`. -/
def synthesizeDiv3Omega8Bundle (rootState : PartitionState := defaultDiv3RootState)
    (allowFermat : Bool := true) (splitDepth : Nat := 1) (fuel : Nat := 8) :
    Option Div3Omega8Bundle :=
  match searchDiv3Tree fuel allowFermat rootState with
  | none => none
  | some fullTree =>
    let (skel, shards) : (Div3Cert × List Div3Shard) :=
      match splitDepth, fullTree with
      | _ + 1, UALBF.Kernel.RefutationTree.branchNext [(p, eInit, wits, cChild)] T cTail =>
        let childSt : PartitionState := {
          entries := { p := p, e := eInit, fixed := false } :: rootState.entries
          lastP := p
          rem := rootState.rem - 1
        }
        let tailSt : PartitionState := { rootState with lastP := T - 1 }
        let sk := Div3Cert.branchNext [(p, eInit, wits, Div3Cert.shardRef "div3_shard_0")] T
          (Div3Cert.shardRef "div3_shard_1")
        (sk, [
          { shardId := "div3_shard_0", state := childSt, tree := cChild },
          { shardId := "div3_shard_1", state := tailSt, tree := cTail }
        ])
      | _, _ =>
        (Div3Cert.shardRef "div3_shard_0",
         [{ shardId := "div3_shard_0", state := rootState, tree := fullTree }])
    let specs : List ShardSpec := shards.map fun sh =>
      { shardId := sh.shardId, expectedState := sh.state }
    let skelOk :=
      if allowFermat then checkConditionalSkeletonNode skel rootState specs
      else checkSkeletonNode skel rootState specs
    let shardsOk := shards.all fun sh =>
      if allowFermat then checkConditionalShardTree sh.tree sh.state
      else checkShardTree sh.tree sh.state
    if skelOk && shardsOk then
      some {
        rootState := rootState
        allowFermat := allowFermat
        skeleton := skel
        shards := shards
      }
    else
      none

end Div3Omega8Family

/-! ### Part 4: `15 ∣ N, Ω(N) = 20` Shard Partitioner (`Div15Omega20Cert*` Family) -/

section Div15Omega20Family

open UALBF.QPN.Div15Omega20

/-- A single verified shard check for `Div15Omega20`. -/
structure Div15Shard where
  index : Nat
  name : String
  check : Div15Omega20Check
  deriving Repr

/-- Complete self-verified `Div15Omega20` sharded bundle. -/
structure Div15Omega20Bundle where
  shards : List Div15Shard
  deriving Repr

/-- Construct and self-verify a representative `Div15Omega20` sharded bundle of
    quadratic-bracket checks targeting `UALBF.QPN.Div15Omega20.checkDiv15Omega20`. -/
def synthesizeDiv15Omega20Bundle (p4Values : List Nat := [473, 479, 497, 503]) :
    Option Div15Omega20Bundle :=
  let shards : List Div15Shard := (List.range p4Values.length).zipWith (fun idx p4 =>
    let p4sq := p4 * p4
    let s4 := p4sq + p4 + 1
    let N6 := N5_167_449 * p4sq
    let S6 := S5_167_449 * s4
    { index := idx
      name := s!"quad_p4_{p4}"
      check := .quadNoRoot N6 S6 }) p4Values
  if !shards.isEmpty && shards.all (fun sh => checkDiv15Omega20 sh.check) then
    some { shards := shards }
  else
    none

end Div15Omega20Family

end Search.CertSearch
