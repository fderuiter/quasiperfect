import Quasiperfect.Kernel.SmoothnessStraddleCore
import Quasiperfect.Kernel.SecondLargestCore

/-!
# Native Lean 4 Smoothness-Straddle & Second-Largest Search Drivers (Non-TCB)

Total, bounded-fuel native Lean 4 search and prefix-shard partitioning drivers for:
1. **Smoothness-Straddle (`SmoothnessBundle`)** targeting
   `Quasiperfect/Kernel/SmoothnessStraddleCore.lean` (`Smoothness97Cert*`, `Smoothness101Cert*`)
2. **Second-Largest Prime Factor (`SecondLargestBundle`)** targeting
   `Quasiperfect/Kernel/SecondLargestCore.lean` (`SecondLargest53Cert*`, `SecondLargest67Cert*`)

Every synthesized bundle self-verifies:
- `checkOddPrimePool B primes = true`
- `checkSmoothnessSkeleton` / `checkSecondLargestSkeleton` = `true`
- `checkSmoothnessShard` / `checkSecondLargestShard` = `true` on every shard

Strictly outside the TCB, zero `partial`, zero `unsafe`, zero `sorry`, zero Mathlib.
-/

namespace Search.SmoothnessSearch

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

/-! ### Part 1: Shared Odd-Prime Pool, Balanced BTree, and Exponent-Gap Witness Helpers -/

/-- Generate all odd primes strictly less than `B` in strictly increasing order. -/
def oddPrimesBelowAux (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, x =>
    if x >= B then []
    else
      let rest := oddPrimesBelowAux B fuel (x + 2)
      if isPrimeBool x then x :: rest else rest

def oddPrimesBelow (B : Nat) : List Nat :=
  if B <= 3 then [] else oddPrimesBelowAux B ((B - 2) / 2 + 1) 3

/-- Build a balanced `BTree α` from a key-sorted list of `(Nat × α)` pairs. -/
def buildBalancedBTreeAux {α : Type} : Nat → List (Nat × α) → BTree α
  | 0, _ => .empty
  | _, [] => .empty
  | fuel + 1, xs =>
    let mid := xs.length / 2
    let left := xs.take mid
    match xs.drop mid with
    | [] => .empty
    | (k, v) :: right =>
      .node k v (buildBalancedBTreeAux fuel left) (buildBalancedBTreeAux fuel right)

def buildBalancedBTree {α : Type} (kvs : List (Nat × α)) : BTree α :=
  let sorted := (kvs.toArray.qsort (fun a b => a.1 < b.1)).toList
  buildBalancedBTreeAux (sorted.length + 1) sorted

/-- Find an `ExpWitness` ruling out `p^e ‖ N` for `SmoothnessStraddle` / `SecondLargest`. -/
def findExpWitness (has3 : Bool) (primesInS : List Nat) (p e : Nat) : Option ExpWitness := Id.run do
  if checkExpWitness has3 primesInS p e .mod8 then
    return some .mod8
  if checkExpWitness has3 primesInS p e .mod3 then
    return some .mod3
  for q in primesInS do
    let w := ExpWitness.coprime q
    if checkExpWitness has3 primesInS p e w then
      return some w
  let smallCattaneo : List Nat := [5, 7, 13, 23, 29, 31, 37, 47, 53, 61, 71, 79]
  for r in smallCattaneo do
    let w := ExpWitness.primeMod8 r
    if checkExpWitness has3 primesInS p e w then
      return some w
  return none

/-- Find the smallest `eNext ≥ eStart` (stepping by 2) collecting valid `ExpWitness`
    for every skipped intermediate exponent. -/
def advanceExpWithWitsAux (has3 : Bool) (primesInS : List Nat) (p : Nat) :
    Nat → Nat → List ExpWitness → (Nat × List ExpWitness)
  | 0, cur, revWits => (cur, revWits.reverse)
  | fuel + 1, cur, revWits =>
    match findExpWitness has3 primesInS p cur with
    | some w => advanceExpWithWitsAux has3 primesInS p fuel (cur + 2) (w :: revWits)
    | none => (cur, revWits.reverse)

/-- Pick the first unfixed entry index in `entries` to split. -/
def firstUnfixedIdx (entries : List UALBF.QPN.ReflectiveCertCore.Entry) : Option Nat := Id.run do
  let mut idx := 0
  for ent in entries do
    if !ent.fixed then
      return some idx
    idx := idx + 1
  return none

/-- Find a proper divisor `1 < d < n` for composite `n`. -/
def findSmallDivisorAux (n : Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, d =>
    if d * d > n then none
    else if n % d == 0 then some d
    else findSmallDivisorAux n fuel (d + 2)

def findSmallDivisor (n : Nat) : Option Nat :=
  if n % 2 == 0 && n > 2 then some 2
  else findSmallDivisorAux n 1024 3

/-! ### Part 2: Smoothness-Straddle Solver & Shard Driver (`Smoothness97Cert*` Family) -/

/-- Verified shard for `SmoothnessStraddle`. -/
structure SmoothnessShard where
  shardId : Nat
  state : ShardState
  certs : BTree SubsetStraddleCert
  leafCount : Nat
  deriving Repr

/-- Complete self-verified `SmoothnessStraddle` sharded bundle. -/
structure SmoothnessBundle where
  boundB : Nat
  primes : List Nat
  splitDepth : Nat
  fuel : Nat
  shards : List SmoothnessShard
  deriving Repr

/-- Synthesize a `StraddleTree` refuting `entries` within `fuel`. -/
def solveStraddleTree (has3 : Bool) (chosen : List Nat)
    (entries : List UALBF.QPN.ReflectiveCertCore.Entry) : Nat → Option StraddleTree
  | 0 => none
  | fuel + 1 =>
    if checkStraddle has3 chosen entries 1 StraddleTree.starve then
      some StraddleTree.starve
    else if checkStraddle has3 chosen entries 1 StraddleTree.overflow then
      some StraddleTree.overflow
    else if checkStraddle has3 chosen entries 1 StraddleTree.omegaCeiling then
      some StraddleTree.omegaCeiling
    else
      match firstUnfixedIdx entries with
      | none => none
      | some idx =>
        match getEntry? idx entries with
        | none => none
        | some ent =>
          let (nextE, gapWits) := advanceExpWithWitsAux has3 chosen ent.p 8 (ent.e + 2) []
          let loEntries := updateEntry idx ent.e true entries
          let hiEntries := updateEntry idx nextE false entries
          match solveStraddleTree has3 chosen loEntries fuel,
                solveStraddleTree has3 chosen hiEntries fuel with
          | some loT, some hiT =>
            some (StraddleTree.split idx nextE gapWits loT hiT)
          | _, _ => none

/-- Build a `SubsetStraddleCert` for a surviving smoothness leaf. -/
def solveSmoothnessLeaf (has3 v3Fixed4 v7Fixed2 : Bool) (chosen : List Nat) (fuel : Nat) :
    Option SubsetStraddleCert :=
  let initExps : List (Nat × List ExpWitness) := chosen.map fun p =>
    if p == 3 then
      if v3Fixed4 then (4, []) else (12, [])
    else if p == 7 && !has3 then
      if v7Fixed2 then (2, []) else (4, [])
    else
      (minExpFor has3 p, [])
  match buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen initExps with
  | none => none
  | some entries =>
    match solveStraddleTree has3 chosen entries fuel with
    | none => none
    | some t => some { initExps := initExps, tree := t }

/-- Enumerate prefix shard states down to `depth` matching `checkSmoothnessSkeletonAux`. -/
def collectSmoothnessShardsAux :
    Nat → List Nat → Nat → Nat → Nat → List Nat → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List ShardState
  | depth, rest, sufNum, sufDen, remLen, chosen, has3, has5, v3Fixed4, v7Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let eulerPruned := cond has3 (isEulerCeilingExceeded true eNum eDen)
      (cond no3 (isEulerCeilingExceeded false eNum eDen) false)
    let starvePruned := Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen))
    let maxCount := Nat.add count remLen
    let omegaPruned :=
      cond has3 (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
        (cond no3
          (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
            (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
          false)
    if eulerPruned || starvePruned || omegaPruned || isEarlyOverflow lNum lDen then
      []
    else
      match depth with
      | 0 =>
        [{ restPrimes := rest, chosen := chosen,
           has3 := has3, has5 := has5, v3Fixed4 := v3Fixed4, v7Fixed2 := v7Fixed2,
           count := count, eNum := eNum, eDen := eDen, uNum := uNum, uDen := uDen,
           lNum := lNum, lDen := lDen, mask := mask, bit := bit }]
      | d + 1 =>
        match rest with
        | [] => []
        | p :: ps =>
          let pm1 := p - 1
          let nextSufNum := sufNum / p
          let nextSufDen := sufDen / pm1
          let nextRemLen := remLen - 1
          let nextBit := bit * 2
          let nextMask := mask + bit
          let nextCount := count + 1
          let nextENum := eNum * p
          let nextEDen := eDen * pm1
          if p == 3 then
            collectSmoothnessShardsAux d ps nextSufNum nextSufDen nextRemLen
              (3 :: chosen) true has5 true false nextCount nextENum nextEDen
              (uNum * SIGMA_3_4) (uDen * POW_3_4) (lNum * SIGMA_3_4) (lDen * POW_3_4)
              nextMask nextBit ++
            collectSmoothnessShardsAux d ps nextSufNum nextSufDen nextRemLen
              (3 :: chosen) true has5 false false nextCount nextENum nextEDen
              (uNum * 3) (uDen * 2) (lNum * SIGMA_3_12) (lDen * POW_3_12)
              nextMask nextBit ++
            collectSmoothnessShardsAux d ps nextSufNum nextSufDen nextRemLen
              chosen false has5 false false count eNum eDen uNum uDen lNum lDen mask nextBit
          else if p == 7 && !has3 then
            collectSmoothnessShardsAux d ps nextSufNum nextSufDen nextRemLen
              (7 :: chosen) false has5 v3Fixed4 true nextCount nextENum nextEDen
              (uNum * SIGMA_7_2) (uDen * POW_7_2) (lNum * SIGMA_7_2) (lDen * POW_7_2)
              nextMask nextBit ++
            collectSmoothnessShardsAux d ps nextSufNum nextSufDen nextRemLen
              (7 :: chosen) false has5 v3Fixed4 false nextCount nextENum nextEDen
              (uNum * 7) (uDen * 6) (lNum * SIGMA_7_4) (lDen * POW_7_4)
              nextMask nextBit ++
            collectSmoothnessShardsAux d ps nextSufNum nextSufDen nextRemLen
              chosen false has5 v3Fixed4 false count eNum eDen uNum uDen lNum lDen mask nextBit
          else
            let forbidden := (p == 11 && v3Fixed4) || (p == 19 && v7Fixed2)
            let inc :=
              if forbidden then []
              else
                let e0 := minExpFor has3 p
                let powP := Nat.pow p e0
                let sigP := (powP * p - 1) / pm1
                collectSmoothnessShardsAux d ps nextSufNum nextSufDen nextRemLen
                  (p :: chosen) has3 (has5 || p == 5) v3Fixed4 v7Fixed2
                  nextCount nextENum nextEDen (uNum * p) (uDen * pm1)
                  (lNum * sigP) (lDen * powP) nextMask nextBit
            inc ++
            collectSmoothnessShardsAux d ps nextSufNum nextSufDen nextRemLen
              chosen has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask nextBit

/-- Solve all surviving leaves under a single `SmoothnessStraddle` shard state. -/
def solveSmoothnessShardLeaves (fuel : Nat) (st : ShardState) :
    Option (List (Nat × SubsetStraddleCert)) :=
  let leaves := collectSmoothnessShardsAux st.restPrimes.length st.restPrimes
    (prodList st.restPrimes) (prodPredList st.restPrimes) st.restPrimes.length
    st.chosen st.has3 st.has5 st.v3Fixed4 st.v7Fixed2 st.count
    st.eNum st.eDen st.uNum st.uDen st.lNum st.lDen st.mask st.bit
  leaves.foldlM (fun acc leafSt =>
    match solveSmoothnessLeaf leafSt.has3 leafSt.v3Fixed4 leafSt.v7Fixed2 leafSt.chosen fuel with
    | none => none
    | some sc => some ((leafKey leafSt.mask leafSt.v3Fixed4 leafSt.v7Fixed2, sc) :: acc)) []

/-- Synthesize, partition, and self-verify a `SmoothnessBundle` for `P^+(N) ≥ B`. -/
def synthesizeSmoothnessBundle (B : Nat := 31) (splitDepth : Nat := 2) (fuel : Nat := 10) :
    Option SmoothnessBundle :=
  let primes := oddPrimesBelow B
  if !checkOddPrimePool B primes then
    none
  else
    let effDepth := Nat.min splitDepth primes.length
    let states := collectSmoothnessShardsAux effDepth primes (prodList primes)
      (prodPredList primes) primes.length [] false false false false 0 1 1 1 1 1 1 0 1
    let specs : List SmoothnessShardSpec :=
      (List.range states.length).zipWith (fun i st => ⟨i, st⟩) states
    if !checkSmoothnessSkeleton primes effDepth specs then
      none
    else
      let solvedOpt : Option (List SmoothnessShard) :=
        specs.foldlM (fun acc sp =>
          match solveSmoothnessShardLeaves fuel sp.state with
          | none => none
          | some kvs =>
            let tree := buildBalancedBTree kvs
            if checkSmoothnessShard fuel sp.state tree then
              some (acc ++ [{ shardId := sp.shardId, state := sp.state,
                               certs := tree, leafCount := kvs.length }])
            else
              none) []
      match solvedOpt with
      | none => none
      | some shards =>
        some { boundB := B, primes := primes, splitDepth := effDepth, fuel := fuel, shards := shards }

/-! ### Part 3: Second-Largest Prime Factor Solver & Shard Driver (`SecondLargest53Cert*` Family) -/

/-- Verified shard for `SecondLargest`. -/
structure SecondLargestShard where
  shardId : Nat
  state : ShardState
  certs : BTree SecondLargestSubsetCert
  leafCount : Nat
  deriving Repr

/-- Complete self-verified `SecondLargest` sharded bundle. -/
structure SecondLargestBundle where
  boundB : Nat
  p1Min : Nat
  starveNum : Nat
  starveDen : Nat
  primes : List Nat
  splitDepth : Nat
  fuel : Nat
  shards : List SecondLargestShard
  deriving Repr

/-- Enumerate prefix shard states for `SecondLargest` down to `depth`. -/
def collectSecondLargestShardsAux (p1Min starveNum starveDen : Nat) :
    Nat → List Nat → Nat → Nat → Nat → List Nat → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List ShardState
  | depth, rest, sufNum, sufDen, remLen, chosen, has3, has5, has7, has11, has19, v3Fixed4, v7Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && Nat.blt 3 p1Min && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && Nat.blt 5 p1Min && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let no7 := !has7 && Nat.blt 7 p1Min && match rest with | [] => true | p :: _ => Nat.blt 7 p
    let eulerPruned := isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19 eNum eDen
    let starvePruned := Nat.ble (starveDen * (uNum * sufNum)) (starveNum * (uDen * sufDen))
    let maxCount := count + remLen + 1
    let omegaPruned :=
      cond has3
        (cond no5 (Nat.blt maxCount 8)
          (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
        (cond no3
          (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
            (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
          false)
    if eulerPruned || starvePruned || omegaPruned || isSmallCofactorOverflow lNum lDen then
      []
    else
      match depth with
      | 0 =>
        [{ restPrimes := rest, chosen := chosen,
           has3 := has3, has5 := has5, v3Fixed4 := v3Fixed4, v7Fixed2 := v7Fixed2,
           count := count, eNum := eNum, eDen := eDen, uNum := uNum, uDen := uDen,
           lNum := lNum, lDen := lDen, mask := mask, bit := bit }]
      | d + 1 =>
        match rest with
        | [] => []
        | p :: ps =>
          let pm1 := p - 1
          let nextSufNum := sufNum / p
          let nextSufDen := sufDen / pm1
          let nextRemLen := remLen - 1
          let nextBit := bit * 2
          let nextMask := mask + bit
          let nextCount := count + 1
          let nextENum := eNum * p
          let nextEDen := eDen * pm1
          if p == 3 then
            collectSecondLargestShardsAux p1Min starveNum starveDen d ps nextSufNum nextSufDen nextRemLen
              (3 :: chosen) true has5 has7 has11 has19 true false nextCount nextENum nextEDen
              (uNum * SIGMA_3_4) (uDen * POW_3_4) (lNum * SIGMA_3_4) (lDen * POW_3_4)
              nextMask nextBit ++
            collectSecondLargestShardsAux p1Min starveNum starveDen d ps nextSufNum nextSufDen nextRemLen
              (3 :: chosen) true has5 has7 has11 has19 false false nextCount nextENum nextEDen
              (uNum * 3) (uDen * 2) (lNum * SIGMA_3_12) (lDen * POW_3_12)
              nextMask nextBit ++
            collectSecondLargestShardsAux p1Min starveNum starveDen d ps nextSufNum nextSufDen nextRemLen
              chosen false has5 has7 has11 has19 false false count eNum eDen uNum uDen lNum lDen mask nextBit
          else if p == 7 && !has3 then
            collectSecondLargestShardsAux p1Min starveNum starveDen d ps nextSufNum nextSufDen nextRemLen
              (7 :: chosen) false has5 true has11 has19 v3Fixed4 true nextCount nextENum nextEDen
              (uNum * SIGMA_7_2) (uDen * POW_7_2) (lNum * SIGMA_7_2) (lDen * POW_7_2)
              nextMask nextBit ++
            collectSecondLargestShardsAux p1Min starveNum starveDen d ps nextSufNum nextSufDen nextRemLen
              (7 :: chosen) false has5 true has11 has19 v3Fixed4 false nextCount nextENum nextEDen
              (uNum * 7) (uDen * 6) (lNum * SIGMA_7_4) (lDen * POW_7_4)
              nextMask nextBit ++
            collectSecondLargestShardsAux p1Min starveNum starveDen d ps nextSufNum nextSufDen nextRemLen
              chosen false has5 false has11 has19 v3Fixed4 false count eNum eDen uNum uDen lNum lDen mask nextBit
          else
            let forbidden := (p == 11 && v3Fixed4) || (p == 19 && v7Fixed2)
            let inc :=
              if forbidden then []
              else
                let e0 := minExpFor has3 p
                let powP := Nat.pow p e0
                let sigP := (powP * p - 1) / pm1
                collectSecondLargestShardsAux p1Min starveNum starveDen d ps nextSufNum nextSufDen nextRemLen
                  (p :: chosen) has3 (has5 || p == 5) (has7 || p == 7)
                  (has11 || p == 11) (has19 || p == 19) v3Fixed4 v7Fixed2
                  nextCount nextENum nextEDen (uNum * p) (uDen * pm1)
                  (lNum * sigP) (lDen * powP) nextMask nextBit
            inc ++
            collectSecondLargestShardsAux p1Min starveNum starveDen d ps nextSufNum nextSufDen nextRemLen
              chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask nextBit

/-- Synthesize a `SecondLargestTree` refuting `entries` within `fuel`. -/
def solveSecondLargestTree (p1Min starveNum starveDen : Nat) (has3 : Bool) (chosen : List Nat)
    (entries : List UALBF.QPN.ReflectiveCertCore.Entry) : Nat → Option SecondLargestTree
  | 0 => none
  | fuel + 1 =>
    if checkSecondLargestTree p1Min starveNum starveDen has3 chosen entries 1 SecondLargestTree.starve then
      some SecondLargestTree.starve
    else if checkSecondLargestTree p1Min starveNum starveDen has3 chosen entries 1 SecondLargestTree.overflow then
      some SecondLargestTree.overflow
    else if checkSecondLargestTree p1Min starveNum starveDen has3 chosen entries 1 SecondLargestTree.omegaCeiling then
      some SecondLargestTree.omegaCeiling
    else
      match firstUnfixedIdx entries with
      | none => none
      | some idx =>
        match getEntry? idx entries with
        | none => none
        | some ent =>
          let (nextE, gapWits) := advanceExpWithWitsAux has3 chosen ent.p 8 (ent.e + 2) []
          let loEntries := updateEntry idx ent.e true entries
          let hiEntries := updateEntry idx nextE false entries
          match solveSecondLargestTree p1Min starveNum starveDen has3 chosen loEntries fuel,
                solveSecondLargestTree p1Min starveNum starveDen has3 chosen hiEntries fuel with
          | some loT, some hiT =>
            some (SecondLargestTree.split idx nextE gapWits loT hiT)
          | _, _ => none

/-- Build a `SecondLargestSubsetCert` for a surviving second-largest leaf. -/
def solveSecondLargestLeaf (p1Min starveNum starveDen : Nat)
    (has3 v3Fixed4 v7Fixed2 : Bool) (chosen : List Nat) (fuel : Nat) :
    Option SecondLargestSubsetCert :=
  let initExps : List (Nat × List ExpWitness) := chosen.map fun p =>
    if p == 3 then
      if v3Fixed4 then (4, []) else (12, [])
    else if p == 7 && !has3 then
      if v7Fixed2 then (2, []) else (4, [])
    else
      (minExpFor has3 p, [])
  match buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen initExps with
  | none => none
  | some entries =>
    match solveSecondLargestTree p1Min starveNum starveDen has3 chosen entries fuel with
    | none => none
    | some t => some { initExps := initExps, tree := t }

/-- Solve all surviving leaves under a single `SecondLargest` shard state. -/
def solveSecondLargestShardLeaves (p1Min starveNum starveDen fuel : Nat) (st : ShardState) :
    Option (List (Nat × SecondLargestSubsetCert)) :=
  let leaves := collectSecondLargestShardsAux p1Min starveNum starveDen st.restPrimes.length
    st.restPrimes (prodList st.restPrimes) (prodPredList st.restPrimes) st.restPrimes.length
    st.chosen st.has3 st.has5 (memNat 7 st.chosen) (memNat 11 st.chosen) (memNat 19 st.chosen)
    st.v3Fixed4 st.v7Fixed2 st.count st.eNum st.eDen st.uNum st.uDen st.lNum st.lDen st.mask st.bit
  leaves.foldlM (fun acc leafSt =>
    match solveSecondLargestLeaf p1Min starveNum starveDen
        leafSt.has3 leafSt.v3Fixed4 leafSt.v7Fixed2 leafSt.chosen fuel with
    | none => none
    | some sc => some ((leafKey leafSt.mask leafSt.v3Fixed4 leafSt.v7Fixed2, sc) :: acc)) []

/-- Synthesize, partition, and self-verify a `SecondLargestBundle` for `P_2^+(N) ≥ B`. -/
def synthesizeSecondLargestBundle (B : Nat := 31) (p1Min : Nat := 97)
    (starveNum : Nat := 192) (starveDen : Nat := 97)
    (splitDepth : Nat := 2) (fuel : Nat := 10) : Option SecondLargestBundle :=
  let primes := oddPrimesBelow B
  if !checkOddPrimePool B primes then
    none
  else
    let effDepth := Nat.min splitDepth primes.length
    let states := collectSecondLargestShardsAux p1Min starveNum starveDen effDepth primes
      (prodList primes) (prodPredList primes) primes.length
      [] false false false false false false false 0 1 1 1 1 1 1 0 1
    let specs : List SmoothnessShardSpec :=
      (List.range states.length).zipWith (fun i st => ⟨i, st⟩) states
    if !checkSecondLargestSkeleton p1Min starveNum starveDen primes effDepth specs then
      none
    else
      let solvedOpt : Option (List SecondLargestShard) :=
        specs.foldlM (fun acc sp =>
          match solveSecondLargestShardLeaves p1Min starveNum starveDen fuel sp.state with
          | none => none
          | some kvs =>
            let tree := buildBalancedBTree kvs
            if checkSecondLargestShard p1Min starveNum starveDen fuel sp.state tree then
              some (acc ++ [{ shardId := sp.shardId, state := sp.state,
                               certs := tree, leafCount := kvs.length }])
            else
              none) []
      match solvedOpt with
      | none => none
      | some shards =>
        some {
          boundB := B
          p1Min := p1Min
          starveNum := starveNum
          starveDen := starveDen
          primes := primes
          splitDepth := effDepth
          fuel := fuel
          shards := shards
        }

end Search.SmoothnessSearch
