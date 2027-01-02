import Quasiperfect.Constants
import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.ReflectiveCertCore
import Quasiperfect.Kernel.ValuationOrderCore
import Quasiperfect.Kernel.RefutationTree.Core
import Quasiperfect.Kernel.CompressionLeafCore
/-!
# Zero-Mathlib Pure-Kernel Smoothness-Straddle Reflective Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`/`Option`) certificate data types
and executable verifier functions, with ZERO Mathlib imports and ZERO `Lean.Data.Json`
imports so kernel reduction via `rfl`/`decide` is fast and deterministic.

Uses the unified `UALBF.Kernel.RefutationTree` AST and canonical
`UALBF.QPN.ReflectiveCertCore` primitives (`ExpWitness`, `checkExpWitness`,
`checkExpGap`, `isEulerCeilingExceeded`, `lNumOf`, `uNumOf`, `getEntry?`).
-/

namespace UALBF.QPN.SmoothnessStraddle

/-! ### Part 1: Pure-Kernel Primality and Compositeness Checks -/

abbrev checkDiv6 := NumberTheory.ReflectivePrimitives.checkDiv6
abbrev hasDivTree := NumberTheory.ReflectivePrimitives.hasDivTree
abbrev isComposite := NumberTheory.ReflectivePrimitives.isComposite
abbrev noDivRange := NumberTheory.ReflectivePrimitives.noDivRange
abbrev noDivisorFrom := NumberTheory.ReflectivePrimitives.noDivisorFrom
abbrev isPrimeBool := NumberTheory.ReflectivePrimitives.isPrimeBool

/-! ### Part 2: List & Pool Completeness Primitives -/

abbrev memNat := NumberTheory.ReflectivePrimitives.memNat

def isStrictlyIncreasingFrom (lo : Nat) : List Nat → Bool
  | [] => true
  | p :: ps => Nat.blt lo p && isStrictlyIncreasingFrom p ps

def allOddPrimesLt (B : Nat) : List Nat → Bool
  | [] => true
  | p :: ps =>
    isPrimeBool p && Nat.beq (Nat.mod p 2) 1 && Nat.blt p B && allOddPrimesLt B ps

def allOddCoveredAux (primes : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    cond (cond (memNat x primes) true (isComposite x))
      (allOddCoveredAux primes steps (Nat.add x 2))
      false

/-- Verifies that `primes` is strictly increasing, consists solely of odd primes `< B`,
    and covers every odd integer `3 ≤ x < B` (all uncovered odd integers are composite). -/
def checkOddPrimePool (B : Nat) (primes : List Nat) : Bool :=
  isStrictlyIncreasingFrom 2 primes &&
  allOddPrimesLt B primes &&
  allOddCoveredAux primes (Nat.div (Nat.sub B 2) 2) 3

/-! ### Part 3: Exact Arithmetic, Certified Floors, and Fast Prime-Power Sums -/

abbrev sigmaPP := NumberTheory.ReflectivePrimitives.sigmaPP
abbrev sigmaPPFast := NumberTheory.ReflectivePrimitives.sigmaPP
abbrev prodList := NumberTheory.ReflectivePrimitives.prodList
abbrev prodPredList := NumberTheory.ReflectivePrimitives.prodPredList

/-- Sorted early-exit lookup into the 70-prime certified floor table
    `UALBF.QPN.ValuationOrder.improvedPrimeFloorTable`, defaulting to `2`. -/
def lookupImprovedFloorAux (p : Nat) : List UALBF.QPN.ValuationOrder.PrimeFloorEntry → Nat
  | [] => 2
  | e :: rest =>
    cond (Nat.beq e.p p) e.floor
      (cond (Nat.blt p e.p) 2 (lookupImprovedFloorAux p rest))

def lookupImprovedFloor (p : Nat) : Nat :=
  lookupImprovedFloorAux p UALBF.QPN.ValuationOrder.improvedPrimeFloorTable

/-- Certified minimum even valuation floor for odd prime `p ∣ N`:
    combines `ValuationOrder.improvedPrimeFloorTable` with Cattaneo mod-8 rules
    and Hagis-Cohen mod-3 rule. -/
def minExpFor (has3 : Bool) (p : Nat) : Nat :=
  let f0 := lookupImprovedFloor p
  let m8 := Nat.mod p 8
  let mf :=
    cond (Nat.beq m8 5) 6
      (cond (Nat.beq m8 1 && has3 && Nat.beq (Nat.mod p 3) 1) 8
        (cond (Nat.beq m8 3 || (has3 && Nat.beq (Nat.mod p 3) 1)) 4 2))
  cond (Nat.ble f0 mf) mf f0

def SIGMA_3_4 : Nat := 121
def POW_3_4 : Nat := 81
def SIGMA_3_12 : Nat := 797161
def POW_3_12 : Nat := 531441
def SIGMA_7_2 : Nat := 57
def POW_7_2 : Nat := 49
def SIGMA_7_4 : Nat := 2801
def POW_7_4 : Nat := 2401
def SIGMA_7_8 : Nat := 6725601
def POW_7_8 : Nat := 5764801
def SIGMA_17_2 : Nat := 307
def POW_17_2 : Nat := 289
def SIGMA_17_8 : Nat := 7411742281
def POW_17_8 : Nat := 6975757441

abbrev isEulerCeilingExceeded := UALBF.QPN.ReflectiveCertCore.isEulerCeilingExceeded

/-- Early lower-bound overflow check backed by `HagisCohen.qpn_abundant_contra`
    with exact denominator scaling `lDen ≤ N`. -/
def isEarlyOverflow (lNum lDen : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.mul 2 lDen) 1) lNum

/-! ### Part 4: Canonical Local Exponent Filters and Unified Straddle Tree -/

abbrev Entry := UALBF.QPN.ReflectiveCertCore.Entry

abbrev lNumOf := UALBF.QPN.ReflectiveCertCore.lNumOf
abbrev lDenOf := UALBF.QPN.ReflectiveCertCore.lDenOf
abbrev uNumOf := UALBF.QPN.ReflectiveCertCore.uNumOf
abbrev uDenOf := UALBF.QPN.ReflectiveCertCore.uDenOf
abbrev lNumOfFast := UALBF.QPN.ReflectiveCertCore.lNumOf
abbrev uNumOfFast := UALBF.QPN.ReflectiveCertCore.uNumOf
abbrev getEntry? := @UALBF.QPN.ReflectiveCertCore.getEntry?
abbrev updateEntry := UALBF.QPN.ReflectiveCertCore.updateEntry

abbrev ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness
abbrev ExpWitness.mod8 : ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness.mod8
abbrev ExpWitness.mod3 : ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness.mod3
abbrev ExpWitness.coprime : Nat → ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness.coprime
abbrev ExpWitness.primeMod8 (r : Nat) : ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness.cattaneo r

def checkExpWitness (has3 : Bool) (primesInS : List Nat) (p e : Nat) (w : ExpWitness) : Bool :=
  UALBF.QPN.ReflectiveCertCore.checkExpWitness has3 (fun q => memNat q primesInS) p e w

def checkExpGap (has3 : Bool) (primesInS : List Nat) (p cur target : Nat)
    (wits : List ExpWitness) : Bool :=
  UALBF.QPN.ReflectiveCertCore.checkExpGap has3 (fun q => memNat q primesInS) p cur target wits

/-- Concrete leaf type for smoothness-straddle and second-largest refutation trees. -/
inductive SmoothnessLeaf where
  | straddleStarve : SmoothnessLeaf
  | straddleOverflow : SmoothnessLeaf
  | secondLargestStarve : SmoothnessLeaf
  | secondLargestOverflow : SmoothnessLeaf
  | omegaCeiling : SmoothnessLeaf
  | cofactorPowDvd (idx : Nat) : SmoothnessLeaf
  | compression (leaf : UALBF.Certificate.CompressionLeaf) : SmoothnessLeaf
  deriving Repr, BEq

/-- Unified `RefutationTree` alias for smoothness-straddle leaf refutation trees. -/
abbrev StraddleTree := UALBF.Kernel.RefutationTree SmoothnessLeaf

abbrev StraddleTree.starve : StraddleTree := .leaf .straddleStarve
abbrev StraddleTree.overflow : StraddleTree := .leaf .straddleOverflow
abbrev StraddleTree.omegaCeiling : StraddleTree := .leaf .omegaCeiling
abbrev StraddleTree.cofactorPowDvd (idx : Nat) : StraddleTree := .leaf (.cofactorPowDvd idx)
abbrev StraddleTree.split (idx nextE : Nat) (gapWits : List ExpWitness)
    (loFixed hiGe : StraddleTree) : StraddleTree :=
  .splitExpGap idx nextE gapWits loFixed hiGe

def checkStraddle (has3 : Bool) (primesInS : List Nat) (entries : List Entry) :
    Nat → StraddleTree → Bool
  | 0, _ => false
  | _ + 1, .leaf .straddleStarve =>
    Nat.ble (uNumOf entries) (Nat.mul 2 (uDenOf entries))
  | _ + 1, .leaf .straddleOverflow =>
    Nat.blt (Nat.add (Nat.mul 2 (lDenOf entries)) 1) (lNumOf entries)
  | _ + 1, .leaf .omegaCeiling =>
    UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries entries 0
  | _ + 1, .leaf (.cofactorPowDvd idx) =>
    UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries entries 0 idx
  | _ + 1, .leaf (.compression leaf) =>
    UALBF.Certificate.checkEntriesCompressionLeaf false entries 2 (some 0) leaf
  | fuel + 1, .splitExpGap idx nextE gapWits loFixed hiGe =>
    match getEntry? idx entries with
    | none => false
    | some ent =>
      cond ent.fixed false
        (Nat.blt ent.e nextE &&
         checkExpGap has3 primesInS ent.p (Nat.add ent.e 2) nextE gapWits &&
         checkStraddle has3 primesInS (updateEntry idx ent.e true entries) fuel loFixed &&
         checkStraddle has3 primesInS (updateEntry idx nextE false entries) fuel hiGe)
  | _ + 1, _ => false

/-! ### Part 5: Subset Straddle Certificate and Upgraded Reflective DFS Verifier -/

structure SubsetStraddleCert where
  initExps : List (Nat × List ExpWitness)
  tree : StraddleTree
deriving Repr

/-- Builds initial `Entry` list for a surviving leaf, starting each prime at its
    certified valuation floor (`minExpFor`) or its internally straddled branch. -/
def buildInitEntries (has3 v3Fixed4 v7Fixed2 : Bool) (primesInS : List Nat)
    (ps : List Nat) (initExps : List (Nat × List ExpWitness))
    (split17 : Bool := false) (v17Fixed2 : Bool := false)
    (split7 : Bool := false) (v7Fixed4 : Bool := false) : Option (List Entry) :=
  match ps, initExps with
  | [], [] => some []
  | p :: ps, (e0, wits) :: ws =>
    let entryOpt : Option Entry :=
      cond (Nat.beq p 3)
        (cond v3Fixed4
          (cond (Nat.beq e0 4 && wits.isEmpty) (some { p := 3, e := 4, fixed := true }) none)
          (cond (Nat.ble 12 e0 && checkExpGap has3 primesInS 3 12 e0 wits)
            (some { p := 3, e := e0, fixed := false }) none))
        (cond (Nat.beq p 7 && split7)
          (cond (!has3 && v7Fixed2)
            (cond (Nat.beq e0 2 && wits.isEmpty) (some { p := 7, e := 2, fixed := true }) none)
            (cond v7Fixed4
              (cond (Nat.beq e0 4 && wits.isEmpty) (some { p := 7, e := 4, fixed := true }) none)
              (cond (Nat.ble 8 e0 && checkExpGap has3 primesInS 7 8 e0 wits)
                (some { p := 7, e := e0, fixed := false }) none)))
          (cond (Nat.beq p 7 && !has3)
            (cond v7Fixed2
              (cond (Nat.beq e0 2 && wits.isEmpty) (some { p := 7, e := 2, fixed := true }) none)
              (cond (Nat.ble 4 e0 && checkExpGap has3 primesInS 7 4 e0 wits)
                (some { p := 7, e := e0, fixed := false }) none))
            (cond (Nat.beq p 17 && split17)
              (cond v17Fixed2
                (cond (Nat.beq e0 2 && wits.isEmpty) (some { p := 17, e := 2, fixed := true }) none)
                (cond (Nat.ble 8 e0 && checkExpGap has3 primesInS 17 8 e0 wits)
                  (some { p := 17, e := e0, fixed := false }) none))
              (let baseE := minExpFor has3 p
               cond (Nat.ble baseE e0 && checkExpGap has3 primesInS p baseE e0 wits)
                 (some { p := p, e := e0, fixed := false }) none))))
    match entryOpt with
    | none => none
    | some ent =>
      match buildInitEntries has3 v3Fixed4 v7Fixed2 primesInS ps ws
          split17 v17Fixed2 split7 v7Fixed4 with
      | none => none
      | some rest => some (ent :: rest)
  | _, _ => none

def checkSubsetStraddle (has3 v3Fixed4 v7Fixed2 : Bool) (chosen : List Nat) (fuel : Nat)
    (sc : SubsetStraddleCert) (split17 : Bool := false) (v17Fixed2 : Bool := false)
    (split7 : Bool := false) (v7Fixed4 : Bool := false) : Bool :=
  match buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen sc.initExps
      split17 v17Fixed2 split7 v7Fixed4 with
  | none => false
  | some entries => checkStraddle has3 chosen entries fuel sc.tree

abbrev BTree := NumberTheory.ReflectivePrimitives.BTree
abbrev BTree.empty {α : Type} : BTree α := NumberTheory.ReflectivePrimitives.BTree.empty
abbrev BTree.node {α : Type} (k : Nat) (v : α) (l r : BTree α) : BTree α :=
  NumberTheory.ReflectivePrimitives.BTree.node k v l r
abbrev lookupBTree := @NumberTheory.ReflectivePrimitives.lookupBTree

/-- Unique BTree key combining the prime subset bitmask with internal straddle modes
    (`v3Fixed4`, `v7Fixed2`, and optional `v17Fixed2` when `split17 = true`). -/
def leafKey (mask : Nat) (v3Fixed4 v7Fixed2 : Bool)
    (split17 : Bool := false) (v17Fixed2 : Bool := false)
    (split7 : Bool := false) (v7Fixed4 : Bool := false) : Nat :=
  let base := cond v3Fixed4 1 (cond v7Fixed2 2 0)
  let k1 := cond split17
    (Nat.add (Nat.mul mask 8) (Nat.add base (cond v17Fixed2 4 0)))
    (Nat.add (Nat.mul mask 4) base)
  cond split7 (Nat.add (Nat.mul k1 2) (cond v7Fixed4 1 0)) k1

/-- Upgraded reflective DFS over all subsets of `rest`, dispatching surviving leaves
    to `checkSubsetStraddle` via `leafKey` lookup in `certs`. -/
def checkSmoothnessDFS (certs : BTree SubsetStraddleCert) (fuel : Nat) :
    List Nat → Nat → Nat → Nat → List Nat → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | rest, sufNum, sufDen, remLen, chosen, has3, has5, v3Fixed4, v7Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    cond (cond has3 (isEulerCeilingExceeded true eNum eDen)
           (cond no3 (isEulerCeilingExceeded false eNum eDen) false)) true
      (cond (Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen))) true
        (let maxCount := Nat.add count remLen
         let omegaPruned :=
           cond has3 (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
             (cond no3
               (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                 (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
               false)
         cond omegaPruned true
           (cond (isEarlyOverflow lNum lDen) true
             (match rest with
              | [] =>
                match lookupBTree (leafKey mask v3Fixed4 v7Fixed2) certs with
                | none => false
                | some sc => checkSubsetStraddle has3 v3Fixed4 v7Fixed2 chosen fuel sc
              | p :: ps =>
                let pm1 := Nat.sub p 1
                let nextSufNum := Nat.div sufNum p
                let nextSufDen := Nat.div sufDen pm1
                let nextRemLen := Nat.sub remLen 1
                let nextBit := Nat.mul bit 2
                let nextMask := Nat.add mask bit
                let nextCount := Nat.add count 1
                let nextENum := Nat.mul eNum p
                let nextEDen := Nat.mul eDen pm1
                cond (Nat.beq p 3)
                  (checkSmoothnessDFS certs fuel ps nextSufNum nextSufDen nextRemLen
                     (3 :: chosen) true has5 true false
                     nextCount nextENum nextEDen
                     (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
                     (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4)
                     nextMask nextBit &&
                   checkSmoothnessDFS certs fuel ps nextSufNum nextSufDen nextRemLen
                     (3 :: chosen) true has5 false false
                     nextCount nextENum nextEDen
                     (Nat.mul uNum 3) (Nat.mul uDen 2)
                     (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12)
                     nextMask nextBit &&
                   checkSmoothnessDFS certs fuel ps nextSufNum nextSufDen nextRemLen
                     chosen false has5 false false
                     count eNum eDen uNum uDen lNum lDen mask nextBit)
                  (cond (Nat.beq p 7 && !has3)
                    (checkSmoothnessDFS certs fuel ps nextSufNum nextSufDen nextRemLen
                       (7 :: chosen) false has5 v3Fixed4 true
                       nextCount nextENum nextEDen
                       (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                       (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2)
                       nextMask nextBit &&
                     checkSmoothnessDFS certs fuel ps nextSufNum nextSufDen nextRemLen
                       (7 :: chosen) false has5 v3Fixed4 false
                       nextCount nextENum nextEDen
                       (Nat.mul uNum 7) (Nat.mul uDen 6)
                       (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4)
                       nextMask nextBit &&
                     checkSmoothnessDFS certs fuel ps nextSufNum nextSufDen nextRemLen
                       chosen false has5 v3Fixed4 false
                       count eNum eDen uNum uDen lNum lDen mask nextBit)
                    (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
                     let incOk :=
                       cond forbidden true
                         (let e0 := minExpFor has3 p
                          let powP := Nat.pow p e0
                          let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                          checkSmoothnessDFS certs fuel ps nextSufNum nextSufDen nextRemLen
                            (p :: chosen) has3 (has5 || Nat.beq p 5) v3Fixed4 v7Fixed2
                            nextCount nextENum nextEDen
                            (Nat.mul uNum p) (Nat.mul uDen pm1)
                            (Nat.mul lNum sigP) (Nat.mul lDen powP)
                            nextMask nextBit)
                     incOk &&
                     checkSmoothnessDFS certs fuel ps nextSufNum nextSufDen nextRemLen
                       chosen has3 has5 v3Fixed4 v7Fixed2
                       count eNum eDen uNum uDen lNum lDen mask nextBit))))))

/-- Top-level single-certificate pure-kernel smoothness-straddle verifier for `P^+(N) ≥ B`. -/
def verifySmoothnessBound (B : Nat) (primes : List Nat) (fuel : Nat)
    (certs : BTree SubsetStraddleCert) : Bool :=
  checkOddPrimePool B primes &&
  checkSmoothnessDFS certs fuel primes (prodList primes) (prodPredList primes) primes.length
    [] false false false false 0 1 1 1 1 1 1 0 1

/-! ### Part 6: Prefix-Sharded Pure-Kernel Verification -/

/-- Exact DFS state at a prefix shard boundary. -/
structure ShardState where
  restPrimes : List Nat
  chosen : List Nat
  has3 : Bool
  has5 : Bool
  v3Fixed4 : Bool
  v7Fixed2 : Bool
  v7Fixed4 : Bool := false
  v17Fixed2 : Bool := false
  count : Nat
  eNum : Nat
  eDen : Nat
  uNum : Nat
  uDen : Nat
  lNum : Nat
  lDen : Nat
  mask : Nat
  bit : Nat
deriving Repr

def beqNatList : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && beqNatList xs ys
  | _, _ => false

def beqShardState (a b : ShardState) : Bool :=
  beqNatList a.restPrimes b.restPrimes && beqNatList a.chosen b.chosen &&
  (a.has3 == b.has3) && (a.has5 == b.has5) &&
  (a.v3Fixed4 == b.v3Fixed4) && (a.v7Fixed2 == b.v7Fixed2) &&
  (a.v7Fixed4 == b.v7Fixed4) && (a.v17Fixed2 == b.v17Fixed2) &&
  Nat.beq a.count b.count && Nat.beq a.eNum b.eNum && Nat.beq a.eDen b.eDen &&
  Nat.beq a.uNum b.uNum && Nat.beq a.uDen b.uDen &&
  Nat.beq a.lNum b.lNum && Nat.beq a.lDen b.lDen &&
  Nat.beq a.mask b.mask && Nat.beq a.bit b.bit

structure SmoothnessShardSpec where
  shardId : Nat
  state : ShardState
deriving Repr

def memShardSpec (st : ShardState) : List SmoothnessShardSpec → Bool
  | [] => false
  | sp :: rest => cond (beqShardState st sp.state) true (memShardSpec st rest)

/-- Walks the prefix DFS down to `splitDepth`, checking that every unpruned branch
    at depth 0 matches a declared `SmoothnessShardSpec` in `specs`. -/
def checkSmoothnessSkeletonAux (specs : List SmoothnessShardSpec) :
    Nat → List Nat → Nat → Nat → Nat → List Nat → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | depth, rest, sufNum, sufDen, remLen, chosen, has3, has5, v3Fixed4, v7Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    cond (cond has3 (isEulerCeilingExceeded true eNum eDen)
           (cond no3 (isEulerCeilingExceeded false eNum eDen) false)) true
      (cond (Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen))) true
        (let maxCount := Nat.add count remLen
         let omegaPruned :=
           cond has3 (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
             (cond no3
               (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                 (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
               false)
         cond omegaPruned true
           (cond (isEarlyOverflow lNum lDen) true
             (match depth with
              | 0 =>
                memShardSpec
                  { restPrimes := rest, chosen := chosen,
                    has3 := has3, has5 := has5, v3Fixed4 := v3Fixed4, v7Fixed2 := v7Fixed2,
                    count := count, eNum := eNum, eDen := eDen, uNum := uNum, uDen := uDen,
                    lNum := lNum, lDen := lDen, mask := mask, bit := bit }
                  specs
              | d + 1 =>
                match rest with
                | [] => false
                | p :: ps =>
                  let pm1 := Nat.sub p 1
                  let nextSufNum := Nat.div sufNum p
                  let nextSufDen := Nat.div sufDen pm1
                  let nextRemLen := Nat.sub remLen 1
                  let nextBit := Nat.mul bit 2
                  let nextMask := Nat.add mask bit
                  let nextCount := Nat.add count 1
                  let nextENum := Nat.mul eNum p
                  let nextEDen := Nat.mul eDen pm1
                  cond (Nat.beq p 3)
                    (checkSmoothnessSkeletonAux specs d ps nextSufNum nextSufDen nextRemLen
                       (3 :: chosen) true has5 true false
                       nextCount nextENum nextEDen
                       (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
                       (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4)
                       nextMask nextBit &&
                     checkSmoothnessSkeletonAux specs d ps nextSufNum nextSufDen nextRemLen
                       (3 :: chosen) true has5 false false
                       nextCount nextENum nextEDen
                       (Nat.mul uNum 3) (Nat.mul uDen 2)
                       (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12)
                       nextMask nextBit &&
                     checkSmoothnessSkeletonAux specs d ps nextSufNum nextSufDen nextRemLen
                       chosen false has5 false false
                       count eNum eDen uNum uDen lNum lDen mask nextBit)
                    (cond (Nat.beq p 7 && !has3)
                      (checkSmoothnessSkeletonAux specs d ps nextSufNum nextSufDen nextRemLen
                         (7 :: chosen) false has5 v3Fixed4 true
                         nextCount nextENum nextEDen
                         (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                         (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2)
                         nextMask nextBit &&
                       checkSmoothnessSkeletonAux specs d ps nextSufNum nextSufDen nextRemLen
                         (7 :: chosen) false has5 v3Fixed4 false
                         nextCount nextENum nextEDen
                         (Nat.mul uNum 7) (Nat.mul uDen 6)
                         (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4)
                         nextMask nextBit &&
                       checkSmoothnessSkeletonAux specs d ps nextSufNum nextSufDen nextRemLen
                         chosen false has5 v3Fixed4 false
                         count eNum eDen uNum uDen lNum lDen mask nextBit)
                      (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
                       let incOk :=
                         cond forbidden true
                           (let e0 := minExpFor has3 p
                            let powP := Nat.pow p e0
                            let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                            checkSmoothnessSkeletonAux specs d ps nextSufNum nextSufDen nextRemLen
                              (p :: chosen) has3 (has5 || Nat.beq p 5) v3Fixed4 v7Fixed2
                              nextCount nextENum nextEDen
                              (Nat.mul uNum p) (Nat.mul uDen pm1)
                              (Nat.mul lNum sigP) (Nat.mul lDen powP)
                              nextMask nextBit)
                       incOk &&
                       checkSmoothnessSkeletonAux specs d ps nextSufNum nextSufDen nextRemLen
                         chosen has3 has5 v3Fixed4 v7Fixed2
                         count eNum eDen uNum uDen lNum lDen mask nextBit))))))

def checkSmoothnessSkeleton (primes : List Nat) (splitDepth : Nat)
    (specs : List SmoothnessShardSpec) : Bool :=
  checkSmoothnessSkeletonAux specs splitDepth primes (prodList primes) (prodPredList primes)
    primes.length [] false false false false 0 1 1 1 1 1 1 0 1

/-- Pure-kernel shard verifier invoked by each independent shard module via `rfl`. -/
def checkSmoothnessShard (fuel : Nat) (st : ShardState)
    (certs : BTree SubsetStraddleCert) : Bool :=
  checkSmoothnessDFS certs fuel st.restPrimes (prodList st.restPrimes) (prodPredList st.restPrimes)
    st.restPrimes.length st.chosen st.has3 st.has5 st.v3Fixed4 st.v7Fixed2 st.count
    st.eNum st.eDen st.uNum st.uDen st.lNum st.lDen st.mask st.bit

end UALBF.QPN.SmoothnessStraddle
