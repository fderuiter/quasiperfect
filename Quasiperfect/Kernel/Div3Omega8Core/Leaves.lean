import Quasiperfect.Constants
import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.ReflectiveCertCore
import Quasiperfect.Kernel.RefutationTree.Core
import Quasiperfect.Kernel.CompressionLeafCore
/-!
# Pure-Kernel 7-Prime Reflective Verifier Core — State, Leaves, and Sweep Helpers

Zero-Mathlib foundation for `UALBF.QPN.Div3Omega8`: defines `PartitionState`,
`ExpWitness`/`P7Witness`/`LeafReason`/`Div3Cert` aliases over the unified
`UALBF.Kernel.RefutationTree`, and pure-kernel leaf and wheel-sweep checkers.
-/

namespace UALBF.QPN.Div3Omega8

/-! ### Part 1: Pure-Kernel Primality and Compositeness Checks -/

abbrev checkDiv6 := NumberTheory.ReflectivePrimitives.checkDiv6
abbrev hasDivTree := NumberTheory.ReflectivePrimitives.hasDivTree
abbrev isComposite := NumberTheory.ReflectivePrimitives.isComposite
abbrev isSmallComp := NumberTheory.ReflectivePrimitives.isSmallComp
abbrev noDivRange := NumberTheory.ReflectivePrimitives.noDivRange
abbrev noDivisorFrom := NumberTheory.ReflectivePrimitives.noDivisorFrom
abbrev isPrimeBool := NumberTheory.ReflectivePrimitives.isPrimeBool

/-! ### Part 2: Pure-Kernel Arithmetic and Partition State -/

abbrev sigmaPP := NumberTheory.ReflectivePrimitives.sigmaPP
abbrev Entry := UALBF.QPN.ReflectiveCertCore.Entry

def beqEntry (a b : Entry) : Bool :=
  Nat.beq a.p b.p && Nat.beq a.e b.e && (a.fixed == b.fixed)

def beqEntries : List Entry → List Entry → Bool
  | [], [] => true
  | x :: xs, y :: ys => beqEntry x y && beqEntries xs ys
  | _, _ => false

structure PartitionState where
  entries : List Entry
  lastP : Nat
  rem : Nat
deriving Repr

def beqState (a b : PartitionState) : Bool :=
  beqEntries a.entries b.entries && Nat.beq a.lastP b.lastP && Nat.beq a.rem b.rem

/-- Root state for `3 ∣ N ∧ ω(N) = 7`:
    `3` divides `N` with `v_3(N) ≥ 4` (by `val_3_ge_4`), and exactly `6` distinct
    prime factors strictly greater than `3` remain. -/
def PartitionState.root : PartitionState :=
  { entries := [{ p := 3, e := 4, fixed := false }]
    lastP := 3
    rem := 6 }

abbrev lNumOf := UALBF.QPN.ReflectiveCertCore.lNumOf
abbrev lDenOf := UALBF.QPN.ReflectiveCertCore.lDenOf
abbrev uNumOf := UALBF.QPN.ReflectiveCertCore.uNumOf
abbrev uDenOf := UALBF.QPN.ReflectiveCertCore.uDenOf
abbrev hasPrime := UALBF.QPN.ReflectiveCertCore.hasPrime
abbrev updateEntry := UALBF.QPN.ReflectiveCertCore.updateEntry
abbrev allFixed := UALBF.QPN.ReflectiveCertCore.allFixed
abbrev sigmaModList := UALBF.QPN.ReflectiveCertCore.sigmaModList

def fixedSigmaMod (m : Nat) : List Entry → Nat
  | [] => Nat.mod 1 m
  | e :: es =>
    cond e.fixed
      (Nat.mod (Nat.mul (Nat.mod (sigmaPP e.p e.e) m) (fixedSigmaMod m es)) m)
      (fixedSigmaMod m es)

def allMod4OneFixed : List Entry → Bool
  | [] => true
  | x :: xs =>
    cond (Nat.beq (Nat.mod x.p 4) 1) (x.fixed && allMod4OneFixed xs) (allMod4OneFixed xs)

def specialFactorCount : List Entry → Nat
  | [] => 0
  | x :: xs =>
    let rest := specialFactorCount xs
    cond (Nat.beq (Nat.mod x.p 4) 1 && Nat.beq (Nat.mod x.e 4) 2) (Nat.add rest 1) rest

/-- Automatic minimum even valuation lower bound for a prime `p ∣ N` when `3 ∣ N`. -/
def minExpForDiv3 (p : Nat) : Nat :=
  cond (Nat.beq (Nat.mod p 8) 5) 6
    (cond (Nat.beq (Nat.mod p 8) 3 || Nat.beq (Nat.mod p 3) 1) 4 2)

abbrev isAbundantNat := UALBF.QPN.ReflectiveCertCore.isAbundantNat
abbrev prodList := NumberTheory.ReflectivePrimitives.prodList
abbrev prodPredList := NumberTheory.ReflectivePrimitives.prodPredList
abbrev eNumOf := UALBF.QPN.ReflectiveCertCore.eNumOf
abbrev eDenOf := UALBF.QPN.ReflectiveCertCore.eDenOf

/-- Partitioned `3 ∣ N` Euler ceiling check delegating to canonical `ReflectiveCertCore`. -/
abbrev isEulerCeilingExceeded (eNum eDen : Nat) : Bool :=
  UALBF.QPN.ReflectiveCertCore.isEulerCeilingExceeded true eNum eDen

def hasEntryGe (p eMin : Nat) : List Entry → Bool
  | [] => false
  | x :: xs =>
    cond (Nat.beq x.p p && Nat.ble eMin x.e) true (hasEntryGe p eMin xs)

abbrev memNat := NumberTheory.ReflectivePrimitives.memNat
abbrev allInRange := UALBF.QPN.ReflectiveCertCore.allInRange
abbrev checkCompOutside := UALBF.QPN.ReflectiveCertCore.checkCompOutside

def checkTouchardResidues (s : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    let m := Nat.mod (Nat.mul s r) 24
    !(Nat.beq m 3) && !(Nat.beq m 19) && checkTouchardResidues s r

/-! ### Part 3: Unified Witnesses, Leaf Refutations, and Sharded Certificate Tree -/

abbrev BTree := NumberTheory.ReflectivePrimitives.BTree
abbrev BTree.empty {α : Type} : BTree α := NumberTheory.ReflectivePrimitives.BTree.empty
abbrev BTree.node {α : Type} (k : Nat) (v : α) (l r : BTree α) : BTree α :=
  NumberTheory.ReflectivePrimitives.BTree.node k v l r
abbrev lookupBTree := @NumberTheory.ReflectivePrimitives.lookupBTree

def memBTree {α : Type} (x : Nat) : BTree α → Bool
  | .empty => false
  | .node k _ l r =>
    cond (Nat.beq x k) true
      (cond (Nat.blt x k) (memBTree x l) (memBTree x r))

abbrev ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness
abbrev ExpWitness.mod8 : ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness.mod8
abbrev ExpWitness.mod3 : ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness.mod3
abbrev ExpWitness.cattaneo : Nat → ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness.cattaneo
abbrev ExpWitness.coprime : Nat → ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness.coprime
abbrev ExpWitness.cyclotomic : Nat → Nat → ExpWitness :=
  UALBF.QPN.ReflectiveCertCore.ExpWitness.cyclotomic

abbrev P7Witness := UALBF.Kernel.LastPrimeWitness
abbrev P7Witness.comp : Nat → P7Witness := UALBF.Kernel.LastPrimeWitness.comp
abbrev P7Witness.minExp : P7Witness := UALBF.Kernel.LastPrimeWitness.minExp
abbrev P7Witness.split2 : P7Witness := UALBF.Kernel.LastPrimeWitness.split2
abbrev P7Witness.modM : P7Witness := UALBF.Kernel.LastPrimeWitness.modM
abbrev P7Witness.disc : Nat → P7Witness := UALBF.Kernel.LastPrimeWitness.disc
abbrev P7Witness.oddSpecial : P7Witness := UALBF.Kernel.LastPrimeWitness.oddSpecial

/-- Leaf refutation reasons for fixed-`ω(N)` prime-partition refutation trees
    (`Div3Omega8`). -/
inductive OmegaLeafReason where
  | abundant : OmegaLeafReason
  | abundancyStarvation (qs : List Nat) (T : Nat) : OmegaLeafReason
  | tailStarvation : OmegaLeafReason
  | mod8Exp (idx : Nat) : OmegaLeafReason
  | mod3Exp (idx : Nat) : OmegaLeafReason
  | minExpMod (idx : Nat) : OmegaLeafReason
  | cattaneoPrime (idx q : Nat) : OmegaLeafReason
  | coprime (idx q : Nat) : OmegaLeafReason
  | touchardMod24 : OmegaLeafReason
  | oddSpecialFactors : OmegaLeafReason
  | eulerCeiling : OmegaLeafReason
  | omegaCeiling : OmegaLeafReason
  | cofactorPowDvd (idx : Nat) : OmegaLeafReason
  deriving Repr, BEq

abbrev LeafReason := OmegaLeafReason
abbrev LeafReason.abundant : LeafReason := OmegaLeafReason.abundant
abbrev LeafReason.abundancyStarvation : List Nat → Nat → LeafReason :=
  OmegaLeafReason.abundancyStarvation
abbrev LeafReason.tailStarvation : LeafReason := OmegaLeafReason.tailStarvation
abbrev LeafReason.mod8Exp : Nat → LeafReason := OmegaLeafReason.mod8Exp
abbrev LeafReason.mod3Exp : Nat → LeafReason := OmegaLeafReason.mod3Exp
abbrev LeafReason.minExpMod : Nat → LeafReason := OmegaLeafReason.minExpMod
abbrev LeafReason.cattaneoPrime : Nat → Nat → LeafReason :=
  OmegaLeafReason.cattaneoPrime
abbrev LeafReason.coprime : Nat → Nat → LeafReason := OmegaLeafReason.coprime
abbrev LeafReason.touchardMod24 : LeafReason := OmegaLeafReason.touchardMod24
abbrev LeafReason.oddSpecialFactors : LeafReason := OmegaLeafReason.oddSpecialFactors
abbrev LeafReason.eulerCeiling : LeafReason := OmegaLeafReason.eulerCeiling
abbrev LeafReason.omegaCeiling : LeafReason := OmegaLeafReason.omegaCeiling
abbrev LeafReason.cofactorPowDvd : Nat → LeafReason := OmegaLeafReason.cofactorPowDvd

/-- Concrete leaf type for `3 ∣ N ∧ ω(N) = 7` refutation trees. -/
inductive Div3Leaf where
  | div3Leaf (reason : OmegaLeafReason) : Div3Leaf
  | lastPrimeRange (lo hi : Nat) (wits : List (Nat × P7Witness)) : Div3Leaf
  | multilinearResolve (lifts : List (Nat × Nat × List (Nat × ExpWitness))) : Div3Leaf
  | assumeNotFermatHighExp : Div3Leaf
  | compression (leaf : UALBF.Certificate.CompressionLeaf) : Div3Leaf
  deriving Repr

/-- Unified `RefutationTree` alias for `3 ∣ N ∧ ω(N) = 7` certificates. -/
abbrev Div3Cert := UALBF.Kernel.RefutationTree Div3Leaf

abbrev Div3Cert.leaf (reason : LeafReason) : Div3Cert :=
  UALBF.Kernel.RefutationTree.leaf (.div3Leaf reason)
abbrev Div3Cert.shardRef (shardId : String) : Div3Cert :=
  UALBF.Kernel.RefutationTree.shardRef shardId
abbrev Div3Cert.splitExp (idx eNext : Nat) (wits : List (Nat × ExpWitness))
    (cEq cGe : Div3Cert) : Div3Cert :=
  UALBF.Kernel.RefutationTree.splitExp idx eNext wits cEq cGe
abbrev Div3Cert.branchNext (ps : List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert))
    (T : Nat) (cTail : Div3Cert) : Div3Cert :=
  UALBF.Kernel.RefutationTree.branchNext ps T cTail
abbrev Div3Cert.lastPrimeRange (lo hi : Nat) (wits : List (Nat × P7Witness)) : Div3Cert :=
  UALBF.Kernel.RefutationTree.leaf (.lastPrimeRange lo hi wits)
abbrev Div3Cert.twoPrimeSweep (ln ld un ud lo hi depth : Nat)
    (exceptions : NumberTheory.ReflectivePrimitives.BTree (Nat × List (Nat × ExpWitness) × Div3Cert)) :
    Div3Cert :=
  UALBF.Kernel.RefutationTree.sweepRange ln ld un ud lo hi depth exceptions
abbrev Div3Cert.multilinearResolve (lifts : List (Nat × Nat × List (Nat × ExpWitness))) :
    Div3Cert :=
  UALBF.Kernel.RefutationTree.leaf (.multilinearResolve lifts)
abbrev Div3Cert.assumeNotFermatHighExp : Div3Cert :=
  UALBF.Kernel.RefutationTree.leaf .assumeNotFermatHighExp
abbrev Div3Cert.compression (leaf : UALBF.Certificate.CompressionLeaf) : Div3Cert :=
  UALBF.Kernel.RefutationTree.leaf (.compression leaf)

structure ShardSpec where
  shardId : String
  expectedState : PartitionState
deriving Repr

/-! ### Part 4: Pure-Kernel Exponent and Leaf Checkers -/

abbrev checkMod8Invalid := UALBF.QPN.ReflectiveCertCore.checkMod8Invalid

def checkExpWit (es : List Entry) (p k : Nat) (w : ExpWitness) : Bool :=
  UALBF.QPN.ReflectiveCertCore.checkExpWitness true (fun q => hasPrime q es) p k w

abbrev lookupExpWit := UALBF.QPN.ReflectiveCertCore.lookupExpWit

def checkEvenRange (es : List Entry) (p : Nat) (wits : List (Nat × ExpWitness))
    (steps start : Nat) : Bool :=
  UALBF.QPN.ReflectiveCertCore.checkEvenRange true (fun q => hasPrime q es) p wits steps start

def checkP7Wit (es : List Entry) (lNum lDen uNum uDen pMin x : Nat) : P7Witness → Bool
  | .comp d => Nat.blt 1 d && Nat.blt d x && Nat.beq (Nat.mod x d) 0
  | .minExp =>
    let m8 := Nat.mod x 8
    let m3 := Nat.mod x 3
    let c := Nat.beq m8 3 || Nat.beq m8 5 || Nat.beq m3 1
    let x2 := Nat.mul x x
    let x4 := Nat.mul x2 x2
    let s4 := Nat.add (Nat.add (Nat.add (Nat.add x4 (Nat.mul x2 x)) x2) x) 1
    c && isAbundantNat (Nat.mul lNum s4) (Nat.mul lDen x4) pMin
  | .split2 =>
    let x2 := Nat.mul x x
    let s2 := Nat.add (Nat.add x2 x) 1
    let x4 := Nat.mul x2 x2
    let s4 := Nat.add (Nat.add (Nat.add (Nat.add x4 (Nat.mul x2 x)) x2) x) 1
    Nat.ble (Nat.mul uNum s2) (Nat.mul (Nat.mul 2 uDen) x2) &&
    isAbundantNat (Nat.mul lNum s4) (Nat.mul lDen x4) pMin
  | .modM =>
    allFixed es && Nat.blt 1 x && !(Nat.beq (sigmaModList x es) 1)
  | .disc s =>
    let M := lDenOf es
    let S := lNumOf es
    let x2 := Nat.mul x x
    let x4 := Nat.mul x2 x2
    let s4 := Nat.add (Nat.add (Nat.add (Nat.add x4 (Nat.mul x2 x)) x2) x) 1
    let d := Nat.add (Nat.mul S S) (Nat.mul 4 (Nat.mul (Nat.sub (Nat.mul 2 M) S) (Nat.sub S 1)))
    let s1 := Nat.add s 1
    allFixed es &&
    Nat.blt S (Nat.mul 2 M) &&
    Nat.ble 1 S &&
    Nat.blt (Nat.mul s s) d &&
    Nat.blt d (Nat.mul s1 s1) &&
    isAbundantNat (Nat.mul lNum s4) (Nat.mul lDen x4) pMin
  | .oddSpecial =>
    allMod4OneFixed es &&
    Nat.beq (Nat.mod x 4) 3 &&
    Nat.beq (Nat.mod (specialFactorCount es) 2) 0

def lookupP7Wit (x : Nat) : List (Nat × P7Witness) → Option P7Witness
  | [] => none
  | (x', w) :: rest => cond (Nat.beq x x') (some w) (lookupP7Wit x rest)

def checkP7Range (es : List Entry) (lNum lDen uNum uDen pMin : Nat) (wits : List (Nat × P7Witness)) :
    Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    let ok :=
      cond (cond (isSmallComp x) true (isComposite x)) true
        (match lookupP7Wit x wits with
         | some w => checkP7Wit es lNum lDen uNum uDen pMin x w
         | none => false)
    cond ok (checkP7Range es lNum lDen uNum uDen pMin wits steps (Nat.add x 1)) false

abbrev applyMultilinearLifts :
    List (Nat × Nat × List (Nat × ExpWitness)) → List Entry → Option (List Entry) :=
  UALBF.QPN.ReflectiveCertCore.applyMultilinearLifts checkEvenRange

def checkLeaf (reason : LeafReason) (st : PartitionState) : Bool :=
  match reason with
  | .abundant =>
    isAbundantNat (lNumOf st.entries) (lDenOf st.entries) (lDenOf st.entries)
  | .abundancyStarvation qs T =>
    Nat.beq qs.length st.rem &&
    Nat.blt st.lastP T &&
    allInRange st.lastP T qs &&
    checkCompOutside qs (Nat.sub (Nat.sub T st.lastP) 1) (Nat.add st.lastP 1) &&
    Nat.ble
      (Nat.mul (uNumOf st.entries) (prodList qs))
      (Nat.mul (Nat.mul 2 (uDenOf st.entries)) (prodPredList qs))
  | .tailStarvation =>
    Nat.ble 1 st.lastP &&
    Nat.ble
      (Nat.mul (uNumOf st.entries) (Nat.pow (Nat.add st.lastP 1) st.rem))
      (Nat.mul (Nat.mul 2 (uDenOf st.entries)) (Nat.pow st.lastP st.rem))
  | .mod8Exp idx =>
    match st.entries[idx]? with
    | none => false
    | some x => x.fixed && checkMod8Invalid x.p x.e
  | .mod3Exp idx =>
    match st.entries[idx]? with
    | none => false
    | some x =>
      x.fixed &&
      ((Nat.beq (Nat.mod x.p 3) 1 && Nat.beq (Nat.mod (Nat.add x.e 1) 3) 0) ||
       Nat.beq (Nat.mod (sigmaPP x.p x.e) 3) 0)
  | .minExpMod idx =>
    match st.entries[idx]? with
    | none => false
    | some x =>
      x.fixed &&
      Nat.blt x.e 4 &&
      (Nat.beq (Nat.mod x.p 8) 3 || Nat.beq (Nat.mod x.p 8) 5 || Nat.beq (Nat.mod x.p 3) 1)
  | .cattaneoPrime idx q =>
    match st.entries[idx]? with
    | none => false
    | some x =>
      x.fixed &&
      isPrimeBool q && !(Nat.beq q 2) &&
      (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
      Nat.beq (Nat.mod (sigmaPP x.p x.e) q) 0
  | .coprime idx q =>
    match st.entries[idx]? with
    | none => false
    | some x =>
      x.fixed && hasPrime q st.entries && Nat.beq (Nat.mod (sigmaPP x.p x.e) q) 0
  | .touchardMod24 =>
    cond (Nat.beq st.rem 0 && allFixed st.entries)
      (let s := sigmaModList 24 st.entries
       !(Nat.beq s 3) && !(Nat.beq s 19))
      (checkTouchardResidues (fixedSigmaMod 24 st.entries) 24)
  | .oddSpecialFactors =>
    Nat.beq st.rem 0 &&
    allMod4OneFixed st.entries &&
    Nat.beq (Nat.mod (specialFactorCount st.entries) 2) 0
  | .eulerCeiling =>
    isEulerCeilingExceeded (eNumOf st.entries) (eDenOf st.entries)
  | .omegaCeiling =>
    UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries st.entries st.rem
  | .cofactorPowDvd idx =>
    UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries st.entries st.rem idx

end UALBF.QPN.Div3Omega8
