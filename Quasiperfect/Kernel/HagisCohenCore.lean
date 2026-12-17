import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.ReflectiveCertCore
/-!
# Hagis & Cohen (1982) Pure-Kernel Certificate Core

Contains ONLY the pure Lean 4 `Init` (`Nat`/`Bool`) certificate data types and
executable verifier functions, with ZERO Mathlib imports. All hot-path functions
use direct `Nat` primitives (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`, `Nat.mod`,
`Nat.pow`, `Nat.beq`, `Nat.ble`, `Nat.blt`) and `cond` (avoiding `ite`/`Decidable`
typeclass overhead and `Nat.brecOn`) for fast kernel reduction.
-/

namespace UALBF.QPN.HagisCohen

/-! ### Part 1: Kernel Primality and Compositeness Checks -/

abbrev checkDiv6 := NumberTheory.ReflectivePrimitives.checkDiv6
abbrev hasDivTree := NumberTheory.ReflectivePrimitives.hasDivTree
export NumberTheory.ReflectivePrimitives (isComposite)
abbrev isSmallComp := NumberTheory.ReflectivePrimitives.isSmallComp
abbrev noDivRange := NumberTheory.ReflectivePrimitives.noDivRange

def isPrimeCheck (q : Nat) : Bool :=
  cond (Nat.ble q 1) false
    (cond (Nat.beq q 2) true
      (cond (Nat.ble (Nat.mul 1026 1026) q) false
        (noDivRange q 10 2)))

/-! ### Part 2: Executable Arithmetic Helpers -/

abbrev sigmaPP := NumberTheory.ReflectivePrimitives.sigmaPP

abbrev Entry := UALBF.QPN.ReflectiveCertCore.Entry

abbrev lNumOf := UALBF.QPN.ReflectiveCertCore.lNumOf
abbrev lDenOf := UALBF.QPN.ReflectiveCertCore.lDenOf
abbrev uNumOf := UALBF.QPN.ReflectiveCertCore.uNumOf
abbrev uDenOf := UALBF.QPN.ReflectiveCertCore.uDenOf
abbrev eNumOf := UALBF.QPN.ReflectiveCertCore.eNumOf
abbrev eDenOf := UALBF.QPN.ReflectiveCertCore.eDenOf
abbrev hasPrime := UALBF.QPN.ReflectiveCertCore.hasPrime
abbrev updateEntry := UALBF.QPN.ReflectiveCertCore.updateEntry

/-! ### Part 3: Certificate Language and Pure-Kernel Verifier -/

inductive ExpWitness where
  | mod8 : ExpWitness
  | mod3 : ExpWitness
  | cattaneo (q : Nat) : ExpWitness
  | coprime (q : Nat) : ExpWitness

inductive P6Witness where
  | comp (d : Nat) : P6Witness
  | minExp : P6Witness
  | split2 : P6Witness
  | modM : P6Witness
  | disc (s : Nat) : P6Witness

abbrev BTree := NumberTheory.ReflectivePrimitives.BTree
abbrev BTree.empty {α : Type} : BTree α := NumberTheory.ReflectivePrimitives.BTree.empty
abbrev BTree.node {α : Type} (k : Nat) (v : α) (l r : BTree α) : BTree α :=
  NumberTheory.ReflectivePrimitives.BTree.node k v l r
abbrev lookupBTree := @NumberTheory.ReflectivePrimitives.lookupBTree

inductive Cert where
  | abundant : Cert
  | deficient (qs : List Nat) (T : Nat) : Cert
  | splitExp (idx eNext : Nat) (wits : List (Nat × ExpWitness)) (cEq cGe : Cert) : Cert
  | branchNext (ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert)) (T : Nat) (cTail : Cert) : Cert
  | lastPrimeRange (lo hi : Nat) (wits : List (Nat × P6Witness)) : Cert
  | p5Sweep (ln ld un ud lo hi depth : Nat)
      (exceptions : NumberTheory.ReflectivePrimitives.BTree (Nat × List (Nat × ExpWitness) × Cert)) : Cert
  | multilinearResolve (lifts : List (Nat × Nat × List (Nat × ExpWitness))) : Cert
  | eulerCeiling (ceilNum ceilDen : Nat) : Cert
  | liftExp (idx eNext : Nat) (wits : List (Nat × ExpWitness)) (c : Cert) : Cert

def checkExpWit (es : List Entry) (p k : Nat) : ExpWitness → Bool
  | .mod8 =>
    let m8 := Nat.mod p 8
    (Nat.beq m8 3 && !(Nat.beq (Nat.mod k 4) 0)) ||
    (Nat.beq m8 5 && !(Nat.beq (Nat.mod k 8) 0) && !(Nat.beq (Nat.mod k 8) 6)) ||
    (Nat.beq m8 1 && !(Nat.beq (Nat.mod k 8) 0) && !(Nat.beq (Nat.mod k 8) 2))
  | .mod3 =>
    hasPrime 3 es &&
    ((Nat.beq (Nat.mod p 3) 1 && Nat.beq (Nat.mod (Nat.add k 1) 3) 0) ||
     Nat.beq (Nat.mod (sigmaPP p k) 3) 0)
  | .cattaneo q =>
    isPrimeCheck q && !(Nat.beq q 2) &&
    (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
    Nat.beq (Nat.mod (sigmaPP p k) q) 0
  | .coprime q =>
    hasPrime q es && Nat.beq (Nat.mod (sigmaPP p k) q) 0

def lookupExpWit (k : Nat) : List (Nat × ExpWitness) → Option ExpWitness
  | [] => none
  | (k', w) :: rest => cond (Nat.beq k k') (some w) (lookupExpWit k rest)

def checkEvenRange (es : List Entry) (p : Nat) (wits : List (Nat × ExpWitness)) :
    Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, k =>
    match lookupExpWit k wits with
    | some w =>
      cond (checkExpWit es p k w) (checkEvenRange es p wits steps (Nat.add k 2)) false
    | none => false

abbrev isAbundantNat := UALBF.QPN.ReflectiveCertCore.isAbundantNat
abbrev prodList := NumberTheory.ReflectivePrimitives.prodList
abbrev prodPredList := NumberTheory.ReflectivePrimitives.prodPredList
export NumberTheory.ReflectivePrimitives (memNat)
abbrev allInRange := UALBF.QPN.ReflectiveCertCore.allInRange
export UALBF.QPN.ReflectiveCertCore (checkCompOutside)
abbrev allFixed := UALBF.QPN.ReflectiveCertCore.allFixed
abbrev sigmaModList := UALBF.QPN.ReflectiveCertCore.sigmaModList

def checkP6Wit (es : List Entry) (lNum lDen uNum uDen pMin x : Nat) : P6Witness → Bool
  | .comp d => Nat.blt 1 d && Nat.blt d x && Nat.beq (Nat.mod x d) 0
  | .minExp =>
    let m8 := Nat.mod x 8
    let m3 := Nat.mod x 3
    let c := Nat.beq m8 3 || Nat.beq m8 5 || (hasPrime 3 es && Nat.beq m3 1)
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

def lookupP6Wit (x : Nat) : List (Nat × P6Witness) → Option P6Witness
  | [] => none
  | (x', w) :: rest => cond (Nat.beq x x') (some w) (lookupP6Wit x rest)

def checkP6Range (es : List Entry) (lNum lDen uNum uDen pMin : Nat) (wits : List (Nat × P6Witness)) :
    Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    let ok :=
      cond (cond (isSmallComp x) true (isComposite x)) true
        (match lookupP6Wit x wits with
         | some w => checkP6Wit es lNum lDen uNum uDen pMin x w
         | none => false)
    cond ok (checkP6Range es lNum lDen uNum uDen pMin wits steps (Nat.add x 1)) false

abbrev checkHiLoop := UALBF.QPN.ReflectiveCertCore.checkHiLoop
abbrev checkRangeLU := UALBF.QPN.ReflectiveCertCore.checkRangeLU

def isSmallCompWheel (n : Nat) : Bool :=
  cond (Nat.ble n 13) false
    (cond (Nat.beq (Nat.mod n 7) 0) true
      (cond (Nat.beq (Nat.mod n 11) 0) true
        (Nat.beq (Nat.mod n 13) 0)))

def checkP5Fast (div3 : Bool) (ln ld un ud pMin x : Nat) : Bool :=
  cond (isSmallCompWheel x) true
    (let x2 := Nat.mul x x
     let m8 := Nat.mod x 8
     let m3 := Nat.mod x 3
     cond ((Nat.beq m8 1 || Nat.beq m8 7) && (!div3 || Nat.beq m3 2))
       (let s2 := Nat.add (Nat.add x2 x) 1
        cond (checkRangeLU (Nat.mul ln s2) (Nat.mul ld x2) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x) true
          (cond (isComposite x) true
            (cond (checkRangeLU (Nat.mul ln s2) (Nat.mul ld x2) (Nat.mul un s2) (Nat.mul ud x2) pMin x)
              (let x4 := Nat.mul x2 x2
               let s4 := Nat.add (Nat.add (Nat.add (Nat.add x4 (Nat.mul x2 x)) x2) x) 1
               checkRangeLU (Nat.mul ln s4) (Nat.mul ld x4) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x)
              false)))
       (let x4 := Nat.mul x2 x2
        let s4 := Nat.add (Nat.add (Nat.add (Nat.add x4 (Nat.mul x2 x)) x2) x) 1
        cond (checkRangeLU (Nat.mul ln s4) (Nat.mul ld x4) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x) true
          (isComposite x)))

def lookupExc (x : Nat) :
    List (Nat × Nat × List (Nat × ExpWitness) × Cert) →
    Option (Nat × List (Nat × ExpWitness) × Cert)
  | [] => none
  | (p, eInit, wits, c) :: rest =>
    cond (Nat.beq x p) (some (eInit, wits, c)) (lookupExc x rest)

def verifyBranchList (checkChild : Cert → List Entry → Nat → Nat → Bool) :
    List (Nat × Nat × List (Nat × ExpWitness) × Cert) →
    List Entry → Nat → Nat → Nat → Bool
  | [], _, _, _, _ => true
  | (p, eInit, wits, child) :: rest, es, lastP, T, rem =>
    Nat.blt lastP p && Nat.blt p T &&
    Nat.beq (Nat.mod eInit 2) 0 && Nat.ble 2 eInit &&
    checkEvenRange es p wits (Nat.div (Nat.sub eInit 2) 2) 2 &&
    checkChild child ({ p := p, e := eInit, fixed := false } :: es) p (Nat.sub rem 1) &&
    verifyBranchList checkChild rest es lastP T rem

def checkP5Wheel (checkChild : Cert → List Entry → Nat → Nat → Bool)
    (div3 : Bool) (ln ld un ud pMin : Nat) (es : List Entry) (rem : Nat)
    (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert))
    (lo hi x : Nat) : Bool :=
  cond (Nat.blt x lo) true
    (cond (Nat.blt hi x) true
      (cond (checkP5Fast div3 ln ld un ud pMin x) true
        (match lookupBTree x exceptions with
         | none => false
         | some (eInit, wits, child) =>
           Nat.beq (Nat.mod eInit 2) 0 && Nat.ble 2 eInit &&
           checkEvenRange es x wits (Nat.div (Nat.sub eInit 2) 2) 2 &&
           checkChild child ({ p := x, e := eInit, fixed := false } :: es) x (Nat.sub rem 1))))

abbrev checkWheelBlock (checkChild : Cert → List Entry → Nat → Nat → Bool)
    (div3 : Bool) (ln ld un ud pMin : Nat) (es : List Entry) (rem : Nat)
    (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert))
    (lo hi base : Nat) : Bool :=
  UALBF.QPN.ReflectiveCertCore.checkWheelBlock
    (checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi) base

abbrev sweepWheel (checkChild : Cert → List Entry → Nat → Nat → Bool)
    (div3 : Bool) (ln ld un ud pMin : Nat) (es : List Entry) (rem : Nat)
    (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert))
    (lo hi : Nat) : Nat → Nat → Bool :=
  UALBF.QPN.ReflectiveCertCore.sweepWheel
    (checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi) hi

abbrev applyMultilinearLifts :
    List (Nat × Nat × List (Nat × ExpWitness)) → List Entry → Option (List Entry) :=
  UALBF.QPN.ReflectiveCertCore.applyMultilinearLifts checkEvenRange

def verifyCertWithCeiling (ceilNum ceilDen : Nat) : Nat → Cert → List Entry → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, c, es, lastP, rem =>
    match c with
    | .abundant =>
      isAbundantNat (lNumOf es) (lDenOf es) (lDenOf es)
    | .deficient qs T =>
      Nat.beq qs.length rem &&
      Nat.blt lastP T &&
      allInRange lastP T qs &&
      checkCompOutside qs (Nat.sub (Nat.sub T lastP) 1) (Nat.add lastP 1) &&
      Nat.ble (Nat.mul (uNumOf es) (prodList qs)) (Nat.mul (Nat.mul 2 (uDenOf es)) (prodPredList qs))
    | .splitExp idx eNext wits cEq cGe =>
      match es[idx]? with
      | none => false
      | some x =>
        !x.fixed &&
        Nat.beq (Nat.mod x.e 2) 0 &&
        Nat.beq (Nat.mod eNext 2) 0 &&
        Nat.blt x.e eNext &&
        checkEvenRange es x.p wits (Nat.sub (Nat.div (Nat.sub eNext x.e) 2) 1) (Nat.add x.e 2) &&
        verifyCertWithCeiling ceilNum ceilDen fuel cEq (updateEntry idx x.e true es) lastP rem &&
        verifyCertWithCeiling ceilNum ceilDen fuel cGe (updateEntry idx eNext false es) lastP rem
    | .branchNext ps T cTail =>
      Nat.ble 1 rem &&
      Nat.ble (uNumOf es) (Nat.mul 2 (uDenOf es)) &&
      Nat.blt lastP T &&
      checkCompOutside (ps.map (fun t => t.1)) (Nat.sub (Nat.sub T lastP) 1) (Nat.add lastP 1) &&
      verifyBranchList (verifyCertWithCeiling ceilNum ceilDen fuel) ps es lastP T rem &&
      verifyCertWithCeiling ceilNum ceilDen fuel cTail es (Nat.sub T 1) rem
    | .lastPrimeRange lo hi wits =>
      Nat.ble rem 1 &&
      Nat.ble (uNumOf es) (Nat.mul 2 (uDenOf es)) &&
      Nat.blt lastP lo &&
      Nat.ble (Nat.mul (uNumOf es) (Nat.add hi 1)) (Nat.mul (Nat.mul 2 (uDenOf es)) hi) &&
      (cond (Nat.blt hi lo)
        (let h2 := Nat.mul hi hi
         Nat.ble hi lastP || isAbundantNat (Nat.mul (lNumOf es) (Nat.add (Nat.add h2 hi) 1)) (Nat.mul (lDenOf es) h2) (lDenOf es))
        (let lm := Nat.sub lo 1
         let lm2 := Nat.mul lm lm
         (Nat.ble lm lastP || isAbundantNat (Nat.mul (lNumOf es) (Nat.add (Nat.add lm2 lm) 1)) (Nat.mul (lDenOf es) lm2) (lDenOf es)) &&
         checkP6Range es (lNumOf es) (lDenOf es) (uNumOf es) (uDenOf es) (lDenOf es) wits (Nat.add (Nat.sub hi lo) 1) lo))
    | .p5Sweep ln ld un ud lo hi depth exceptions =>
      let lN := lNumOf es
      let lD := lDenOf es
      let uN := uNumOf es
      let uD := uDenOf es
      let lm := Nat.sub lo 1
      let lm2 := Nat.mul lm lm
      let base0 := Nat.mul 30 (Nat.div lo 30)
      let div3 := hasPrime 3 es
      Nat.ble rem 2 &&
      Nat.ble 7 lo &&
      Nat.blt 0 ld && Nat.blt 0 ud &&
      Nat.ble (Nat.mul ln lD) (Nat.mul lN ld) &&
      Nat.ble (Nat.mul uN ud) (Nat.mul un uD) &&
      Nat.ble uN (Nat.mul 2 uD) &&
      Nat.blt lastP lo &&
      Nat.ble lo hi &&
      (Nat.ble lm lastP || isAbundantNat (Nat.mul ln (Nat.add (Nat.add lm2 lm) 1)) (Nat.mul ld lm2) lD) &&
      Nat.ble (Nat.mul (Nat.mul un (Nat.add hi 1)) (Nat.add hi 1)) (Nat.mul (Nat.mul (Nat.mul 2 ud) hi) hi) &&
      Nat.blt hi (Nat.add base0 (Nat.mul 30 (Nat.shiftLeft 1 depth))) &&
      cond (Nat.blt 1000000000000000000 lD)
        (sweepWheel (verifyCertWithCeiling ceilNum ceilDen fuel) div3 ln ld un ud 1000000000000000000 es rem exceptions lo hi depth base0)
        (cond (Nat.blt 1000000000000 lD)
          (sweepWheel (verifyCertWithCeiling ceilNum ceilDen fuel) div3 ln ld un ud 1000000000000 es rem exceptions lo hi depth base0)
          (cond (Nat.blt 2000000 lD)
            (sweepWheel (verifyCertWithCeiling ceilNum ceilDen fuel) div3 ln ld un ud 2000000 es rem exceptions lo hi depth base0)
            (sweepWheel (verifyCertWithCeiling ceilNum ceilDen fuel) div3 ln ld un ud 1 es rem exceptions lo hi depth base0)))
    | .multilinearResolve lifts =>
      match applyMultilinearLifts lifts es with
      | none => false
      | some es' => isAbundantNat (lNumOf es') (lDenOf es') (lDenOf es')
    | .eulerCeiling cn cd =>
      Nat.beq cn ceilNum &&
      Nat.beq cd ceilDen &&
      Nat.blt 0 ceilDen &&
      Nat.ble (Nat.mul ceilNum (eDenOf es)) (Nat.mul ceilDen (eNumOf es))
    | .liftExp idx eNext wits c =>
      match applyMultilinearLifts [(idx, eNext, wits)] es with
      | none => false
      | some es' => verifyCertWithCeiling ceilNum ceilDen fuel c es' lastP rem

def verifyCert : Nat → Cert → List Entry → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, c, es, lastP, rem =>
    match c with
    | .abundant =>
      isAbundantNat (lNumOf es) (lDenOf es) (lDenOf es)
    | .deficient qs T =>
      Nat.beq qs.length rem &&
      Nat.blt lastP T &&
      allInRange lastP T qs &&
      checkCompOutside qs (Nat.sub (Nat.sub T lastP) 1) (Nat.add lastP 1) &&
      Nat.ble (Nat.mul (uNumOf es) (prodList qs)) (Nat.mul (Nat.mul 2 (uDenOf es)) (prodPredList qs))
    | .splitExp idx eNext wits cEq cGe =>
      match es[idx]? with
      | none => false
      | some x =>
        !x.fixed &&
        Nat.beq (Nat.mod x.e 2) 0 &&
        Nat.beq (Nat.mod eNext 2) 0 &&
        Nat.blt x.e eNext &&
        checkEvenRange es x.p wits (Nat.sub (Nat.div (Nat.sub eNext x.e) 2) 1) (Nat.add x.e 2) &&
        verifyCert fuel cEq (updateEntry idx x.e true es) lastP rem &&
        verifyCert fuel cGe (updateEntry idx eNext false es) lastP rem
    | .branchNext ps T cTail =>
      Nat.ble 1 rem &&
      Nat.ble (uNumOf es) (Nat.mul 2 (uDenOf es)) &&
      Nat.blt lastP T &&
      checkCompOutside (ps.map (fun t => t.1)) (Nat.sub (Nat.sub T lastP) 1) (Nat.add lastP 1) &&
      verifyBranchList (verifyCert fuel) ps es lastP T rem &&
      verifyCert fuel cTail es (Nat.sub T 1) rem
    | .lastPrimeRange lo hi wits =>
      Nat.ble rem 1 &&
      Nat.ble (uNumOf es) (Nat.mul 2 (uDenOf es)) &&
      Nat.blt lastP lo &&
      Nat.ble (Nat.mul (uNumOf es) (Nat.add hi 1)) (Nat.mul (Nat.mul 2 (uDenOf es)) hi) &&
      (cond (Nat.blt hi lo)
        (let h2 := Nat.mul hi hi
         Nat.ble hi lastP || isAbundantNat (Nat.mul (lNumOf es) (Nat.add (Nat.add h2 hi) 1)) (Nat.mul (lDenOf es) h2) (lDenOf es))
        (let lm := Nat.sub lo 1
         let lm2 := Nat.mul lm lm
         (Nat.ble lm lastP || isAbundantNat (Nat.mul (lNumOf es) (Nat.add (Nat.add lm2 lm) 1)) (Nat.mul (lDenOf es) lm2) (lDenOf es)) &&
         checkP6Range es (lNumOf es) (lDenOf es) (uNumOf es) (uDenOf es) (lDenOf es) wits (Nat.add (Nat.sub hi lo) 1) lo))
    | .p5Sweep ln ld un ud lo hi depth exceptions =>
      let lN := lNumOf es
      let lD := lDenOf es
      let uN := uNumOf es
      let uD := uDenOf es
      let lm := Nat.sub lo 1
      let lm2 := Nat.mul lm lm
      let base0 := Nat.mul 30 (Nat.div lo 30)
      let div3 := hasPrime 3 es
      Nat.ble rem 2 &&
      Nat.ble 7 lo &&
      Nat.blt 0 ld && Nat.blt 0 ud &&
      Nat.ble (Nat.mul ln lD) (Nat.mul lN ld) &&
      Nat.ble (Nat.mul uN ud) (Nat.mul un uD) &&
      Nat.ble uN (Nat.mul 2 uD) &&
      Nat.blt lastP lo &&
      Nat.ble lo hi &&
      (Nat.ble lm lastP || isAbundantNat (Nat.mul ln (Nat.add (Nat.add lm2 lm) 1)) (Nat.mul ld lm2) lD) &&
      Nat.ble (Nat.mul (Nat.mul un (Nat.add hi 1)) (Nat.add hi 1)) (Nat.mul (Nat.mul (Nat.mul 2 ud) hi) hi) &&
      Nat.blt hi (Nat.add base0 (Nat.mul 30 (Nat.shiftLeft 1 depth))) &&
      cond (Nat.blt 1000000000000000000 lD)
        (sweepWheel (verifyCert fuel) div3 ln ld un ud 1000000000000000000 es rem exceptions lo hi depth base0)
        (cond (Nat.blt 1000000000000 lD)
          (sweepWheel (verifyCert fuel) div3 ln ld un ud 1000000000000 es rem exceptions lo hi depth base0)
          (cond (Nat.blt 2000000 lD)
            (sweepWheel (verifyCert fuel) div3 ln ld un ud 2000000 es rem exceptions lo hi depth base0)
            (sweepWheel (verifyCert fuel) div3 ln ld un ud 1 es rem exceptions lo hi depth base0)))
    | .multilinearResolve lifts =>
      match applyMultilinearLifts lifts es with
      | none => false
      | some es' => isAbundantNat (lNumOf es') (lDenOf es') (lDenOf es')
    | .eulerCeiling _ _ => false
    | .liftExp idx eNext wits c =>
      match applyMultilinearLifts [(idx, eNext, wits)] es with
      | none => false
      | some es' => verifyCert fuel c es' lastP rem

end UALBF.QPN.HagisCohen
