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

def checkDiv6 (n d : Nat) : Bool :=
  cond (Nat.blt n (Nat.mul d d)) false
    (cond (Nat.beq (Nat.mod n d) 0) (Nat.blt d n)
      (cond (Nat.beq (Nat.mod n (Nat.add d 2)) 0) (Nat.blt (Nat.add d 2) n) false))

def hasDivTree (n : Nat) : Nat → Nat → Bool
  | 0, d => checkDiv6 n d
  | k + 1, d =>
    cond (Nat.blt n (Nat.mul d d)) false
      (cond (hasDivTree n k d) true
        (hasDivTree n k (Nat.add d (Nat.mul 6 (Nat.shiftLeft 1 k)))))

def isComposite (n : Nat) : Bool :=
  cond (Nat.ble n 1) true
    (cond (Nat.beq n 2) false
      (cond (Nat.beq (Nat.mod n 2) 0) true
        (cond (Nat.beq n 3) false
          (cond (Nat.beq (Nat.mod n 3) 0) true
            (hasDivTree n 7 5)))))

def isSmallComp (n : Nat) : Bool :=
  cond (Nat.ble n 13) false
    (cond (Nat.beq (Nat.mod n 2) 0) true
      (cond (Nat.beq (Nat.mod n 3) 0) true
        (cond (Nat.beq (Nat.mod n 5) 0) true
          (cond (Nat.beq (Nat.mod n 7) 0) true
            (cond (Nat.beq (Nat.mod n 11) 0) true
              (Nat.beq (Nat.mod n 13) 0))))))

def noDivRange (n : Nat) : Nat → Nat → Bool
  | 0, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (!(Nat.beq (Nat.mod n d) 0))
  | k + 1, d =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (noDivRange n k d)
        (noDivRange n k (Nat.add d (Nat.shiftLeft 1 k)))
        false)

def isPrimeCheck (q : Nat) : Bool :=
  cond (Nat.ble q 1) false
    (cond (Nat.beq q 2) true
      (cond (Nat.ble (Nat.mul 1026 1026) q) false
        (noDivRange q 10 2)))

/-! ### Part 2: Executable Arithmetic Helpers -/

def sigmaPP (p e : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow p (Nat.add e 1)) 1) (Nat.sub p 1)

structure Entry where
  p : Nat
  e : Nat
  fixed : Bool

def lNumOf : List Entry → Nat
  | [] => 1
  | x :: xs => Nat.mul (sigmaPP x.p x.e) (lNumOf xs)

def lDenOf : List Entry → Nat
  | [] => 1
  | x :: xs => Nat.mul (Nat.pow x.p x.e) (lDenOf xs)

def uNumOf : List Entry → Nat
  | [] => 1
  | x :: xs =>
    let fac := cond x.fixed (sigmaPP x.p x.e) x.p
    Nat.mul fac (uNumOf xs)

def uDenOf : List Entry → Nat
  | [] => 1
  | x :: xs =>
    let fac := cond x.fixed (Nat.pow x.p x.e) (Nat.sub x.p 1)
    Nat.mul fac (uDenOf xs)

def eNumOf : List Entry → Nat
  | [] => 1
  | x :: xs => Nat.mul x.p (eNumOf xs)

def eDenOf : List Entry → Nat
  | [] => 1
  | x :: xs => Nat.mul (Nat.sub x.p 1) (eDenOf xs)

def hasPrime (p : Nat) : List Entry → Bool
  | [] => false
  | x :: xs => cond (Nat.beq x.p p) true (hasPrime p xs)

def updateEntry (idx : Nat) (e' : Nat) (f' : Bool) : List Entry → List Entry
  | [] => []
  | x :: xs =>
    match idx with
    | 0 => { x with e := e', fixed := f' } :: xs
    | i + 1 => x :: updateEntry i e' f' xs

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

inductive BTree (α : Type) where
  | empty : BTree α
  | node (k : Nat) (v : α) (l r : BTree α) : BTree α

def lookupBTree {α : Type} (x : Nat) : BTree α → Option α
  | .empty => none
  | .node k v l r =>
    cond (Nat.beq x k) (some v)
      (cond (Nat.blt x k) (lookupBTree x l) (lookupBTree x r))

inductive Cert where
  | abundant : Cert
  | deficient (qs : List Nat) (T : Nat) : Cert
  | splitExp (idx eNext : Nat) (wits : List (Nat × ExpWitness)) (cEq cGe : Cert) : Cert
  | branchNext (ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert)) (T : Nat) (cTail : Cert) : Cert
  | lastPrimeRange (lo hi : Nat) (wits : List (Nat × P6Witness)) : Cert
  | p5Sweep (ln ld un ud lo hi depth : Nat)
      (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert)) : Cert
  | multilinearResolve (lifts : List (Nat × Nat × List (Nat × ExpWitness))) : Cert
  | eulerCeiling (ceilNum ceilDen : Nat) : Cert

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

def isAbundantNat (lNum lDen pMin : Nat) : Bool :=
  cond (Nat.blt (Nat.mul 2 lDen) lNum)
    (Nat.blt lDen (Nat.mul (Nat.sub lNum (Nat.mul 2 lDen)) pMin))
    false

def prodList : List Nat → Nat
  | [] => 1
  | q :: qs => Nat.mul q (prodList qs)

def prodPredList : List Nat → Nat
  | [] => 1
  | q :: qs => Nat.mul (Nat.sub q 1) (prodPredList qs)

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => cond (Nat.beq x y) true (memNat x ys)

def allInRange (lo hi : Nat) : List Nat → Bool
  | [] => true
  | q :: qs => Nat.blt lo q && Nat.blt q hi && allInRange lo hi qs

def checkCompOutside (allowed : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    cond (cond (memNat x allowed) true (isComposite x))
      (checkCompOutside allowed steps (Nat.add x 1))
      false

def allFixed : List Entry → Bool
  | [] => true
  | x :: xs => x.fixed && allFixed xs

def sigmaModList (x : Nat) : List Entry → Nat
  | [] => Nat.mod 1 x
  | e :: es => Nat.mod (Nat.mul (Nat.mod (sigmaPP e.p e.e) x) (sigmaModList x es)) x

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

def checkHiLoop (l5n l5d pMin x hi : Nat) : Nat → Bool
  | 0 => false
  | s + 1 =>
    cond (Nat.ble hi x) true
      (let h2 := Nat.mul hi hi
       cond (isAbundantNat (Nat.mul l5n (Nat.add (Nat.add h2 hi) 1)) (Nat.mul l5d h2) pMin) true
         (cond (isSmallComp hi) (checkHiLoop l5n l5d pMin x (Nat.sub hi 1) s) false))

def checkRangeLU (l5n l5d u5n u5d pMin x : Nat) : Bool :=
  cond (isAbundantNat l5n l5d pMin) true
    (let u5d2 := Nat.mul 2 u5d
     cond (Nat.ble u5d2 u5n) false
       (let hi := Nat.div (Nat.sub u5d2 1) (Nat.sub u5d2 u5n)
        checkHiLoop l5n l5d pMin x hi 12))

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

def checkWheelBlock (checkChild : Cert → List Entry → Nat → Nat → Bool)
    (div3 : Bool) (ln ld un ud pMin : Nat) (es : List Entry) (rem : Nat)
    (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert))
    (lo hi base : Nat) : Bool :=
  cond (checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi (Nat.add base 1))
    (cond (checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi (Nat.add base 7))
      (cond (checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi (Nat.add base 11))
        (cond (checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi (Nat.add base 13))
          (cond (checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi (Nat.add base 17))
            (cond (checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi (Nat.add base 19))
              (cond (checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi (Nat.add base 23))
                (checkP5Wheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi (Nat.add base 29))
                false) false) false) false) false) false) false

def sweepWheel (checkChild : Cert → List Entry → Nat → Nat → Bool)
    (div3 : Bool) (ln ld un ud pMin : Nat) (es : List Entry) (rem : Nat)
    (exceptions : BTree (Nat × List (Nat × ExpWitness) × Cert))
    (lo hi : Nat) : Nat → Nat → Bool
  | 0, base =>
    cond (Nat.blt hi base) true
      (checkWheelBlock checkChild div3 ln ld un ud pMin es rem exceptions lo hi base)
  | d + 1, base =>
    cond (Nat.blt hi base) true
      (cond (sweepWheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi d base)
        (sweepWheel checkChild div3 ln ld un ud pMin es rem exceptions lo hi d
          (Nat.add base (Nat.mul 30 (Nat.shiftLeft 1 d))))
        false)

def applyMultilinearLifts :
    List (Nat × Nat × List (Nat × ExpWitness)) → List Entry → Option (List Entry)
  | [], es => some es
  | (idx, eNext, wits) :: rest, es =>
    match es[idx]? with
    | none => none
    | some x =>
      cond (!x.fixed &&
            Nat.beq (Nat.mod x.e 2) 0 &&
            Nat.beq (Nat.mod eNext 2) 0 &&
            Nat.blt x.e eNext &&
            checkEvenRange es x.p wits (Nat.div (Nat.sub eNext x.e) 2) x.e)
        (applyMultilinearLifts rest (updateEntry idx eNext false es))
        none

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

end UALBF.QPN.HagisCohen
