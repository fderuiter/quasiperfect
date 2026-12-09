/-!
# Shared Pure-Kernel Reflective Certificate Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) certificate data types and
executable verifier primitives, with ZERO Mathlib imports.

All hot-path functions use direct `Nat` primitives (`Nat.add`, `Nat.sub`, `Nat.mul`,
`Nat.div`, `Nat.mod`, `Nat.pow`, `Nat.beq`, `Nat.ble`, `Nat.blt`, `Nat.shiftLeft`)
and `cond` (avoiding `ite`/`Decidable` typeclass overhead and `Nat.brecOn`) so that
certificate shards reduce deterministically and rapidly in the Lean 4 kernel via
`decide` or `rfl`.
-/

namespace UALBF.QPN.ReflectiveCert

/-! ### Part 1: Pure-Kernel Primality and Compositeness Checks -/

def checkDiv6 (n d : Nat) : Bool :=
  cond (Nat.blt n (Nat.mul d d)) false
    (cond (Nat.beq (Nat.mod n d) 0) (Nat.blt d n)
      (cond (Nat.beq (Nat.mod n (Nat.add d 2)) 0) (Nat.blt (Nat.add d 2) n) false))

def hasDivTree (n : Nat) : Nat → Nat → Bool
  | 0, d =>
    cond (Nat.beq (Nat.mod n d) 0) (Nat.blt d n)
      (cond (Nat.beq (Nat.mod n (Nat.add d 2)) 0) (Nat.blt (Nat.add d 2) n) false)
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

def noDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (Nat.beq (Nat.mod n d) 0) false
        (noDivisorFrom n (Nat.add d 1) fuel))

def isPrimeCheck (q : Nat) : Bool :=
  cond (Nat.ble q 1) false
    (cond (Nat.beq q 2) true
      (cond (Nat.ble (Nat.mul 1026 1026) q) false
        (noDivRange q 10 2)))

def isPrimeBool (q : Nat) : Bool :=
  cond (Nat.ble q 1) false
    (cond (Nat.beq q 2) true
      (cond (Nat.blt q (Nat.mul 1026 1026))
        (noDivRange q 10 2)
        (noDivisorFrom q 2 q)))

/-! ### Part 2: Executable Arithmetic, Entry, and Partition State -/

def sigmaPP (p e : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.pow p (Nat.add e 1)) 1) (Nat.sub p 1)

structure Entry where
  p : Nat
  e : Nat
  fixed : Bool
deriving Repr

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

def hasPrime (p : Nat) : List Entry → Bool
  | [] => false
  | x :: xs => cond (Nat.beq x.p p) true (hasPrime p xs)

def updateEntry (idx : Nat) (e' : Nat) (f' : Bool) : List Entry → List Entry
  | [] => []
  | x :: xs =>
    match idx with
    | 0 => { x with e := e', fixed := f' } :: xs
    | i + 1 => x :: updateEntry i e' f' xs

def allFixed : List Entry → Bool
  | [] => true
  | x :: xs => x.fixed && allFixed xs

def sigmaModList (m : Nat) : List Entry → Nat
  | [] => Nat.mod 1 m
  | e :: es => Nat.mod (Nat.mul (Nat.mod (sigmaPP e.p e.e) m) (sigmaModList m es)) m

def allMod4OneFixed : List Entry → Bool
  | [] => true
  | x :: xs =>
    cond (Nat.beq (Nat.mod x.p 4) 1) (x.fixed && allMod4OneFixed xs) (allMod4OneFixed xs)

def specialFactorCount : List Entry → Nat
  | [] => 0
  | x :: xs =>
    let rest := specialFactorCount xs
    cond (Nat.beq (Nat.mod x.p 4) 1 && Nat.beq (Nat.mod x.e 4) 2) (Nat.add rest 1) rest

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

/-! ### Part 3: Exponent and Last-Prime Witness Checkers -/

inductive ExpWitness where
  | mod8 : ExpWitness
  | mod3 : ExpWitness
  | cattaneo (q : Nat) : ExpWitness
  | coprime (q : Nat) : ExpWitness
deriving Repr

inductive LastPrimeWitness where
  | comp (d : Nat) : LastPrimeWitness
  | minExp : LastPrimeWitness
  | split2 : LastPrimeWitness
  | modM : LastPrimeWitness
  | disc (s : Nat) : LastPrimeWitness
  | oddSpecial : LastPrimeWitness
deriving Repr

def checkMod8Invalid (p k : Nat) : Bool :=
  let m8 := Nat.mod p 8
  (Nat.beq m8 3 && !(Nat.beq (Nat.mod k 4) 0)) ||
  (Nat.beq m8 5 && !(Nat.beq (Nat.mod k 8) 0) && !(Nat.beq (Nat.mod k 8) 6)) ||
  (Nat.beq m8 1 && !(Nat.beq (Nat.mod k 8) 0) && !(Nat.beq (Nat.mod k 8) 2))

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
    isPrimeBool q && !(Nat.beq q 2) &&
    (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
    Nat.beq (Nat.mod (sigmaPP p k) q) 0
  | .coprime q =>
    hasPrime q es && Nat.beq (Nat.mod (sigmaPP p k) q) 0

def lookupExpWit (k : Nat) : List (Nat × ExpWitness) → Option ExpWitness
  | [] => none
  | (k', w) :: rest => cond (Nat.beq k k') (some w) (lookupExpWit k rest)

def checkEvenRange (es : List Entry) (p : Nat)
    (wits : List (Nat × ExpWitness)) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, k =>
    match lookupExpWit k wits with
    | some w =>
      cond (checkExpWit es p k w)
        (checkEvenRange es p wits steps (Nat.add k 2))
        false
    | none => false

def checkLastPrimeWit (allowOddSpecial : Bool) (es : List Entry)
    (lNum lDen uNum uDen pMin x : Nat) : LastPrimeWitness → Bool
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
  | .oddSpecial =>
    allowOddSpecial &&
    allMod4OneFixed es &&
    Nat.beq (Nat.mod x 4) 3 &&
    Nat.beq (Nat.mod (specialFactorCount es) 2) 0

def lookupLastPrimeWit (x : Nat) : List (Nat × LastPrimeWitness) → Option LastPrimeWitness
  | [] => none
  | (x', w) :: rest => cond (Nat.beq x x') (some w) (lookupLastPrimeWit x rest)

def checkLastPrimeRange (allowOddSpecial : Bool) (es : List Entry)
    (lNum lDen uNum uDen pMin : Nat) (wits : List (Nat × LastPrimeWitness)) :
    Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    let ok :=
      cond (cond (isSmallComp x) true (isComposite x)) true
        (match lookupLastPrimeWit x wits with
         | some w => checkLastPrimeWit allowOddSpecial es lNum lDen uNum uDen pMin x w
         | none => false)
    cond ok
      (checkLastPrimeRange allowOddSpecial es lNum lDen uNum uDen pMin wits steps
        (Nat.add x 1))
      false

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

end UALBF.QPN.ReflectiveCert
