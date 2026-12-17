import NumberTheory.ReflectivePrimitives
/-!
# Shared Zero-Mathlib QPN Reflective Certificate Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`/`Option`) partition-state
types and executable verifier helpers shared across QPN reflective verifiers,
with ZERO Mathlib imports and ZERO `Lean.Data.Json` imports.
-/

namespace UALBF.QPN.ReflectiveCertCore

open NumberTheory.ReflectivePrimitives

/-! ### Part 1: Partition-State Entry and Product Helpers -/

/-- Prime-power state entry recording `p^e ∣ N` (with exact valuation if `fixed = true`). -/
structure Entry where
  p : Nat
  e : Nat
  fixed : Bool
deriving Repr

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

def allFixed : List Entry → Bool
  | [] => true
  | x :: xs => x.fixed && allFixed xs

def sigmaModList (x : Nat) : List Entry → Nat
  | [] => Nat.mod 1 x
  | e :: es => Nat.mod (Nat.mul (Nat.mod (sigmaPP e.p e.e) x) (sigmaModList x es)) x

/-! ### Part 2: Abundancy, Range, Wheel-Sweep, and Multilinear Lift Helpers -/

def isAbundantNat (lNum lDen pMin : Nat) : Bool :=
  cond (Nat.blt (Nat.mul 2 lDen) lNum)
    (Nat.blt lDen (Nat.mul (Nat.sub lNum (Nat.mul 2 lDen)) pMin))
    false

def allInRange (lo hi : Nat) : List Nat → Bool
  | [] => true
  | q :: qs => Nat.blt lo q && Nat.blt q hi && allInRange lo hi qs

def checkCompOutside (allowed : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, x =>
    cond (cond (memNat x allowed) true (isComposite x))
      (checkCompOutside allowed steps (Nat.add x 1))
      false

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

/-- Parameterized mod-30 wheel block checking all 8 coprime residues
    `base + {1, 7, 11, 13, 17, 19, 23, 29}` with `checkPoint`. -/
def checkWheelBlock (checkPoint : Nat → Bool) (base : Nat) : Bool :=
  cond (checkPoint (Nat.add base 1))
    (cond (checkPoint (Nat.add base 7))
      (cond (checkPoint (Nat.add base 11))
        (cond (checkPoint (Nat.add base 13))
          (cond (checkPoint (Nat.add base 17))
            (cond (checkPoint (Nat.add base 19))
              (cond (checkPoint (Nat.add base 23))
                (checkPoint (Nat.add base 29))
                false) false) false) false) false) false) false

/-- Parameterized binary-tree mod-30 wheel sweep over `[base, base + 30 * 2^d)`. -/
def sweepWheel (checkPoint : Nat → Bool) (hi : Nat) : Nat → Nat → Bool
  | 0, base =>
    cond (Nat.blt hi base) true
      (checkWheelBlock checkPoint base)
  | d + 1, base =>
    cond (Nat.blt hi base) true
      (cond (sweepWheel checkPoint hi d base)
        (sweepWheel checkPoint hi d (Nat.add base (Nat.mul 30 (Nat.shiftLeft 1 d))))
        false)

/-- Parameterized multilinear valuation-lift applicator over an arbitrary witness type `W`. -/
def applyMultilinearLifts {W : Type}
    (checkRange : List Entry → Nat → List (Nat × W) → Nat → Nat → Bool) :
    List (Nat × Nat × List (Nat × W)) → List Entry → Option (List Entry)
  | [], es => some es
  | (idx, eNext, wits) :: rest, es =>
    match es[idx]? with
    | none => none
    | some x =>
      cond (!x.fixed &&
            Nat.beq (Nat.mod x.e 2) 0 &&
            Nat.beq (Nat.mod eNext 2) 0 &&
            Nat.blt x.e eNext &&
            checkRange es x.p wits (Nat.div (Nat.sub eNext x.e) 2) x.e)
        (applyMultilinearLifts checkRange rest (updateEntry idx eNext false es))
        none

end UALBF.QPN.ReflectiveCertCore
