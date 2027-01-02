import Quasiperfect.Constants
import NumberTheory.ReflectivePrimitives
import NumberTheory.PrimalityCert
/-!
# Shared Zero-Mathlib QPN Reflective Certificate Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`/`Option`) partition-state
types, canonical `ExpWitness`, Cattaneo mod-8 admissibility, Euler ceiling checks,
and executable verifier helpers shared across all QPN reflective verifiers,
with ZERO Mathlib imports and ZERO `Lean.Data.Json` imports.
-/

namespace UALBF.QPN.ReflectiveCertCore

open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert

/-! ### Part 1: Partition-State Entry and Product Helpers -/

/-- Prime-power state entry recording `p^e ∣ N` (with exact valuation if `fixed = true`). -/
structure Entry where
  p : Nat
  e : Nat
  fixed : Bool
deriving Repr, BEq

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

/-! ### Part 3: Canonical Cattaneo Mod-8, Euler Ceiling, and `ExpWitness` Primitives -/

/-- Pure-Init indexed lookup into `List Entry`. -/
def getEntry? : Nat → List Entry → Option Entry
  | _, [] => none
  | 0, x :: _ => some x
  | i + 1, _ :: xs => getEntry? i xs

/-- Cattaneo (1951) modulo-8 admissibility predicate for even exponent `v` of odd prime `p`. -/
def allowedMod8 (p v : Nat) : Bool :=
  let pm8 := Nat.mod p 8
  cond (Nat.beq pm8 1)
    (Nat.beq (Nat.mod v 8) 0 || Nat.beq (Nat.mod v 8) 2)
    (cond (Nat.beq pm8 3)
      (Nat.beq (Nat.mod v 4) 0)
      (cond (Nat.beq pm8 5)
        (Nat.beq (Nat.mod v 8) 0 || Nat.beq (Nat.mod v 8) 6)
        true))

/-- Returns `true` iff even exponent `k` is ruled out for odd prime `p` by Cattaneo (1951)
    mod-8 admissibility (`checkMod8Invalid p k = !(allowedMod8 p k)`). -/
def checkMod8Invalid (p k : Nat) : Bool :=
  !(allowedMod8 p k)

/-- Partitioned Euler-ceiling check backed by `qpn_totient_bound_div_3` (`has3 = true`)
    and `qpn_totient_bound_coprime_3` (`has3 = false`). -/
def isEulerCeilingExceeded (has3 : Bool) (eNum eDen : Nat) : Bool :=
  cond has3
    (Nat.ble (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_3_NUM eDen)
      (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_3_DEN eNum))
    (Nat.ble (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM eDen)
      (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN eNum))

/-- Canonical local exponent exclusion witness proving `v_p(N) ≠ k` for an even `k`:
    - `mod8`: Cattaneo mod-8 admissibility rule (`checkMod8Invalid p k`).
    - `mod3`: Hagis-Cohen mod-3 rule (`3 ∣ N` and either `p ≡ 1 (mod 3) ∧ 3 ∣ (k + 1)`
      or `3 ∣ σ(p^k)`).
    - `cattaneo q`: `q` is a prime (`isPrimeBool q`), `q % 8 ∈ {5, 7}`, and `q ∣ σ(p^k)`.
    - `coprime q`: `q` is in the active prime set (`q ∣ N`) and `q ∣ σ(p^k)`.
    - `cyclotomic r q`: `r` is an odd prime dividing `k + 1` and `q ∣ σ(p^(r - 1))`,
      where `q` is either a Cattaneo prime (`q % 8 ∈ {5, 7}`) or in the active prime set.
    - `certifiedPrime q qCert`: `q` is a `PrimalityCert`-certified prime with `q % 8 ∈ {5, 7}`
      dividing `σ(p^k)` (verified via modular exponentiation without materializing `σ(p^k)`). -/
inductive ExpWitness where
  | mod8 : ExpWitness
  | mod3 : ExpWitness
  | cattaneo (q : Nat) : ExpWitness
  | coprime (q : Nat) : ExpWitness
  | cyclotomic (r q : Nat) : ExpWitness
  | certifiedPrime (q : Nat) (qCert : PrimalityCert) : ExpWitness
  deriving Repr, BEq

/-- Canonical pure-kernel checker for `ExpWitness`, parameterized by `has3` (`3 ∣ N`)
    and `hasP` (`q ∣ N` membership predicate on the active prime set). -/
def checkExpWitness (has3 : Bool) (hasP : Nat → Bool) (p k : Nat) : ExpWitness → Bool
  | .mod8 => checkMod8Invalid p k
  | .mod3 =>
    has3 &&
    ((Nat.beq (Nat.mod p 3) 1 && Nat.beq (Nat.mod (Nat.add k 1) 3) 0) ||
     Nat.beq (Nat.mod (sigmaPP p k) 3) 0)
  | .cattaneo q =>
    isPrimeBool q &&
    (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
    Nat.beq (Nat.mod (sigmaPP p k) q) 0
  | .coprime q =>
    hasP q && Nat.beq (Nat.mod (sigmaPP p k) q) 0
  | .cyclotomic r q =>
    isPrimeBool r && !(Nat.beq r 2) &&
    Nat.beq (Nat.mod (Nat.add k 1) r) 0 &&
    Nat.beq (Nat.mod (sigmaPP p (Nat.sub r 1)) q) 0 &&
    ((isPrimeBool q && (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7)) ||
     hasP q)
  | .certifiedPrime q qCert =>
    cond (Nat.beq qCert.target q)
      (cond (checkPrimalityCert qCert)
        (cond (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7)
          (cond (Nat.beq (Nat.mod (Nat.sub p 1) q) 0)
            (Nat.beq (Nat.mod (Nat.add k 1) q) 0)
            (Nat.beq (modPow p (Nat.add k 1) q) 1))
          false)
        false)
      false

/-- Association-list lookup for `(exponent, ExpWitness)` pairs. -/
def lookupExpWit (k : Nat) : List (Nat × ExpWitness) → Option ExpWitness
  | [] => none
  | (k', w) :: rest => cond (Nat.beq k k') (some w) (lookupExpWit k rest)

/-- Verify `steps` consecutive even exponents `k, k + 2, ...` via `lookupExpWit`. -/
def checkEvenRange (has3 : Bool) (hasP : Nat → Bool) (p : Nat)
    (wits : List (Nat × ExpWitness)) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, k =>
    match lookupExpWit k wits with
    | some w =>
      cond (checkExpWitness has3 hasP p k w)
        (checkEvenRange has3 hasP p wits steps (Nat.add k 2))
        false
    | none => false

/-- Verify that every even exponent `cur, cur + 2, ..., target - 2` is excluded by the
    corresponding witness in the positional list `wits`. -/
def checkExpGap (has3 : Bool) (hasP : Nat → Bool) (p cur target : Nat) :
    List ExpWitness → Bool
  | [] => Nat.beq cur target
  | w :: ws =>
    Nat.blt cur target &&
    checkExpWitness has3 hasP p cur w &&
    checkExpGap has3 hasP p (Nat.add cur 2) target ws

/-- Pure-`Init` Nielsen-sharp doubly exponential unconditional upper bound `F(k)` on any
    quasiperfect number `N` with `ω(N) ≤ k`:
    - `k = 0 ↦ 1`
    - `k ≥ 1 ↦ 2 ^ (4 ^ k)` uniformly for all `k ≥ 1`. -/
def omegaUpperBoundCore (k : Nat) : Nat :=
  cond (Nat.beq k 0) 1 (Nat.pow 2 (Nat.pow 4 k))

/-- Pure-`Init` gap-preserving prefix-aware doubly exponential upper bound `F(m, A, σ(A))`
    matching `UALBF.QPN.UpperBoundByOmega.omegaUpperBoundAux`:
    - `m = 0 ↦ A`
    - `m = 1 ↦ 2 * A^2 + A * ((2 * A - 1) / g)` where `g = max 1 (2 * A - sigA)`
    - `m = 2 ↦ 2 * M^2 + M * qMax` where `d = clamp(sigA, 1, 2 * A - 1)`,
      `qMax = (2 * A * (d + 1) - 1) / g`, and `M = 2 * A * d * qMax` (`O(A^8 / g^2)`)
    - `m ≥ 3 ↦ ⌈4 * C * A^2 / g⌉ ^ (2 ^ (2 * m - 1))` where `C = 1` when `m ≤ sigA + 1`
      and `C = m` otherwise. -/
def omegaUpperBoundAuxCore : Nat → Nat → Nat → Nat
  | 0, A, _ => A
  | 1, A, sigA =>
    let twoA := Nat.mul 2 A
    let g := cond (Nat.blt sigA twoA) (Nat.sub twoA sigA) 1
    Nat.add (Nat.mul 2 (Nat.mul A A)) (Nat.mul A (Nat.div (Nat.sub twoA 1) g))
  | 2, A, sigA =>
    let twoA := Nat.mul 2 A
    let lt := Nat.blt sigA twoA
    let g := cond lt (Nat.sub twoA sigA) 1
    let d := cond lt (cond (Nat.beq sigA 0) 1 sigA) (Nat.sub twoA 1)
    let qMax := Nat.div (Nat.sub (Nat.mul twoA (Nat.add d 1)) 1) g
    let M := Nat.mul (Nat.mul twoA d) qMax
    Nat.add (Nat.mul 2 (Nat.mul M M)) (Nat.mul M qMax)
  | m, A, sigA =>
    let twoA := Nat.mul 2 A
    let g := cond (Nat.blt sigA twoA) (Nat.sub twoA sigA) 1
    let C := cond (Nat.ble m (Nat.add sigA 1)) 1 m
    let num := Nat.mul (Nat.mul 4 C) (Nat.mul A A)
    let base := Nat.div (Nat.add num (Nat.sub g 1)) g
    Nat.pow base (Nat.pow 2 (Nat.sub (Nat.mul 2 m) 1))

/-- Product `∏_{x fixed} x.p ^ x.e` of all fixed prime-power entries in `es`. -/
def fixedProdOf : List Entry → Nat
  | [] => 1
  | x :: xs =>
    cond x.fixed (Nat.mul (Nat.pow x.p x.e) (fixedProdOf xs)) (fixedProdOf xs)

/-- Product `∏_{x fixed} σ(x.p ^ x.e)` of all fixed prime-power entries in `es`. -/
def fixedSigmaOf : List Entry → Nat
  | [] => 1
  | x :: xs =>
    cond x.fixed (Nat.mul (sigmaPP x.p x.e) (fixedSigmaOf xs)) (fixedSigmaOf xs)

/-- Product `∏_{i ≠ idx, x_i fixed} x_i.p ^ x_i.e` of all fixed entries except index `idx`. -/
def fixedProdExcluding : Nat → List Entry → Nat
  | _, [] => 1
  | 0, _ :: xs => fixedProdOf xs
  | i + 1, x :: xs =>
    cond x.fixed
      (Nat.mul (Nat.pow x.p x.e) (fixedProdExcluding i xs))
      (fixedProdExcluding i xs)

/-- Product `∏_{i ≠ idx, x_i fixed} σ(x_i.p ^ x_i.e)` of all fixed entries except index `idx`. -/
def fixedSigmaExcluding : Nat → List Entry → Nat
  | _, [] => 1
  | 0, _ :: xs => fixedSigmaOf xs
  | i + 1, x :: xs =>
    cond x.fixed
      (Nat.mul (sigmaPP x.p x.e) (fixedSigmaExcluding i xs))
      (fixedSigmaExcluding i xs)

/-- Count of unfixed entries (`x.fixed = false`) in `es`. -/
def unfixedCountOf : List Entry → Nat
  | [] => 0
  | x :: xs => cond x.fixed (unfixedCountOf xs) (Nat.add 1 (unfixedCountOf xs))

/-- Total remaining unfixed prime count `unfixedCountOf es + rem`. -/
def remainingUnfixedCount (es : List Entry) (rem : Nat) : Nat :=
  Nat.add (unfixedCountOf es) rem

/-- Pure-`Nat` quadratic cofactor-power ceiling check backed by `qpn_cofactor_pow_sq_bound`:
    returns `true` iff `2 ≤ e`, `2 ∣ e`, and `p^2 + 8 * B ≤ (2 * p^e - p)^2`,
    refuting any quasiperfect `N ≤ B` with exact valuation `p^e ‖ N`. -/
def checkCofactorSqExceeds (p e B : Nat) : Bool :=
  let pPow := Nat.pow p e
  let lhs := Nat.sub (Nat.mul 2 pPow) p
  Nat.ble 2 e &&
  Nat.beq (Nat.mod e 2) 0 &&
  Nat.ble (Nat.add (Nat.mul p p) (Nat.mul 8 B)) (Nat.mul lhs lhs)

/-- Canonical gap-preserving prefix-aware `ω(N)` ceiling check on an `Entry` list with at most
    `rem` additional prime factors outside `es`:
    - When `m = remainingUnfixedCount es rem > 0`, compares
      `omegaUpperBoundAuxCore m (fixedProdOf es) (fixedSigmaOf es)` against `lDenOf es`
      (backed by `qpn_prefix_upper_bound_le`).
    - When `m = 0`, compares `omegaUpperBoundCore (es.length + rem)` against `lDenOf es`. -/
def checkOmegaCeilingEntries (es : List Entry) (rem : Nat) : Bool :=
  let m := remainingUnfixedCount es rem
  cond (Nat.blt 0 m)
    (Nat.ble (omegaUpperBoundAuxCore m (fixedProdOf es) (fixedSigmaOf es)) (lDenOf es))
    (Nat.ble (omegaUpperBoundCore (Nat.add es.length rem)) (lDenOf es))

/-- Canonical generalized cofactor prime-power refutation check on an `Entry` list:
    requires `getEntry? idx es = some x` with `x.fixed = true`, and accepts either:
    1. Full-leaf divisibility (`rem = 0 ∧ allFixed es`) via `qpn_cofactor_pow_dvd`, or
    2. Partial-prefix quadratic cofactor ceiling via `qpn_cofactor_pow_sq_bound` combined with
       `omegaUpperBoundAuxCore (remainingUnfixedCount es rem + 1) (fixedProdExcluding idx es)
        (fixedSigmaExcluding idx es)`. -/
def checkCofactorPowDvdEntries (es : List Entry) (rem idx : Nat) : Bool :=
  match getEntry? idx es with
  | none => false
  | some x =>
    x.fixed &&
    ((Nat.beq rem 0 && allFixed es &&
      (let sigP := sigmaPP x.p x.e
       let pPow := Nat.pow x.p x.e
       let sigAll := lNumOf es
       Nat.blt 0 sigP &&
       Nat.beq (Nat.mod sigAll sigP) 0 &&
       !(Nat.beq (Nat.mod (Nat.sub (Nat.add (Nat.div sigAll sigP) x.p) 1) pPow) 0))) ||
     checkCofactorSqExceeds x.p x.e
       (omegaUpperBoundAuxCore (Nat.add (remainingUnfixedCount es rem) 1)
         (fixedProdExcluding idx es) (fixedSigmaExcluding idx es)))

end UALBF.QPN.ReflectiveCertCore
