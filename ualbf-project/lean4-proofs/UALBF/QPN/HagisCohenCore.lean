import UALBF.QPN.ReflectiveCertCore

/-!
# Hagis & Cohen (1982) Pure-Kernel Certificate Core

Contains ONLY the pure Lean 4 `Init` (`Nat`/`Bool`) certificate data types and
executable verifier functions, with ZERO Mathlib imports. Shared primality,
entry arithmetic, and witness primitives are imported from
`UALBF.QPN.ReflectiveCertCore` and re-exported in `UALBF.QPN.HagisCohen` for
source compatibility with existing certificate shards and the Rust emitter.
-/

namespace UALBF.QPN.HagisCohen

export UALBF.QPN.ReflectiveCert
  (checkDiv6 hasDivTree isComposite isSmallComp noDivRange isPrimeCheck
   sigmaPP Entry lNumOf lDenOf uNumOf uDenOf hasPrime updateEntry allFixed
   isAbundantNat prodList prodPredList memNat allInRange checkCompOutside
   sigmaModList ExpWitness lookupExpWit checkExpWit checkEvenRange
   applyMultilinearLifts)

namespace ExpWitness
export UALBF.QPN.ReflectiveCert.ExpWitness (mod8 mod3 cattaneo coprime)
end ExpWitness

abbrev P6Witness := UALBF.QPN.ReflectiveCert.LastPrimeWitness
namespace P6Witness
export UALBF.QPN.ReflectiveCert.LastPrimeWitness (comp minExp split2 modM disc)
end P6Witness

abbrev checkP6Wit := UALBF.QPN.ReflectiveCert.checkLastPrimeWit false
abbrev lookupP6Wit := UALBF.QPN.ReflectiveCert.lookupLastPrimeWit
abbrev checkP6Range := UALBF.QPN.ReflectiveCert.checkLastPrimeRange false

/-! ### Hagis-Cohen Certificate Language and Wheel-Sweep Verifier -/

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
         UALBF.QPN.ReflectiveCert.checkLastPrimeRange false es (lNumOf es) (lDenOf es) (uNumOf es) (uDenOf es) (lDenOf es) wits (Nat.add (Nat.sub hi lo) 1) lo))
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

end UALBF.QPN.HagisCohen
