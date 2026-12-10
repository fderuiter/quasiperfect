import UALBF.ManifestConstants

/-!
# Pure-Kernel 7-Prime Reflective Verifier Core (`3 ∣ N ∧ ω(N) = 7`)

Contains ONLY the pure Lean 4 `Init` (`Nat`/`Bool`/`String`/`List`) certificate
data types and executable verifier functions, with ZERO Mathlib imports.

Modeled on `UALBF/QPN/HagisCohenCore.lean` and `UALBF/Certificate/Core.lean`:
- All hot-path functions use direct `Nat` primitives (`Nat.add`, `Nat.sub`,
  `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`, `Nat.beq`, `Nat.ble`, `Nat.blt`,
  `Nat.shiftLeft`) and `cond` for fast, deterministic kernel reduction via
  `decide` or `rfl`.
- Supports sharded 7-prime refutation trees via `.shardRef`, `ShardSpec`,
  `checkSkeletonNode`, `checkShardTree`, and `checkDiv3Omega8`, so shard
  modules import ONLY `UALBF.QPN.Div3Omega8Core` (zero Mathlib imports).
- Supports `val_3_ge_4` (root state `3^4`), `qpn_exp_ge_four_of_mod` /
  `val_ge_6_of_mod8_5`, Cattaneo mod-8, Touchard mod-24, odd special factors,
  coprimality, and abundancy starvation/overflow leaves.
-/

namespace UALBF.QPN.Div3Omega8

/-! ### Part 1: Pure-Kernel Primality and Compositeness Checks -/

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

def noDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    cond (Nat.blt n (Nat.mul d d)) true
      (cond (Nat.beq (Nat.mod n d) 0) false
        (noDivisorFrom n (Nat.add d 1) fuel))

def isPrimeBool (q : Nat) : Bool :=
  cond (Nat.ble q 1) false
    (cond (Nat.beq q 2) true
      (cond (Nat.blt q (Nat.mul 1026 1026))
        (noDivRange q 10 2)
        (noDivisorFrom q 2 q)))

/-! ### Part 2: Pure-Kernel Arithmetic and Partition State -/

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

/-- Root state for `3 ∣ N ∧ ω(N) = 7`:
    `3` divides `N` with `v_3(N) ≥ 4` (by `val_3_ge_4`), and exactly `6` distinct
    prime factors strictly greater than `3` remain. -/
def PartitionState.root : PartitionState :=
  { entries := [{ p := 3, e := 4, fixed := false }]
    lastP := 3
    rem := 6 }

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

/-- Automatic minimum even valuation lower bound for a prime `p ∣ N` when `3 ∣ N`:
    - `p ≡ 5 (mod 8)` → `6` (by `val_ge_6_of_mod8_5`)
    - `p ≡ 3 (mod 8)` or `p ≡ 1 (mod 3)` → `4` (by `qpn_exp_ge_four_of_mod`)
    - otherwise → `2` (by `qpn_factorization_ge_two`). -/
def minExpForDiv3 (p : Nat) : Nat :=
  cond (Nat.beq (Nat.mod p 8) 5) 6
    (cond (Nat.beq (Nat.mod p 8) 3 || Nat.beq (Nat.mod p 3) 1) 4 2)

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

def eNumOf : List Entry → Nat
  | [] => 1
  | x :: xs => Nat.mul x.p (eNumOf xs)

def eDenOf : List Entry → Nat
  | [] => 1
  | x :: xs => Nat.mul (Nat.sub x.p 1) (eDenOf xs)

/-- Tightened `3 ∣ N` Euler ceiling check backed by `correction_factor_bound_div_3` /
    `qpn_totient_bound_div_3` (`N / φ(N) < 20522 / 10000`):
    returns `true` if `20522 / 10000 ≤ eNum / eDen`, contradicting `N / φ(N) < 20522 / 10000`. -/
def isEulerCeilingExceeded (eNum eDen : Nat) : Bool :=
  Nat.ble (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_3_NUM eDen)
    (Nat.mul UALBF.Manifest.EULER_CEILING_DIV_3_DEN eNum)

def hasEntryGe (p eMin : Nat) : List Entry → Bool
  | [] => false
  | x :: xs =>
    cond (Nat.beq x.p p && Nat.ble eMin x.e) true (hasEntryGe p eMin xs)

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

def checkTouchardResidues (s : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    let m := Nat.mod (Nat.mul s r) 24
    !(Nat.beq m 3) && !(Nat.beq m 19) && checkTouchardResidues s r

/-! ### Part 3: Witnesses, Leaf Refutations, and Sharded Certificate Tree -/

inductive BTree (α : Type) where
  | empty : BTree α
  | node (k : Nat) (v : α) (l r : BTree α) : BTree α
deriving Repr

def lookupBTree {α : Type} (x : Nat) : BTree α → Option α
  | .empty => none
  | .node k v l r =>
    cond (Nat.beq x k) (some v)
      (cond (Nat.blt x k) (lookupBTree x l) (lookupBTree x r))

def memBTree {α : Type} (x : Nat) : BTree α → Bool
  | .empty => false
  | .node k _ l r =>
    cond (Nat.beq x k) true
      (cond (Nat.blt x k) (memBTree x l) (memBTree x r))

inductive ExpWitness where
  | mod8 : ExpWitness
  | mod3 : ExpWitness
  | cattaneo (q : Nat) : ExpWitness
  | coprime (q : Nat) : ExpWitness
  | cyclotomic (r q : Nat) : ExpWitness
deriving Repr

inductive P7Witness where
  | comp (d : Nat) : P7Witness
  | minExp : P7Witness
  | split2 : P7Witness
  | modM : P7Witness
  | disc (s : Nat) : P7Witness
  | oddSpecial : P7Witness
deriving Repr

inductive LeafReason where
  | abundant : LeafReason
  | abundancyStarvation (qs : List Nat) (T : Nat) : LeafReason
  | tailStarvation : LeafReason
  | mod8Exp (idx : Nat) : LeafReason
  | mod3Exp (idx : Nat) : LeafReason
  | minExpMod (idx : Nat) : LeafReason
  | cattaneoPrime (idx q : Nat) : LeafReason
  | coprime (idx q : Nat) : LeafReason
  | touchardMod24 : LeafReason
  | oddSpecialFactors : LeafReason
  | eulerCeiling : LeafReason
deriving Repr

inductive Div3Cert where
  | leaf (reason : LeafReason) : Div3Cert
  | shardRef (shardId : String) : Div3Cert
  | splitExp (idx eNext : Nat) (wits : List (Nat × ExpWitness)) (cEq cGe : Div3Cert) : Div3Cert
  | branchNext (ps : List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert)) (T : Nat) (cTail : Div3Cert) : Div3Cert
  | lastPrimeRange (lo hi : Nat) (wits : List (Nat × P7Witness)) : Div3Cert
  | twoPrimeSweep (ln ld un ud lo hi depth : Nat)
      (exceptions : BTree (Nat × List (Nat × ExpWitness) × Div3Cert)) : Div3Cert
  | multilinearResolve (lifts : List (Nat × Nat × List (Nat × ExpWitness))) : Div3Cert
  | assumeNotFermatHighExp : Div3Cert
deriving Repr

structure ShardSpec where
  shardId : String
  expectedState : PartitionState
deriving Repr

/-! ### Part 4: Pure-Kernel Executable Checkers -/

def checkMod8Invalid (p k : Nat) : Bool :=
  let m8 := Nat.mod p 8
  (Nat.beq m8 3 && !(Nat.beq (Nat.mod k 4) 0)) ||
  (Nat.beq m8 5 && !(Nat.beq (Nat.mod k 8) 0) && !(Nat.beq (Nat.mod k 8) 6)) ||
  (Nat.beq m8 1 && !(Nat.beq (Nat.mod k 8) 0) && !(Nat.beq (Nat.mod k 8) 2))

def checkExpWit (es : List Entry) (p k : Nat) : ExpWitness → Bool
  | .mod8 => checkMod8Invalid p k
  | .mod3 =>
    (Nat.beq (Nat.mod p 3) 1 && Nat.beq (Nat.mod (Nat.add k 1) 3) 0) ||
    Nat.beq (Nat.mod (sigmaPP p k) 3) 0
  | .cattaneo q =>
    isPrimeBool q && !(Nat.beq q 2) &&
    (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
    Nat.beq (Nat.mod (sigmaPP p k) q) 0
  | .coprime q =>
    hasPrime q es && Nat.beq (Nat.mod (sigmaPP p k) q) 0
  | .cyclotomic r q =>
    isPrimeBool r && !(Nat.beq r 2) &&
    Nat.beq (Nat.mod (Nat.add k 1) r) 0 &&
    Nat.beq (Nat.mod (sigmaPP p (Nat.sub r 1)) q) 0 &&
    ((isPrimeBool q && !(Nat.beq q 2) &&
      (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7)) ||
     hasPrime q es)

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

/-! ### Part 4b: Generalized `rem = 2` Wheel-Sweep Helpers (`twoPrimeSweep`) -/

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
  cond (Nat.ble n 23) false
    (cond (Nat.beq (Nat.mod n 7) 0) true
      (cond (Nat.beq (Nat.mod n 11) 0) true
        (cond (Nat.beq (Nat.mod n 13) 0) true
          (cond (Nat.beq (Nat.mod n 17) 0) true
            (cond (Nat.beq (Nat.mod n 19) 0) true
              (Nat.beq (Nat.mod n 23) 0))))))

/-- Fast single-prime refutation inside a `rem = 2` wheel sweep under `3 ∣ N`:
    integrates `isSmallCompWheel`, the tightened `N / φ(N) < 20522 / 10000`
    Euler ceiling (`isEulerCeilingExceeded`), and `minExpForDiv3` (`e ≥ 6` for
    `x ≡ 5 (mod 8)`, `e ≥ 4` for `x ≡ 3 (mod 8)` or `x ≡ 1 (mod 3)`, and
    `e = 2` vs `e ≥ 4` splitting otherwise). Tries the universal `e ≥ 2` bound
    first to avoid `x⁴`/`x⁶` bigint arithmetic on the common fast path. -/
def checkTwoPrimeFast (useEuler : Bool) (eNum eDen ln ld un ud pMin x : Nat) : Bool :=
  cond (isSmallCompWheel x) true
    (cond (cond useEuler (isEulerCeilingExceeded (Nat.mul eNum x) (Nat.mul eDen (Nat.sub x 1))) false) true
      (let x2 := Nat.mul x x
       let s2 := Nat.add (Nat.add x2 x) 1
       cond (checkRangeLU (Nat.mul ln s2) (Nat.mul ld x2) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x) true
         (let m8 := Nat.mod x 8
          let m3 := Nat.mod x 3
          cond (Nat.beq m8 5)
            (let x4 := Nat.mul x2 x2
             let x6 := Nat.mul x4 x2
             let s6 := Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add x6 (Nat.mul x4 x)) x4) (Nat.mul x2 x)) x2) x) 1
             cond (checkRangeLU (Nat.mul ln s6) (Nat.mul ld x6) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x) true
               (isComposite x))
            (cond (Nat.beq m8 3 || Nat.beq m3 1)
              (let x4 := Nat.mul x2 x2
               let s4 := Nat.add (Nat.add (Nat.add (Nat.add x4 (Nat.mul x2 x)) x2) x) 1
               cond (checkRangeLU (Nat.mul ln s4) (Nat.mul ld x4) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x) true
                 (isComposite x))
              (cond (isComposite x) true
                (cond (checkRangeLU (Nat.mul ln s2) (Nat.mul ld x2) (Nat.mul un s2) (Nat.mul ud x2) pMin x)
                  (let x4 := Nat.mul x2 x2
                   let s4 := Nat.add (Nat.add (Nat.add (Nat.add x4 (Nat.mul x2 x)) x2) x) 1
                   checkRangeLU (Nat.mul ln s4) (Nat.mul ld x4) (Nat.mul un x) (Nat.mul ud (Nat.sub x 1)) pMin x)
                  false))))))

def checkTwoPrimeWheel {α : Type} (useEuler : Bool) (eNum eDen ln ld un ud pMin : Nat)
    (exceptions : BTree α) (lo hi x : Nat) : Bool :=
  cond (Nat.blt x lo) true
    (cond (Nat.blt hi x) true
      (cond (checkTwoPrimeFast useEuler eNum eDen ln ld un ud pMin x) true
        (memBTree x exceptions)))

def checkWheelBlock {α : Type} (useEuler : Bool) (eNum eDen ln ld un ud pMin : Nat)
    (exceptions : BTree α) (lo hi base : Nat) : Bool :=
  cond (checkTwoPrimeWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi (Nat.add base 1))
    (cond (checkTwoPrimeWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi (Nat.add base 7))
      (cond (checkTwoPrimeWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi (Nat.add base 11))
        (cond (checkTwoPrimeWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi (Nat.add base 13))
          (cond (checkTwoPrimeWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi (Nat.add base 17))
            (cond (checkTwoPrimeWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi (Nat.add base 19))
              (cond (checkTwoPrimeWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi (Nat.add base 23))
                (checkTwoPrimeWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi (Nat.add base 29))
                false) false) false) false) false) false) false

def sweepWheel {α : Type} (useEuler : Bool) (eNum eDen ln ld un ud pMin : Nat)
    (exceptions : BTree α) (lo hi : Nat) : Nat → Nat → Bool
  | 0, base =>
    cond (Nat.blt hi base) true
      (checkWheelBlock useEuler eNum eDen ln ld un ud pMin exceptions lo hi base)
  | d + 1, base =>
    cond (Nat.blt hi base) true
      (cond (sweepWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi d base)
        (sweepWheel useEuler eNum eDen ln ld un ud pMin exceptions lo hi d
          (Nat.add base (Nat.mul 30 (Nat.shiftLeft 1 d))))
        false)

def checkTwoPrimeSweepHeader {α : Type} (st : PartitionState)
    (ln ld un ud lo hi depth : Nat) (exceptions : BTree α) : Bool :=
  let lN := lNumOf st.entries
  let lD := lDenOf st.entries
  let uN := uNumOf st.entries
  let uD := uDenOf st.entries
  let eN := eNumOf st.entries
  let eD := eDenOf st.entries
  let lm := Nat.sub lo 1
  let lm2 := Nat.mul lm lm
  let base0 := Nat.mul 30 (Nat.div lo 30)
  let useEuler := isEulerCeilingExceeded (Nat.mul eN lo) (Nat.mul eD (Nat.sub lo 1))
  Nat.beq st.rem 2 &&
  Nat.ble 7 lo &&
  Nat.blt 0 ld && Nat.blt 0 ud &&
  Nat.ble (Nat.mul ln lD) (Nat.mul lN ld) &&
  Nat.ble (Nat.mul uN ud) (Nat.mul un uD) &&
  Nat.ble uN (Nat.mul 2 uD) &&
  Nat.blt st.lastP lo &&
  Nat.ble lo hi &&
  (Nat.ble lm st.lastP ||
   isAbundantNat (Nat.mul ln (Nat.add (Nat.add lm2 lm) 1)) (Nat.mul ld lm2) lD) &&
  Nat.ble (Nat.mul (Nat.mul un (Nat.add hi 1)) (Nat.add hi 1))
    (Nat.mul (Nat.mul (Nat.mul 2 ud) hi) hi) &&
  Nat.blt hi (Nat.add base0 (Nat.mul 30 (Nat.shiftLeft 1 depth))) &&
  cond (Nat.blt 1000000000000000000 lD)
    (sweepWheel useEuler eN eD ln ld un ud 1000000000000000000 exceptions lo hi depth base0)
    (cond (Nat.blt 1000000000000 lD)
      (sweepWheel useEuler eN eD ln ld un ud 1000000000000 exceptions lo hi depth base0)
      (cond (Nat.blt 2000000 lD)
        (sweepWheel useEuler eN eD ln ld un ud 2000000 exceptions lo hi depth base0)
        (sweepWheel useEuler eN eD ln ld un ud 1 exceptions lo hi depth base0)))

def checkLastPrimeRange (st : PartitionState) (lo hi : Nat) (wits : List (Nat × P7Witness)) : Bool :=
  Nat.beq st.rem 1 &&
  Nat.blt st.lastP lo &&
  Nat.ble (Nat.mul (uNumOf st.entries) (Nat.add hi 1)) (Nat.mul (Nat.mul 2 (uDenOf st.entries)) hi) &&
  (cond (Nat.blt hi lo)
    (let h2 := Nat.mul hi hi
     Nat.ble hi st.lastP ||
     isAbundantNat
       (Nat.mul (lNumOf st.entries) (Nat.add (Nat.add h2 hi) 1))
       (Nat.mul (lDenOf st.entries) h2)
       (lDenOf st.entries))
    (let lm := Nat.sub lo 1
     let lm2 := Nat.mul lm lm
     (Nat.ble lm st.lastP ||
      isAbundantNat
        (Nat.mul (lNumOf st.entries) (Nat.add (Nat.add lm2 lm) 1))
        (Nat.mul (lDenOf st.entries) lm2)
        (lDenOf st.entries)) &&
     checkP7Range st.entries (lNumOf st.entries) (lDenOf st.entries)
       (uNumOf st.entries) (uDenOf st.entries) (lDenOf st.entries)
       wits (Nat.add (Nat.sub hi lo) 1) lo))

def checkBranchesFuel (checkChild : Div3Cert → PartitionState → Bool) :
    List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert) → PartitionState → Nat → Bool
  | [], _, _ => true
  | (p, eInit, wits, child) :: rest, st, T =>
    let eMin := minExpForDiv3 p
    Nat.blt st.lastP p && Nat.blt p T &&
    Nat.beq (Nat.mod eInit 2) 0 && Nat.ble eMin eInit &&
    checkEvenRange st.entries p wits (Nat.div (Nat.sub eInit eMin) 2) eMin &&
    checkChild child
      { entries := { p := p, e := eInit, fixed := false } :: st.entries
        lastP := p
        rem := Nat.sub st.rem 1 } &&
    checkBranchesFuel checkChild rest st T

def checkSweepExceptionsFuel (checkChild : Div3Cert → PartitionState → Bool) :
    BTree (Nat × List (Nat × ExpWitness) × Div3Cert) → PartitionState → Bool
  | .empty, _ => true
  | .node k (eInit, wits, child) l r, st =>
    let eMin := minExpForDiv3 k
    Nat.blt st.lastP k &&
    Nat.beq (Nat.mod eInit 2) 0 && Nat.ble eMin eInit &&
    checkEvenRange st.entries k wits (Nat.div (Nat.sub eInit eMin) 2) eMin &&
    checkChild child
      { entries := { p := k, e := eInit, fixed := false } :: st.entries
        lastP := k
        rem := Nat.sub st.rem 1 } &&
    checkSweepExceptionsFuel checkChild l st &&
    checkSweepExceptionsFuel checkChild r st

/-- Fuel-indexed monolithic pure-kernel tree checker (strictly unconditional:
    rejects `.shardRef` and `.assumeNotFermatHighExp`). Uses structural
    recursion on `fuel : Nat` to avoid nested-inductive `brecOn` overhead. -/
def checkNodeFuel : Nat → Div3Cert → PartitionState → Bool
  | 0, _, _ => false
  | fuel + 1, tree, st =>
    match tree with
    | .leaf reason => checkLeaf reason st
    | .shardRef _ => false
    | .assumeNotFermatHighExp => false
    | .splitExp idx eNext wits cEq cGe =>
      match st.entries[idx]? with
      | none => false
      | some x =>
        !x.fixed &&
        Nat.beq (Nat.mod x.e 2) 0 &&
        Nat.beq (Nat.mod eNext 2) 0 &&
        Nat.blt x.e eNext &&
        checkEvenRange st.entries x.p wits
          (Nat.sub (Nat.div (Nat.sub eNext x.e) 2) 1) (Nat.add x.e 2) &&
        checkNodeFuel fuel cEq { st with entries := updateEntry idx x.e true st.entries } &&
        checkNodeFuel fuel cGe { st with entries := updateEntry idx eNext false st.entries }
    | .branchNext ps T cTail =>
      Nat.ble 1 st.rem &&
      Nat.blt st.lastP T &&
      checkCompOutside (ps.map (fun t => t.1)) (Nat.sub (Nat.sub T st.lastP) 1) (Nat.add st.lastP 1) &&
      checkBranchesFuel (checkNodeFuel fuel) ps st T &&
      checkNodeFuel fuel cTail { st with lastP := Nat.sub T 1 }
    | .lastPrimeRange lo hi wits =>
      checkLastPrimeRange st lo hi wits
    | .twoPrimeSweep ln ld un ud lo hi depth exceptions =>
      checkTwoPrimeSweepHeader st ln ld un ud lo hi depth exceptions &&
      checkSweepExceptionsFuel (checkNodeFuel fuel) exceptions st
    | .multilinearResolve lifts =>
      match applyMultilinearLifts lifts st.entries with
      | none => false
      | some es' => isAbundantNat (lNumOf es') (lDenOf es') (lDenOf es')

/-- Monolithic pure-kernel tree checker (strictly unconditional: rejects `.shardRef`
    and `.assumeNotFermatHighExp`). -/
def checkNode (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkNodeFuel 64 tree st

def findShardSpec (specs : List ShardSpec) (shardId : String) : Option ShardSpec :=
  specs.find? (fun s => s.shardId == shardId)

/-- Fuel-indexed skeleton checker accepting `.shardRef` leaves whose
    `ShardSpec.expectedState` matches the current `PartitionState`
    (strictly unconditional: rejects `.assumeNotFermatHighExp`). -/
def checkSkeletonNodeFuel : Nat → Div3Cert → PartitionState → List ShardSpec → Bool
  | 0, _, _, _ => false
  | fuel + 1, tree, st, specs =>
    match tree with
    | .leaf reason => checkLeaf reason st
    | .shardRef shardId =>
      match findShardSpec specs shardId with
      | some spec => beqState spec.expectedState st
      | none => false
    | .assumeNotFermatHighExp => false
    | .splitExp idx eNext wits cEq cGe =>
      match st.entries[idx]? with
      | none => false
      | some x =>
        !x.fixed &&
        Nat.beq (Nat.mod x.e 2) 0 &&
        Nat.beq (Nat.mod eNext 2) 0 &&
        Nat.blt x.e eNext &&
        checkEvenRange st.entries x.p wits
          (Nat.sub (Nat.div (Nat.sub eNext x.e) 2) 1) (Nat.add x.e 2) &&
        checkSkeletonNodeFuel fuel cEq { st with entries := updateEntry idx x.e true st.entries } specs &&
        checkSkeletonNodeFuel fuel cGe { st with entries := updateEntry idx eNext false st.entries } specs
    | .branchNext ps T cTail =>
      Nat.ble 1 st.rem &&
      Nat.blt st.lastP T &&
      checkCompOutside (ps.map (fun t => t.1)) (Nat.sub (Nat.sub T st.lastP) 1) (Nat.add st.lastP 1) &&
      checkBranchesFuel (fun c s => checkSkeletonNodeFuel fuel c s specs) ps st T &&
      checkSkeletonNodeFuel fuel cTail { st with lastP := Nat.sub T 1 } specs
    | .lastPrimeRange lo hi wits =>
      checkLastPrimeRange st lo hi wits
    | .twoPrimeSweep ln ld un ud lo hi depth exceptions =>
      checkTwoPrimeSweepHeader st ln ld un ud lo hi depth exceptions &&
      checkSweepExceptionsFuel (fun c s => checkSkeletonNodeFuel fuel c s specs) exceptions st
    | .multilinearResolve lifts =>
      match applyMultilinearLifts lifts st.entries with
      | none => false
      | some es' => isAbundantNat (lNumOf es') (lDenOf es') (lDenOf es')

/-- Skeleton checker accepting `.shardRef` leaves whose `ShardSpec.expectedState`
    matches the current `PartitionState` (strictly unconditional: rejects
    `.assumeNotFermatHighExp`). -/
def checkSkeletonNode (tree : Div3Cert) (st : PartitionState) (specs : List ShardSpec) : Bool :=
  checkSkeletonNodeFuel 64 tree st specs

/-- Verify a single shard tree under its expected `PartitionState` (rejects nested `.shardRef`
    and `.assumeNotFermatHighExp`). -/
def checkShardTree (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkNode tree st

/-- Top-level pure-kernel checker for a sharded 7-prime refutation tree (`3 ∣ N ∧ ω(N) = 7`).
    Strictly unconditional: rejects `.assumeNotFermatHighExp`. -/
def checkDiv3Omega8 (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert) : Bool :=
  checkSkeletonNode root PartitionState.root specs &&
  specs.all fun spec =>
    match shards spec.shardId with
    | some shardTree => checkShardTree shardTree spec.expectedState
    | none => false

/-! ### Part 5: Explicitly Conditional Fermat-Stem High-Exponent Checker -/

/-- Pure-kernel guard for the isolated conditional leaf `.assumeNotFermatHighExp`.
    Matches ONLY states belonging to the high-exponent `{3, 5}` near-2 Euler-gap tail:
    - Either the canonical 5-prime Fermat stem `{3, 5, 17, 257, 65537}` with
      `v_3 ≥ 12, v_5 ≥ 16, v_17 ≥ 8, v_257 ≥ 16, v_65537 ≥ 10`, `rem = 2`,
      and `65537 ≤ lastP` (where `p₆ ∈ (2^32, 2^33)` for high exponents),
    - Or a 4-prime/5-prime `{3, 5}` high-exponent stem (`3, 5 ∈ entries`, `v_3 ≥ 12`,
      `v_5 ≥ 16`) with `2 ≤ rem ≤ 3` whose Euler upper bound `uNum / uDen < 2` has
      a tiny Euler gap (`(2 * uDen - uNum) * 50000 ≤ 4 * uDen` when `rem = 2`, or
      `17, 257 ∈ entries` with `v_17 ≥ 8, v_257 ≥ 16` when `rem = 3`). -/
def checkFermatHighExpState (st : PartitionState) : Bool :=
  let card7 := Nat.beq (Nat.add st.entries.length st.rem) 7
  let has35 := hasEntryGe 3 12 st.entries && hasEntryGe 5 16 st.entries
  let lN := lNumOf st.entries
  let lD := lDenOf st.entries
  let uN := uNumOf st.entries
  let uD := uDenOf st.entries
  let twoLD := Nat.mul 2 lD
  let fermat5 :=
    Nat.beq st.rem 2 &&
    Nat.ble 65537 st.lastP &&
    has35 &&
    hasEntryGe 17 8 st.entries &&
    hasEntryGe 257 16 st.entries &&
    hasEntryGe 65537 10 st.entries
  let nearTwoTail4 :=
    Nat.beq st.rem 3 &&
    hasPrime 3 st.entries &&
    hasPrime 5 st.entries &&
    Nat.blt uN (Nat.mul 2 uD) &&
    Nat.blt lN twoLD &&
    Nat.ble (Nat.mul (Nat.sub twoLD lN) 100) lD
  let nearTwoTail5 :=
    Nat.beq st.rem 2 &&
    hasPrime 3 st.entries &&
    hasPrime 5 st.entries &&
    Nat.blt uN (Nat.mul 2 uD) &&
    Nat.blt lN twoLD &&
    Nat.ble (Nat.mul (Nat.sub twoLD lN) 50000) (Nat.mul 4 lD)
  card7 && (fermat5 || nearTwoTail4 || nearTwoTail5)

/-- Fuel-indexed conditional monolithic tree checker accepting
    `.assumeNotFermatHighExp` leaves when `checkFermatHighExpState st = true`
    (rejects `.shardRef`). -/
def checkConditionalNodeFuel : Nat → Div3Cert → PartitionState → Bool
  | 0, _, _ => false
  | fuel + 1, tree, st =>
    match tree with
    | .leaf reason => checkLeaf reason st
    | .shardRef _ => false
    | .assumeNotFermatHighExp => checkFermatHighExpState st
    | .splitExp idx eNext wits cEq cGe =>
      match st.entries[idx]? with
      | none => false
      | some x =>
        !x.fixed &&
        Nat.beq (Nat.mod x.e 2) 0 &&
        Nat.beq (Nat.mod eNext 2) 0 &&
        Nat.blt x.e eNext &&
        checkEvenRange st.entries x.p wits
          (Nat.sub (Nat.div (Nat.sub eNext x.e) 2) 1) (Nat.add x.e 2) &&
        checkConditionalNodeFuel fuel cEq { st with entries := updateEntry idx x.e true st.entries } &&
        checkConditionalNodeFuel fuel cGe { st with entries := updateEntry idx eNext false st.entries }
    | .branchNext ps T cTail =>
      Nat.ble 1 st.rem &&
      Nat.blt st.lastP T &&
      checkCompOutside (ps.map (fun t => t.1)) (Nat.sub (Nat.sub T st.lastP) 1) (Nat.add st.lastP 1) &&
      checkBranchesFuel (checkConditionalNodeFuel fuel) ps st T &&
      checkConditionalNodeFuel fuel cTail { st with lastP := Nat.sub T 1 }
    | .lastPrimeRange lo hi wits =>
      checkLastPrimeRange st lo hi wits
    | .twoPrimeSweep ln ld un ud lo hi depth exceptions =>
      checkTwoPrimeSweepHeader st ln ld un ud lo hi depth exceptions &&
      checkSweepExceptionsFuel (checkConditionalNodeFuel fuel) exceptions st
    | .multilinearResolve lifts =>
      match applyMultilinearLifts lifts st.entries with
      | none => false
      | some es' => isAbundantNat (lNumOf es') (lDenOf es') (lDenOf es')

/-- Conditional monolithic tree checker accepting `.assumeNotFermatHighExp` leaves
    when `checkFermatHighExpState st = true` (rejects `.shardRef`). -/
def checkConditionalNode (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkConditionalNodeFuel 64 tree st

/-- Fuel-indexed conditional skeleton checker accepting `.shardRef` and
    `.assumeNotFermatHighExp`. -/
def checkConditionalSkeletonNodeFuel : Nat → Div3Cert → PartitionState → List ShardSpec → Bool
  | 0, _, _, _ => false
  | fuel + 1, tree, st, specs =>
    match tree with
    | .leaf reason => checkLeaf reason st
    | .shardRef shardId =>
      match findShardSpec specs shardId with
      | some spec => beqState spec.expectedState st
      | none => false
    | .assumeNotFermatHighExp => checkFermatHighExpState st
    | .splitExp idx eNext wits cEq cGe =>
      match st.entries[idx]? with
      | none => false
      | some x =>
        !x.fixed &&
        Nat.beq (Nat.mod x.e 2) 0 &&
        Nat.beq (Nat.mod eNext 2) 0 &&
        Nat.blt x.e eNext &&
        checkEvenRange st.entries x.p wits
          (Nat.sub (Nat.div (Nat.sub eNext x.e) 2) 1) (Nat.add x.e 2) &&
        checkConditionalSkeletonNodeFuel fuel cEq { st with entries := updateEntry idx x.e true st.entries } specs &&
        checkConditionalSkeletonNodeFuel fuel cGe { st with entries := updateEntry idx eNext false st.entries } specs
    | .branchNext ps T cTail =>
      Nat.ble 1 st.rem &&
      Nat.blt st.lastP T &&
      checkCompOutside (ps.map (fun t => t.1)) (Nat.sub (Nat.sub T st.lastP) 1) (Nat.add st.lastP 1) &&
      checkBranchesFuel (fun c s => checkConditionalSkeletonNodeFuel fuel c s specs) ps st T &&
      checkConditionalSkeletonNodeFuel fuel cTail { st with lastP := Nat.sub T 1 } specs
    | .lastPrimeRange lo hi wits =>
      checkLastPrimeRange st lo hi wits
    | .twoPrimeSweep ln ld un ud lo hi depth exceptions =>
      checkTwoPrimeSweepHeader st ln ld un ud lo hi depth exceptions &&
      checkSweepExceptionsFuel (fun c s => checkConditionalSkeletonNodeFuel fuel c s specs) exceptions st
    | .multilinearResolve lifts =>
      match applyMultilinearLifts lifts st.entries with
      | none => false
      | some es' => isAbundantNat (lNumOf es') (lDenOf es') (lDenOf es')

/-- Conditional skeleton checker accepting `.shardRef` and `.assumeNotFermatHighExp`. -/
def checkConditionalSkeletonNode (tree : Div3Cert) (st : PartitionState)
    (specs : List ShardSpec) : Bool :=
  checkConditionalSkeletonNodeFuel 64 tree st specs

/-- Verify a single conditional shard tree under its expected `PartitionState`. -/
def checkConditionalShardTree (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkConditionalNode tree st

/-- Top-level pure-kernel checker for a conditional sharded 7-prime refutation tree
    isolating `FermatStemHighExp`. -/
def checkDiv3Omega8Conditional (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert) : Bool :=
  checkConditionalSkeletonNode root PartitionState.root specs &&
  specs.all fun spec =>
    match shards spec.shardId with
    | some shardTree => checkConditionalShardTree shardTree spec.expectedState
    | none => false

end UALBF.QPN.Div3Omega8
