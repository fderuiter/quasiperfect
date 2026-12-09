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

inductive ExpWitness where
  | mod8 : ExpWitness
  | mod3 : ExpWitness
  | cattaneo (q : Nat) : ExpWitness
  | coprime (q : Nat) : ExpWitness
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
deriving Repr

inductive Div3Cert where
  | leaf (reason : LeafReason) : Div3Cert
  | shardRef (shardId : String) : Div3Cert
  | splitExp (idx eNext : Nat) (wits : List (Nat × ExpWitness)) (cEq cGe : Div3Cert) : Div3Cert
  | branchNext (ps : List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert)) (T : Nat) (cTail : Div3Cert) : Div3Cert
  | lastPrimeRange (lo hi : Nat) (wits : List (Nat × P7Witness)) : Div3Cert
  | multilinearResolve (lifts : List (Nat × Nat × List (Nat × ExpWitness))) : Div3Cert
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

/-- Monolithic pure-kernel tree checker (rejects `.shardRef`). -/
def checkNode (tree : Div3Cert) (st : PartitionState) : Bool :=
  match tree with
  | .leaf reason => checkLeaf reason st
  | .shardRef _ => false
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
      checkNode cEq { st with entries := updateEntry idx x.e true st.entries } &&
      checkNode cGe { st with entries := updateEntry idx eNext false st.entries }
  | .branchNext ps T cTail =>
    Nat.ble 1 st.rem &&
    Nat.blt st.lastP T &&
    checkCompOutside (ps.map (fun t => t.1)) (Nat.sub (Nat.sub T st.lastP) 1) (Nat.add st.lastP 1) &&
    checkBranches ps st T &&
    checkNode cTail { st with lastP := Nat.sub T 1 }
  | .lastPrimeRange lo hi wits =>
    checkLastPrimeRange st lo hi wits
  | .multilinearResolve lifts =>
    match applyMultilinearLifts lifts st.entries with
    | none => false
    | some es' => isAbundantNat (lNumOf es') (lDenOf es') (lDenOf es')
where
  checkBranches :
      List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert) → PartitionState → Nat → Bool
    | [], _, _ => true
    | (p, eInit, wits, child) :: rest, st, T =>
      let eMin := minExpForDiv3 p
      Nat.blt st.lastP p && Nat.blt p T &&
      Nat.beq (Nat.mod eInit 2) 0 && Nat.ble eMin eInit &&
      checkEvenRange st.entries p wits (Nat.div (Nat.sub eInit eMin) 2) eMin &&
      checkNode child
        { entries := { p := p, e := eInit, fixed := false } :: st.entries
          lastP := p
          rem := Nat.sub st.rem 1 } &&
      checkBranches rest st T

def findShardSpec (specs : List ShardSpec) (shardId : String) : Option ShardSpec :=
  specs.find? (fun s => s.shardId == shardId)

/-- Skeleton checker accepting `.shardRef` leaves whose `ShardSpec.expectedState`
    matches the current `PartitionState`. -/
def checkSkeletonNode (tree : Div3Cert) (st : PartitionState) (specs : List ShardSpec) : Bool :=
  match tree with
  | .leaf reason => checkLeaf reason st
  | .shardRef shardId =>
    match findShardSpec specs shardId with
    | some spec => beqState spec.expectedState st
    | none => false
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
      checkSkeletonNode cEq { st with entries := updateEntry idx x.e true st.entries } specs &&
      checkSkeletonNode cGe { st with entries := updateEntry idx eNext false st.entries } specs
  | .branchNext ps T cTail =>
    Nat.ble 1 st.rem &&
    Nat.blt st.lastP T &&
    checkCompOutside (ps.map (fun t => t.1)) (Nat.sub (Nat.sub T st.lastP) 1) (Nat.add st.lastP 1) &&
    checkSkeletonBranches ps st T specs &&
    checkSkeletonNode cTail { st with lastP := Nat.sub T 1 } specs
  | .lastPrimeRange lo hi wits =>
    checkLastPrimeRange st lo hi wits
  | .multilinearResolve lifts =>
    match applyMultilinearLifts lifts st.entries with
    | none => false
    | some es' => isAbundantNat (lNumOf es') (lDenOf es') (lDenOf es')
where
  checkSkeletonBranches :
      List (Nat × Nat × List (Nat × ExpWitness) × Div3Cert) →
      PartitionState → Nat → List ShardSpec → Bool
    | [], _, _, _ => true
    | (p, eInit, wits, child) :: rest, st, T, specs =>
      let eMin := minExpForDiv3 p
      Nat.blt st.lastP p && Nat.blt p T &&
      Nat.beq (Nat.mod eInit 2) 0 && Nat.ble eMin eInit &&
      checkEvenRange st.entries p wits (Nat.div (Nat.sub eInit eMin) 2) eMin &&
      checkSkeletonNode child
        { entries := { p := p, e := eInit, fixed := false } :: st.entries
          lastP := p
          rem := Nat.sub st.rem 1 } specs &&
      checkSkeletonBranches rest st T specs

/-- Verify a single shard tree under its expected `PartitionState` (rejects nested `.shardRef`). -/
def checkShardTree (tree : Div3Cert) (st : PartitionState) : Bool :=
  checkNode tree st

/-- Top-level pure-kernel checker for a sharded 7-prime refutation tree (`3 ∣ N ∧ ω(N) = 7`). -/
def checkDiv3Omega8 (root : Div3Cert) (specs : List ShardSpec)
    (shards : String → Option Div3Cert) : Bool :=
  checkSkeletonNode root PartitionState.root specs &&
  specs.all fun spec =>
    match shards spec.shardId with
    | some shardTree => checkShardTree shardTree spec.expectedState
    | none => false

end UALBF.QPN.Div3Omega8
