import Quasiperfect.Kernel.CompressionCore
import Quasiperfect.Kernel.LRATCore
import Quasiperfect.Kernel.EllipticTailCertCore
import Quasiperfect.Kernel.ReflectiveCertCore

/-!
# Zero-Mathlib Shared Compression Leaf Payload & `Entry`-State Checkers

Contains ONLY pure Lean 4 `Init` (`Nat`/`Int`/`Bool`/`List`/`Option`) inductive types
and total executable checkers — strictly zero Mathlib and zero `Lean.Data.Json`.

Provides:
1. Pure modular-floor `EllipticTailCert` variant (`checkEllipticTailCertWith`) and
   sharded one-prime / two-prime closure checkers (`checkShardedOnePrimeClosure`,
   `checkShardedTwoPrimeClosure`).
2. Shared zero-Mathlib compression leaf payload (`FarkasLeafCert`, `LRATLeafCert`,
   `EllipticTailBundle`, `CompressionLeaf`) wired into `LeafReason`, `Div3Leaf`,
   `HagisLeaf`, and `SmoothnessLeaf`.
3. Pure-kernel branch-context checkers from `List Entry` state (`Div3Omega8`,
   `HagisCohen`, `SmoothnessStraddle`) to `QPNLinearRow`, `LRATCore` assumption
   clauses, and sharded `EllipticTailBundle` closures.
-/

namespace UALBF.Certificate

open NumberTheory.ReflectivePrimitives
open NumberTheory.PrimalityCert
open UALBF.Certificate.FarkasLP
open UALBF.Certificate.LRATBridge
open UALBF.Certificate.EllipticTailCert
open UALBF.QPN.ReflectiveCertCore

/-! ### Part 1: Modular-Floor Variant & Sharded Elliptic-Tail Closures -/

/-- Pure Layer-2 super-critical floor checker using only `modPrimeFloor` and the
    relational `33 ∣ N` floor (requiring no Layer-3 `improvedPrimeFloorTable` witness). -/
def checkSuperCriticalFloorMod (m0 D p : Nat) : Bool :=
  let div3 := Nat.beq (Nat.mod m0 3) 0
  cond (div3 && Nat.beq p 11 && !(Nat.beq (Nat.mod m0 729) 0))
    true
    (let e := modPrimeFloor div3 p
     let lhs := Nat.mul (Nat.mul 2 (Nat.mul m0 m0)) (Nat.pow p e)
     let rhs := Nat.mul D (sigmaPP p e)
     Nat.ble lhs rhs)

/-- Single-candidate two-prime checker parameterized by `useTable`. -/
def checkTwoPrimePCandMod (m0 D m0sq2 qDepth p : Nat) : Bool :=
  cond (Nat.blt 1 (Nat.gcd m0 p)) true
    (cond (isPrimeSmall p)
      (let lhs := Nat.mul D p
       let rhs := Nat.mul m0sq2 (Nat.sub p 1)
       cond (Nat.ble rhs lhs)
         (checkSuperCriticalFloorMod m0 D p)
         (let gap := Nat.sub rhs lhs
          let qLo := Nat.add p 2
          let qHi := Nat.add qLo (Nat.shiftLeft 2 qDepth)
          cond (Nat.ble rhs (Nat.mul gap qHi))
            (checkTwoPrimeQTree m0 D p rhs gap qDepth qLo)
            false))
      true)

/-- Binary-tree sweep over odd `p` using only `modPrimeFloor`. -/
def checkTwoPrimePTreeMod (m0 D m0sq2 gap0 bound4 qDepth : Nat) : Nat → Nat → Bool
  | 0, p =>
    cond (Nat.ble bound4 (Nat.mul gap0 p)) true
      (checkTwoPrimePCandMod m0 D m0sq2 qDepth p)
  | depth + 1, pLo =>
    cond (Nat.ble bound4 (Nat.mul gap0 pLo)) true
      (cond (checkTwoPrimePTreeMod m0 D m0sq2 gap0 bound4 qDepth depth pLo)
        (checkTwoPrimePTreeMod m0 D m0sq2 gap0 bound4 qDepth depth
          (Nat.add pLo (Nat.shiftLeft 2 depth)))
        false)

/-- Parameterized `EllipticTailCert` checker: when `useTable = true`, delegates to
    `checkEllipticTailCert` (with `improvedPrimeFloorTable`); when `useTable = false`,
    uses pure Layer-2 `modPrimeFloor`. -/
def checkEllipticTailCertWith (useTable : Bool) (c : EllipticTailCert) : Bool :=
  if useTable then
    checkEllipticTailCert c
  else
    match c with
    | .twoPrimeSupercritical m0 D p m0Cert pCert =>
      checkPrefixSigmaSq m0 D m0Cert &&
      Nat.beq pCert.target p &&
      checkPrimalityCert pCert &&
      Nat.beq (Nat.gcd m0 p) 1 &&
      checkSuperCriticalFloorMod m0 D p
    | .twoPrimePRange m0 D m0Cert pLo pDepth qDepth =>
      let m0sq2 := Nat.mul 2 (Nat.mul m0 m0)
      let gap0 := Nat.sub m0sq2 D
      let bound4 := Nat.mul 4 (Nat.mul m0 m0)
      let pHi := Nat.add pLo (Nat.shiftLeft 2 pDepth)
      let maxQ := Nat.add (Nat.add pHi 2) (Nat.shiftLeft 2 qDepth)
      checkPrefixSigmaSq m0 D m0Cert &&
      Nat.blt D m0sq2 &&
      Nat.ble 3 pLo &&
      Nat.beq (Nat.mod pLo 2) 1 &&
      Nat.blt maxQ 1052676 &&
      checkTwoPrimePTreeMod m0 D m0sq2 gap0 bound4 qDepth pDepth pLo
    | .twoPrimeFull m0 D m0Cert pDepth qDepth =>
      let m0sq2 := Nat.mul 2 (Nat.mul m0 m0)
      let gap0 := Nat.sub m0sq2 D
      let bound4 := Nat.mul 4 (Nat.mul m0 m0)
      let pHi := Nat.add 3 (Nat.shiftLeft 2 pDepth)
      let maxQ := Nat.add (Nat.add pHi 2) (Nat.shiftLeft 2 qDepth)
      checkPrefixSigmaSq m0 D m0Cert &&
      Nat.blt D m0sq2 &&
      Nat.ble bound4 (Nat.mul gap0 pHi) &&
      Nat.blt maxQ 1052676 &&
      checkTwoPrimePTreeMod m0 D m0sq2 gap0 bound4 qDepth pDepth 3
    | other => checkEllipticTailCert other

/-- Verify a contiguous sharded list of one-prime certificates covering all odd `p ≥ curLo`
    until `D ≤ curLo * (curLo - 1)` (or terminated by `.onePrimeFull` / `.onePrimeOverflow`). -/
def checkOnePrimeShardList (m0 D curLo : Nat) : List EllipticTailCert → Bool
  | [] => Nat.ble D (Nat.mul curLo (Nat.sub curLo 1))
  | c :: rest =>
    match c with
    | .onePrimeOverflow m0' D' _ =>
      Nat.beq m0' m0 && Nat.beq D' D && checkEllipticTailCert c
    | .onePrimeFull m0' D' _ _ =>
      Nat.beq m0' m0 && Nat.beq D' D && checkEllipticTailCert c
    | .onePrimeRange m0' D' _ lo depth =>
      Nat.beq m0' m0 && Nat.beq D' D && Nat.beq lo curLo &&
      checkEllipticTailCert c &&
      checkOnePrimeShardList m0 D (Nat.add lo (Nat.shiftLeft 2 depth)) rest
    | _ => false

/-- Check that a non-empty list of one-prime certificates closes all one-prime tails
    for `(m0, D)` (supports `.onePrimeOverflow`, `.onePrimeFull`, and sharded `.onePrimeRange`). -/
def checkShardedOnePrimeClosure (m0 D : Nat) (certs : List EllipticTailCert) : Bool :=
  !certs.isEmpty && checkOnePrimeShardList m0 D 3 certs

/-- Consume contiguous `.twoPrimeQRange` shards (and optional `.twoPrimeSubcritical`) for a fixed
    sub-critical odd prime `p` until `rhs ≤ gap * curQ`, returning the remaining shards. -/
def consumeTwoPrimeQRanges (m0 D p rhs gap curQ : Nat) :
    List EllipticTailCert → Option (List EllipticTailCert)
  | [] =>
    if Nat.ble rhs (Nat.mul gap curQ) then some [] else none
  | c :: tl =>
    if Nat.ble rhs (Nat.mul gap curQ) then
      some (c :: tl)
    else
      match c with
      | .twoPrimeSubcritical m0' D' p' _ _ qMin =>
        if Nat.beq m0' m0 && Nat.beq D' D && Nat.beq p' p &&
           Nat.ble qMin curQ && checkEllipticTailCert c then
          some tl
        else
          none
      | .twoPrimeQRange m0' D' p' _ _ qLo qDepth =>
        if Nat.beq m0' m0 && Nat.beq D' D && Nat.beq p' p &&
           Nat.beq qLo curQ && checkEllipticTailCert c then
          consumeTwoPrimeQRanges m0 D p rhs gap
            (Nat.add qLo (Nat.shiftLeft 2 qDepth)) tl
        else
          none
      | _ => none

/-- Verify a contiguous sharded list of two-prime certificates covering all odd `p ≥ curP`
    until `(2 * m0^2 - D) * curP ≥ 4 * m0^2`. Supports `.twoPrimeFull`, `.twoPrimePRange`,
    `.twoPrimeSupercritical`, `.twoPrimeSubcritical`, and `.twoPrimeQRange`. -/
def checkTwoPrimeShardList (useTable : Bool) (m0 D m0sq2 gap0 bound4 : Nat) :
    Nat → Nat → List EllipticTailCert → Bool
  | 0, curP, [] => Nat.ble bound4 (Nat.mul gap0 curP)
  | 0, _, _ :: _ => false
  | _ + 1, curP, [] => Nat.ble bound4 (Nat.mul gap0 curP)
  | fuel + 1, curP, c :: rest =>
    match c with
    | .twoPrimeFull m0' D' _ _ _ =>
      Nat.beq m0' m0 && Nat.beq D' D && checkEllipticTailCertWith useTable c
    | .twoPrimePRange m0' D' _ pLo pDepth _ =>
      Nat.beq m0' m0 && Nat.beq D' D && Nat.beq pLo curP &&
      checkEllipticTailCertWith useTable c &&
      checkTwoPrimeShardList useTable m0 D m0sq2 gap0 bound4 fuel
        (Nat.add pLo (Nat.shiftLeft 2 pDepth)) rest
    | .twoPrimeSupercritical m0' D' p _ _ =>
      Nat.beq m0' m0 && Nat.beq D' D && Nat.beq p curP &&
      checkEllipticTailCertWith useTable c &&
      checkTwoPrimeShardList useTable m0 D m0sq2 gap0 bound4 fuel (Nat.add curP 2) rest
    | .twoPrimeSubcritical m0' D' p _ _ qMin =>
      Nat.beq m0' m0 && Nat.beq D' D && Nat.beq p curP &&
      Nat.ble qMin (Nat.add p 2) &&
      checkEllipticTailCertWith useTable c &&
      checkTwoPrimeShardList useTable m0 D m0sq2 gap0 bound4 fuel (Nat.add curP 2) rest
    | .twoPrimeQRange m0' D' p _ _ qLo qDepth =>
      let lhs := Nat.mul D p
      let rhs := Nat.mul m0sq2 (Nat.sub p 1)
      let gap := Nat.sub rhs lhs
      if Nat.beq m0' m0 && Nat.beq D' D && Nat.beq p curP &&
         Nat.beq qLo (Nat.add p 2) && Nat.blt lhs rhs &&
         checkEllipticTailCert c then
        match consumeTwoPrimeQRanges m0 D p rhs gap
            (Nat.add qLo (Nat.shiftLeft 2 qDepth)) rest with
        | some rest' =>
          checkTwoPrimeShardList useTable m0 D m0sq2 gap0 bound4 fuel (Nat.add curP 2) rest'
        | none => false
      else
        false
    | _ => false

/-- Check that a non-empty list of two-prime certificates closes all ordered two-prime tails
    `3 ≤ p < q` for `(m0, D)`. -/
def checkShardedTwoPrimeClosure (useTable : Bool) (m0 D : Nat)
    (certs : List EllipticTailCert) : Bool :=
  let m0sq2 := Nat.mul 2 (Nat.mul m0 m0)
  let gap0 := Nat.sub m0sq2 D
  let bound4 := Nat.mul 4 (Nat.mul m0 m0)
  !certs.isEmpty && Nat.blt D m0sq2 &&
  checkTwoPrimeShardList useTable m0 D m0sq2 gap0 bound4 certs.length 3 certs

/-! ### Part 2: Shared Zero-Mathlib Compression Leaf Payload -/

/-- Typed QPN Farkas-dual LP leaf certificate. -/
structure FarkasLeafCert where
  basis : List Nat
  rows : List QPNLinearRow
  multipliers : List QNum
  deriving Repr, BEq, Inhabited

/-- Reflective QPN LRAT leaf certificate. -/
structure LRATLeafCert where
  atoms : List QPNAtom
  assumptions : List Clause
  cnf : CNF
  rules : List QPNClauseRule
  proof : LRATProof
  deriving Repr, BEq, Inhabited

/-- Sharded elliptic infinite-tail leaf bundle. -/
structure EllipticTailBundle where
  m0 : Nat
  D : Nat
  m0Cert : FactorCert
  onePrimeCerts : List EllipticTailCert
  twoPrimeCerts : List EllipticTailCert
  deriving Repr, BEq, Inhabited

/-- Shared zero-Mathlib compression leaf payload wired across all DFS verifiers. -/
inductive CompressionLeaf where
  | farkas (cert : FarkasLeafCert)
  | lrat (cert : LRATLeafCert)
  | ellipticTail (bundle : EllipticTailBundle)
  deriving Repr, BEq, Inhabited

/-! ### Part 3: Pure-Kernel `List Entry` Branch-Context Checkers -/

/-- Check that a list of `Nat`s has no duplicates. -/
def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && nodupNat xs

/-- Check whether every entry in `es` has its prime in `basis`. -/
def entriesInBasis (basis : List Nat) : List Entry → Bool
  | [] => true
  | e :: es => memNat e.p basis && entriesInBasis basis es

/-- Check whether `entries` contains a fixed entry `(pa, e, true)` whose `σ(pa^e)` is
    divisible by `pb` (certifying cyclotomic exclusion `¬(pa ∣ N ∧ pb ∣ N)`). -/
def hasCyclotomicExcl (pa pb : Nat) : List Entry → Bool
  | [] => false
  | e :: es =>
    if e.fixed && Nat.beq e.p pa && Nat.blt 1 pb &&
       Nat.beq (Nat.mod (sigmaPP e.p e.e) pb) 0 then
      true
    else
      hasCyclotomicExcl pa pb es

/-- Check whether a prime `p` is excluded by `(entries, tailMin)`: `p < tailMin` and
    `p` is not in `entries`. -/
def isPrimeExcludedEntries (es : List Entry) (tailMin p : Nat) : Bool :=
  Nat.blt p tailMin && !(hasPrime p es)

/-- Check that a `QPNLinearRow` is justified by `(es, tailMin, remCap)`. -/
def checkEntriesQPNRow (es : List Entry) (tailMin : Nat) (remCap : Option Nat)
    (basis : List Nat) : QPNLinearRow → Bool
  | .abundancy tailPrime =>
    nodupNat basis &&
    basis.all (fun p => Nat.ble 2 p) &&
    Nat.ble 2 tailPrime &&
    entriesInBasis basis es &&
    (Nat.ble tailPrime tailMin || remCap == some 0)
  | .cardinality k =>
    match remCap with
    | none => false
    | some r => nodupNat basis && Nat.ble (Nat.add es.length r) k
  | .unitBound j =>
    Nat.blt j basis.length
  | .pairExclusion a b =>
    !(Nat.beq a b) &&
    match basis[a]?, basis[b]? with
    | some pa, some pb =>
      (isPrimeSmall pa && isPrimeExcludedEntries es tailMin pa) ||
      (isPrimeSmall pb && isPrimeExcludedEntries es tailMin pb) ||
      (isPrimeSmall pa && isPrimeSmall pb &&
        (hasCyclotomicExcl pa pb es || hasCyclotomicExcl pb pa es))
    | _, _ => false
  | .dischargingCut coeffs rhs =>
    checkDischargingCut basis coeffs rhs

/-- Check whether a single literal `l` over `atoms` is directly forced true by `(es, tailMin)`. -/
def checkEntriesLit (es : List Entry) (tailMin : Nat)
    (atoms : List QPNAtom) (l : Lit) : Bool :=
  match atoms[l.var]? with
  | none => false
  | some atom =>
    if l.pos then
      match atom with
      | .primeDiv p => hasPrime p es
      | .exactVal p k =>
        es.any (fun e => e.fixed && Nat.beq e.p p && Nat.beq e.e (Nat.mul 2 k))
      | .valGe p k =>
        es.any (fun e => Nat.beq e.p p && Nat.ble k e.e)
      | .sigmaMod _ _ => false
      | .nMod _ _ => false
    else
      match atom with
      | .primeDiv p => isPrimeSmall p && isPrimeExcludedEntries es tailMin p
      | .exactVal p k =>
        es.any (fun e => Nat.beq e.p p &&
          (Nat.blt (Nat.mul 2 k) e.e || (e.fixed && !(Nat.beq e.e (Nat.mul 2 k)))))
      | .valGe p k =>
        es.any (fun e => e.fixed && Nat.beq e.p p && Nat.blt e.e k)
      | .sigmaMod _ _ => false
      | .nMod _ _ => false

/-- Check whether every assumption clause in `assumptions` has a literal forced true by `(es, tailMin)`. -/
def checkEntriesAssumptions (es : List Entry) (tailMin : Nat)
    (atoms : List QPNAtom) (assumptions : List Clause) : Bool :=
  assumptions.all (fun cl => cl.any (checkEntriesLit es tailMin atoms))

/-- Product of `e.p ^ e.e` over all fixed entries in `es`. -/
def fixedEntryProd : List Entry → Nat
  | [] => 1
  | e :: es => cond e.fixed (Nat.mul (Nat.pow e.p e.e) (fixedEntryProd es)) (fixedEntryProd es)

/-- Count of non-fixed entries in `es`. -/
def unfixedCount : List Entry → Nat
  | [] => 0
  | e :: es => cond e.fixed (unfixedCount es) (Nat.add 1 (unfixedCount es))

/-- Pure-kernel checker for `CompressionLeaf` against `List Entry` state
    (shared by `Div3Omega8`, `HagisCohen`, and `SmoothnessStraddle`). -/
def checkEntriesCompressionLeaf (useTable : Bool) (es : List Entry) (tailMin : Nat)
    (remCap : Option Nat) : CompressionLeaf → Bool
  | .farkas fc =>
    checkQPNFarkasCert fc.basis fc.rows fc.multipliers &&
    fc.rows.all (checkEntriesQPNRow es tailMin remCap fc.basis)
  | .lrat lc =>
    checkQPNClauseRules lc.atoms lc.assumptions lc.cnf lc.rules &&
    checkLRAT lc.cnf lc.proof &&
    checkEntriesAssumptions es tailMin lc.atoms lc.assumptions
  | .ellipticTail b =>
    let m0sq := Nat.mul b.m0 b.m0
    let prefixOk :=
      Nat.beq (fixedEntryProd es) m0sq &&
      checkPrefixSigmaSq b.m0 b.D b.m0Cert &&
      !(Nat.beq b.D (Nat.add (Nat.mul 2 m0sq) 1))
    if !prefixOk then false
    else if b.twoPrimeCerts.isEmpty then
      match b.onePrimeCerts with
      | [.onePrimeOverflow m0' D' _] =>
        Nat.beq m0' b.m0 && Nat.beq D' b.D &&
        checkEllipticTailCert (.onePrimeOverflow m0' D' b.m0Cert)
      | _ =>
        match remCap with
        | some r =>
          Nat.ble (Nat.add (unfixedCount es) r) 1 &&
          checkShardedOnePrimeClosure b.m0 b.D b.onePrimeCerts
        | none => false
    else
      match remCap with
      | some r =>
        Nat.ble (Nat.add (unfixedCount es) r) 2 &&
        checkShardedOnePrimeClosure b.m0 b.D b.onePrimeCerts &&
        checkShardedTwoPrimeClosure useTable b.m0 b.D b.twoPrimeCerts
      | none => false

end UALBF.Certificate
