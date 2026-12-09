import UALBF.QPN.ReflectiveCertCore

/-!
# Pure-Kernel 7-Prime Reflective Verifier Core (`3 ∣ N ∧ ω(N) = 7`)

Contains ONLY the pure Lean 4 `Init` (`Nat`/`Bool`/`String`/`List`) certificate
data types and executable verifier functions, with ZERO Mathlib imports.

Shared primality, entry arithmetic, partition state, and witness primitives are
imported from `UALBF.QPN.ReflectiveCertCore`. This module defines the 7-prime
sharded tree types (`Div3Cert`, `ShardSpec`, `LeafReason`), Touchard mod-24
checks, `minExpForDiv3`, and the sharded checker `checkDiv3Omega8`.
-/

namespace UALBF.QPN.Div3Omega8

export UALBF.QPN.ReflectiveCert
  (checkDiv6 hasDivTree isComposite isSmallComp noDivRange noDivisorFrom isPrimeBool
   sigmaPP Entry beqEntry beqEntries PartitionState beqState
   lNumOf lDenOf uNumOf uDenOf hasPrime updateEntry allFixed sigmaModList
   allMod4OneFixed specialFactorCount isAbundantNat prodList prodPredList
   memNat allInRange checkCompOutside ExpWitness checkMod8Invalid lookupExpWit
   checkExpWit checkEvenRange applyMultilinearLifts)

namespace ExpWitness
export UALBF.QPN.ReflectiveCert.ExpWitness (mod8 mod3 cattaneo coprime)
end ExpWitness

abbrev P7Witness := UALBF.QPN.ReflectiveCert.LastPrimeWitness
namespace P7Witness
export UALBF.QPN.ReflectiveCert.LastPrimeWitness (comp minExp split2 modM disc oddSpecial)
end P7Witness

abbrev checkP7Wit := UALBF.QPN.ReflectiveCert.checkLastPrimeWit true
abbrev lookupP7Wit := UALBF.QPN.ReflectiveCert.lookupLastPrimeWit
abbrev checkP7Range := UALBF.QPN.ReflectiveCert.checkLastPrimeRange true

/-! ### Part 1: 7-Prime Specific Helpers -/

/-- Root state for `3 ∣ N ∧ ω(N) = 7`:
    `3` divides `N` with `v_3(N) ≥ 4` (by `val_3_ge_4`), and exactly `6` distinct
    prime factors strictly greater than `3` remain. -/
def PartitionState.root : PartitionState :=
  { entries := [{ p := 3, e := 4, fixed := false }]
    lastP := 3
    rem := 6 }

def fixedSigmaMod (m : Nat) : List Entry → Nat
  | [] => Nat.mod 1 m
  | e :: es =>
    cond e.fixed
      (Nat.mod (Nat.mul (Nat.mod (sigmaPP e.p e.e) m) (fixedSigmaMod m es)) m)
      (fixedSigmaMod m es)

/-- Automatic minimum even valuation lower bound for a prime `p ∣ N` when `3 ∣ N`:
    - `p ≡ 5 (mod 8)` → `6` (by `val_ge_6_of_mod8_5`)
    - `p ≡ 3 (mod 8)` or `p ≡ 1 (mod 3)` → `4` (by `qpn_exp_ge_four_of_mod`)
    - otherwise → `2` (by `qpn_factorization_ge_two`). -/
def minExpForDiv3 (p : Nat) : Nat :=
  cond (Nat.beq (Nat.mod p 8) 5) 6
    (cond (Nat.beq (Nat.mod p 8) 3 || Nat.beq (Nat.mod p 3) 1) 4 2)

def checkTouchardResidues (s : Nat) : Nat → Bool
  | 0 => true
  | r + 1 =>
    let m := Nat.mod (Nat.mul s r) 24
    !(Nat.beq m 3) && !(Nat.beq m 19) && checkTouchardResidues s r

/-! ### Part 2: Leaf Refutations and Sharded Certificate Tree -/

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

/-! ### Part 3: Pure-Kernel Executable Checkers -/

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
