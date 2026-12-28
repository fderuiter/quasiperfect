import Quasiperfect.Kernel.Core.Leaves
import Quasiperfect.Kernel.ReflectiveCertCore
import Quasiperfect.Kernel.TouchardCRTCore
/-!
# Zero-Mathlib Pure-Kernel Periodic Valuation & Relational Floor Screen Core

Pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable checkers for:
1. `d ≤ 31` periodic exponent-congruence screens across all 13 odd primes
   `p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43}`.
2. All 5 relational valuation floor rules:
   - `33 ∣ N → v_3(N) ≥ 12`
   - `133 ∣ N → v_7(N) ≥ 4`
   - `5219 ∣ N → v_17(N) ≥ 8`
   - `93 ∣ N → v_31(N) ≥ 6`
   - `10261 ∣ N → v_31(N) ≥ 6`
3. Additive `PeriodicExpWitness` extending `ExpWitness` without modifying
   `ReflectiveCertCore.lean` (preserving the `.olean` cache across all 721+
   `QuasiperfectCerts` shards).
4. `PeriodicScreenLeaf` and `CombinedScreenLeaf` for polymorphic
   `RefutationTree` verification combining legacy `LeafReason`, all 10 lifted
   `TouchardCRTLeaf` rules, and `PeriodicScreenLeaf` rules.

Contains ZERO Mathlib imports and ZERO `Lean.Data.Json` imports.
-/

namespace UALBF.Kernel.PeriodicScreen

open UALBF.Certificate
open UALBF.QPN.ReflectiveCertCore
open UALBF.Kernel.TouchardCRT

/-- Proven excluded odd-prime orders `d ≤ 31` (`(v_p(N) + 1) % d ≠ 0`) for each
    of the 13 odd primes `p ≤ 43`, matching `UALBF.QPN.PeriodicValuation`. -/
def periodicExcludedOrders (p : Nat) : List Nat :=
  match p with
  | 3 => [3, 7, 11, 17, 19, 23, 31]
  | 5 => [3, 5, 11, 13, 19, 29, 31]
  | 7 => [7, 23, 29, 31]
  | 11 => [3, 5, 7, 11, 13, 19, 23, 31]
  | 13 => [3, 5, 11, 13, 17, 19, 23, 29, 31]
  | 17 => [5, 7, 13, 17, 19, 23, 29, 31]
  | 19 => [3, 5, 7, 11, 13, 19, 23, 31]
  | 23 => [3, 7, 17, 19, 23, 29]
  | 29 => [3, 5, 7, 11, 13, 17, 19, 29, 31]
  | 31 => [5, 11, 13, 23, 29]
  | 37 => [3, 5, 7, 11, 13, 17, 19, 23, 29]
  | 41 => [5, 7, 11, 13, 17, 19, 23, 29, 31]
  | 43 => [3, 7, 11, 17, 19, 31]
  | _ => []

/-- Returns `true` iff exponent `k` for odd prime `p ∈ {3, …, 43}` is ruled out
    by the `d ≤ 31` periodic valuation congruence screen (Cattaneo mod-8 base
    combined with `(k + 1) % d = 0` for a proven excluded order `d ≤ 31`). -/
def checkPeriodicCongruenceInvalid (p k : Nat) : Bool :=
  let ds := periodicExcludedOrders p
  !(ds.isEmpty) &&
    (checkMod8Invalid p k ||
     ds.any (fun d => Nat.beq (Nat.mod (Nat.add k 1) d) 0))

/-- Relational valuation floor rules coupling two prime divisors of `N`. -/
inductive RelationalFloorRule where
  | div33Val3 : RelationalFloorRule
  | div133Val7 : RelationalFloorRule
  | div5219Val17 : RelationalFloorRule
  | div93Val31 : RelationalFloorRule
  | div10261Val31 : RelationalFloorRule
  deriving Repr, BEq

/-- Target prime `p`, companion prime `q`, and minimum exponent floor `eMin`
    for each relational valuation floor rule (`p * q ∣ N → v_p(N) ≥ eMin`). -/
def relationalFloorSpec : RelationalFloorRule → Nat × Nat × Nat
  | .div33Val3 => (3, 11, 12)
  | .div133Val7 => (7, 19, 4)
  | .div5219Val17 => (17, 307, 8)
  | .div93Val31 => (31, 3, 6)
  | .div10261Val31 => (31, 331, 6)

/-- Returns `true` iff `p` matches the rule's target prime, the companion prime
    `q` divides `N` (`hasP q = true`), and `k < eMin`. -/
def checkRelationalFloorInvalid (hasP : Nat → Bool) (rule : RelationalFloorRule)
    (p k : Nat) : Bool :=
  let (pTarget, qComp, eMin) := relationalFloorSpec rule
  Nat.beq p pTarget && hasP pTarget && hasP qComp && Nat.blt k eMin

/-- Additive extended exponent exclusion witness combining `ExpWitness` with
    `d ≤ 31` periodic congruences and the 5 relational valuation floor rules. -/
inductive PeriodicExpWitness where
  | base (w : ExpWitness) : PeriodicExpWitness
  | periodicD31 : PeriodicExpWitness
  | relationalFloor (rule : RelationalFloorRule) : PeriodicExpWitness
  deriving Repr, BEq

/-- Pure-Init executable checker for `PeriodicExpWitness`. -/
def checkPeriodicExpWitness (has3 : Bool) (hasP : Nat → Bool) (p k : Nat) :
    PeriodicExpWitness → Bool
  | .base w => checkExpWitness has3 hasP p k w
  | .periodicD31 => checkPeriodicCongruenceInvalid p k
  | .relationalFloor rule => checkRelationalFloorInvalid hasP rule p k

/-- Leaf refutation rules for `RefutationTree` using `d ≤ 31` periodic
    congruences and relational valuation floors on exact valuations in `BranchCtx`. -/
inductive PeriodicScreenLeaf where
  | periodicExp (p e : Nat) : PeriodicScreenLeaf
  | relationalFloor (rule : RelationalFloorRule) (e : Nat) : PeriodicScreenLeaf
  deriving Repr, BEq

/-- Pure-Init executable verifier for `PeriodicScreenLeaf` in a `BranchCtx`. -/
def checkPeriodicScreenLeaf (leaf : PeriodicScreenLeaf) (ctx : BranchCtx) (_bound : Nat) : Bool :=
  match leaf with
  | .periodicExp p e =>
    ctx.hasExactVal p e && checkPeriodicCongruenceInvalid p (Nat.mul 2 e)
  | .relationalFloor rule e =>
    let (pTarget, qComp, eMin) := relationalFloorSpec rule
    ctx.hasExactVal pTarget e &&
    ctx.primeDivides qComp &&
    Nat.blt (Nat.mul 2 e) eMin

/-- Unified leaf AST combining legacy `LeafReason`, all 10 lifted
    `TouchardCRTLeaf` rules, and `PeriodicScreenLeaf` rules inside a single
    polymorphic `RefutationTree CombinedScreenLeaf`. -/
inductive CombinedScreenLeaf where
  | legacy (reason : LeafReason) : CombinedScreenLeaf
  | touchardCRT (leaf : TouchardCRTLeaf) : CombinedScreenLeaf
  | periodicScreen (leaf : PeriodicScreenLeaf) : CombinedScreenLeaf
  deriving Repr

/-- Pure-Init executable verifier for `CombinedScreenLeaf`. -/
def checkCombinedScreenLeaf (leaf : CombinedScreenLeaf) (ctx : BranchCtx) (bound : Nat) : Bool :=
  match leaf with
  | .legacy reason => checkLeaf reason ctx bound
  | .touchardCRT t => checkTouchardCRTLeaf t ctx bound
  | .periodicScreen s => checkPeriodicScreenLeaf s ctx bound

end UALBF.Kernel.PeriodicScreen
