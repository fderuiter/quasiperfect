import Quasiperfect.Kernel.Core.Context
/-!
# Zero-Mathlib Pure-Kernel Lifted Touchard CRT Leaf Core

Pure Lean 4 `Init` (`Nat`/`Bool`/`Option`) leaf AST and executable verifier
for all 10 Touchard CRT reachability theorems in `Quasiperfect.TouchardBridge`:
1. `mod24`: base mod `24` (`3` or `19`)
2. `div3Mod1296`: `3 ∣ N` mod `1296` (`163`)
3. `div5Mod250000`: `5 ∣ N` mod `250000` (`31251`)
4. `div15Mod20250000`: `15 ∣ N` mod `20250000` (`2531251`)
5. `div21Mod3111696`: `21 ∣ N` mod `3111696` (`388963`)
6. `div105Mod48620250000`: `105 ∣ N` mod `48620250000` (`6077531251`)
7. `div33Mod`: `33 ∣ N` mod `16 * 3^12 * 11^16` (`2 * (3^12 * 11^16) + 1`)
8. `coprime15Mod240`: `gcd(N, 15) = 1` mod `240` (`3` or `99`)
9. `uncondMod1296`: unconditional mod `1296` (`28 / 1296` survival set)
10. `uncondMod20250000`: unconditional mod `20250000` (`175028 / 20250000` survival set)

For open suffixes (`fixedSuffix = none`), reachability is checked in `O(log M)`
via `Nat.gcd sigmaPrefix M` divisibility (`target % gcd(sigmaPrefix, M) ≠ 0`),
never by linear `List.range M` enumeration. For fixed suffixes (`some z`),
modular evaluation is performed directly on `sigmaPrefix * σ(z^2)`.

Contains ZERO Mathlib imports and ZERO `Lean.Data.Json` imports.
-/

namespace UALBF.Kernel.TouchardCRT

open UALBF.Certificate

/-- Pure-Init algebraic unreachability test: returns `true` iff `gcd(sigmaPrefix, M) ∤ target`,
    which guarantees `∀ r, (sigmaPrefix * r) % M ≠ target` in `O(log M)` time. -/
def isTargetUnreachable (sigmaPrefix M target : Nat) : Bool :=
  !(Nat.beq (Nat.mod target (Nat.gcd sigmaPrefix M)) 0)

/-- Modulus `16 * 3^12 * 11^16` for the `33 ∣ N` Touchard CRT lift. -/
def TOUCHARD_MOD_33 : Nat :=
  Nat.mul 16 (Nat.mul (Nat.pow 3 12) (Nat.pow 11 16))

/-- Target residue `2 * (3^12 * 11^16) + 1` for the `33 ∣ N` Touchard CRT lift. -/
def TOUCHARD_TARGET_33 : Nat :=
  Nat.add (Nat.mul 2 (Nat.mul (Nat.pow 3 12) (Nat.pow 11 16))) 1

/-- Check whether `sTotal` is admissible for unconditional mod `1296`:
    `sTotal % 16 = 3` and (`sTotal % 81 = 1 ∨ sTotal % 3 = 0`). -/
def isUncondMod1296Admissible (sTotal : Nat) : Bool :=
  Nat.beq (Nat.mod sTotal 16) 3 &&
    (Nat.beq (Nat.mod sTotal 81) 1 || Nat.beq (Nat.mod sTotal 3) 0)

/-- Check whether `sTotal` is admissible for unconditional mod `20250000`:
    `isUncondMod1296Admissible sTotal` and
    (`sTotal % 15625 = 1 ∨ sTotal % 5 ∈ {3, 4}`). -/
def isUncondMod20250000Admissible (sTotal : Nat) : Bool :=
  isUncondMod1296Admissible sTotal &&
    (Nat.beq (Nat.mod sTotal 15625) 1 ||
     Nat.beq (Nat.mod sTotal 5) 3 ||
     Nat.beq (Nat.mod sTotal 5) 4)

/-- Leaf refutation reason covering all 10 Touchard CRT reachability theorems. -/
inductive TouchardCRTLeaf where
  | mod24 (zWitness : Option FactorCert := none) : TouchardCRTLeaf
  | div3Mod1296 (zWitness : Option FactorCert := none) : TouchardCRTLeaf
  | div5Mod250000 (zWitness : Option FactorCert := none) : TouchardCRTLeaf
  | div15Mod20250000 (zWitness : Option FactorCert := none) : TouchardCRTLeaf
  | div21Mod3111696 (zWitness : Option FactorCert := none) : TouchardCRTLeaf
  | div105Mod48620250000 (zWitness : Option FactorCert := none) : TouchardCRTLeaf
  | div33Mod (zWitness : Option FactorCert := none) : TouchardCRTLeaf
  | coprime15Mod240 (zWitness : Option FactorCert := none) : TouchardCRTLeaf
  | uncondMod1296 (zWitness : Option FactorCert := none) : TouchardCRTLeaf
  | uncondMod20250000 (zWitness : Option FactorCert := none) : TouchardCRTLeaf
  deriving Repr, BEq

/-- Helper for single-target modular refutation (`sigma N % M = target`). -/
def checkSingleTarget (ctx : BranchCtx) (zWitness : Option FactorCert)
    (M target : Nat) : Bool :=
  match ctx.fixedSuffix with
  | some z =>
    match sigmaSquareWithWitness z zWitness with
    | some sigZ2 => !(Nat.beq (Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) M) target)
    | none => false
  | none =>
    isTargetUnreachable ctx.sigmaPrefix M target

/-- Helper for two-target modular refutation (`sigma N % M ∈ {t1, t2}`). -/
def checkTwoTargets (ctx : BranchCtx) (zWitness : Option FactorCert)
    (M t1 t2 : Nat) : Bool :=
  match ctx.fixedSuffix with
  | some z =>
    match sigmaSquareWithWitness z zWitness with
    | some sigZ2 =>
      let m := Nat.mod (Nat.mul ctx.sigmaPrefix sigZ2) M
      !(Nat.beq m t1) && !(Nat.beq m t2)
    | none => false
  | none =>
    isTargetUnreachable ctx.sigmaPrefix M t1 &&
    isTargetUnreachable ctx.sigmaPrefix M t2

/-- Pure-Init executable verifier for `TouchardCRTLeaf` in a `BranchCtx`. -/
def checkTouchardCRTLeaf (leaf : TouchardCRTLeaf) (ctx : BranchCtx) (_bound : Nat) : Bool :=
  match leaf with
  | .mod24 zW =>
    checkTwoTargets ctx zW 24 3 19
  | .div3Mod1296 zW =>
    ctx.primeDivides 3 &&
    checkSingleTarget ctx zW 1296 163
  | .div5Mod250000 zW =>
    ctx.primeDivides 5 &&
    checkSingleTarget ctx zW 250000 31251
  | .div15Mod20250000 zW =>
    ctx.primeDivides 3 && ctx.primeDivides 5 &&
    checkSingleTarget ctx zW 20250000 2531251
  | .div21Mod3111696 zW =>
    ctx.primeDivides 3 && ctx.primeDivides 7 &&
    checkSingleTarget ctx zW 3111696 388963
  | .div105Mod48620250000 zW =>
    ctx.primeDivides 3 && ctx.primeDivides 5 && ctx.primeDivides 7 &&
    checkSingleTarget ctx zW 48620250000 6077531251
  | .div33Mod zW =>
    ctx.primeDivides 3 && ctx.primeDivides 11 &&
    checkSingleTarget ctx zW TOUCHARD_MOD_33 TOUCHARD_TARGET_33
  | .coprime15Mod240 zW =>
    ctx.excluded.any (fun p => Nat.beq p 3) &&
    ctx.excluded.any (fun p => Nat.beq p 5) &&
    checkTwoTargets ctx zW 240 3 99
  | .uncondMod1296 zW =>
    match ctx.fixedSuffix with
    | some z =>
      match sigmaSquareWithWitness z zW with
      | some sigZ2 => !(isUncondMod1296Admissible (Nat.mul ctx.sigmaPrefix sigZ2))
      | none => false
    | none =>
      isTargetUnreachable ctx.sigmaPrefix 16 3
  | .uncondMod20250000 zW =>
    match ctx.fixedSuffix with
    | some z =>
      match sigmaSquareWithWitness z zW with
      | some sigZ2 => !(isUncondMod20250000Admissible (Nat.mul ctx.sigmaPrefix sigZ2))
      | none => false
    | none =>
      isTargetUnreachable ctx.sigmaPrefix 16 3 ||
      (isTargetUnreachable ctx.sigmaPrefix 15625 1 &&
       isTargetUnreachable ctx.sigmaPrefix 5 3 &&
       isTargetUnreachable ctx.sigmaPrefix 5 4)

end UALBF.Kernel.TouchardCRT
