import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.Div15MixedCore
import Quasiperfect.Kernel.RefutationTree.Core
/-!
# Pure-Kernel Reflective Checker (`15 ∣ N`, Configs D & E)

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable checker
functions and finite candidate specs with ZERO Mathlib imports.

Refutes two 7-prime `15 ∣ N` all-`v = 2` tail configurations:
- **Config D**: `N = 3^4 * 5^16 * p_1^2 * p_2^2 * p_3^2 * p_4^2 * p_5^2` (`τ(N) = 20,655`)
- **Config E**: `N = 3^12 * 5^6 * p_1^2 * p_2^2 * p_3^2 * p_4^2 * p_5^2` (`τ(N) = 22,113`)

In both configurations, `17 ∤ N` is refuted directly by the Euler product bound
over `{41, 71, 89, 167, 239}`, and `17 ∣ N` (`p_1 = 17`) is reduced via `checkTree1680`
to 8 surviving `p_2` values in Config D and 18 in Config E.
-/

namespace UALBF.QPN.Div15ConfigDE

open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15Mixed

/-! ### Part 1: Exact Constants -/

/-- `N0_D = 3^4 * 5^16`. -/
def N0_D : Nat := 12359619140625

/-- `S0_D = σ(3^4) * σ(5^16) = 121 * 190734863281`. -/
def S0_D : Nat := 23078918457001

/-- `N3_D = 3^4 * 5^16 * 17^2`. -/
def N3_D : Nat := Nat.mul N0_D 289

/-- `S3_D = σ(3^4) * σ(5^16) * σ(17^2)`. -/
def S3_D : Nat := Nat.mul S0_D 307

/-- `N0_E = 3^12 * 5^6`. -/
def N0_E : Nat := 8303765625

/-- `S0_E = σ(3^12) * σ(5^6) = 797161 * 19531`. -/
def S0_E : Nat := 15569351491

/-- `N3_E = 3^12 * 5^6 * 17^2`. -/
def N3_E : Nat := Nat.mul N0_E 289

/-- `S3_E = σ(3^12) * σ(5^6) * σ(17^2)`. -/
def S3_E : Nat := Nat.mul S0_E 307

/-! ### Part 2: Pure-Init Admissibility & Euler Upper Bounds -/

/-- Pure-Init admissibility filter for a prime `p` with `v_p(N) = 2` when `15 ∣ N`. -/
def isAdmissibleV2 (p : Nat) : Bool :=
  (Nat.beq (Nat.mod p 24) 17 || Nat.beq (Nat.mod p 24) 23) &&
  !isTableExcluded p &&
  !isCattaneoBadV2 p &&
  isPrimeBool p

/-- Check `Sp * (hi + 1)^4 ≤ 2 * Np * hi^4`, forcing `min(p2, p3, p4, p5) ≤ hi`. -/
def checkUB4 (Np Sp hi : Nat) : Bool :=
  let u := Nat.add hi 1
  let u2 := Nat.mul u u
  let h2 := Nat.mul hi hi
  Nat.ble (Nat.mul Sp (Nat.mul u2 u2)) (Nat.mul (Nat.mul 2 Np) (Nat.mul h2 h2))

/-- Check `Sp * (hi + 1)^3 ≤ 2 * Np * hi^3`, forcing `min(p3, p4, p5) ≤ hi`. -/
def checkUB3 (Np Sp hi : Nat) : Bool :=
  let u := Nat.add hi 1
  let u3 := Nat.mul (Nat.mul u u) u
  let h3 := Nat.mul (Nat.mul hi hi) hi
  Nat.ble (Nat.mul Sp u3) (Nat.mul (Nat.mul 2 Np) h3)

/-- Binary-tree range checker: verifies `f x = true` for all `x ∈ [x0, min(hi, x0 + 2^depth - 1)]`
    with logarithmic recursion depth. -/
def checkRangeTree (f : Nat → Bool) (hi : Nat) : Nat → Nat → Bool
  | 0, x => cond (Nat.blt hi x) true (f x)
  | depth + 1, x =>
    cond (Nat.blt hi x) true
      (cond (checkRangeTree f hi depth x)
            (checkRangeTree f hi depth (Nat.add x (Nat.shiftLeft 1 depth)))
            false)

/-! ### Part 3: Wheel-1680 `p_3`-Range & `p_2`-Spec Checkers -/

/-- Refute a single `(p2, p3)` pair over `(N4, S4)` using `checkTree1680`. -/
def checkP3Pair (N4 S4 p3 : Nat) : Bool :=
  let p3sq := Nat.mul p3 p3
  let N5 := Nat.mul N4 p3sq
  let S5 := Nat.mul S4 (Nat.add (Nat.add p3sq p3) 1)
  let twoN5 := Nat.mul 2 N5
  cond (Nat.ble twoN5 S5) true
    (let A5 := Nat.sub twoN5 S5
     let hi4 := Nat.add (Nat.div (Nat.mul 2 S5) A5) 2
     let m0 := Nat.div (Nat.add p3 1) 1680
     let mHi := Nat.div hi4 1680
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub mHi m0) 1)) 1
     let ts := targetsForS6 S5
     checkTree1680 A5 S5 ts.1 ts.2.1 ts.2.2.1 ts.2.2.2 hi4 depth m0)

/-- Refute a single `(p2, hi3)` entry over `(N3, S3)`. -/
def checkP2One (N3 S3 p2 hi3 : Nat) : Bool :=
  let p2sq := Nat.mul p2 p2
  let N4 := Nat.mul N3 p2sq
  let S4 := Nat.mul S3 (Nat.add (Nat.add p2sq p2) 1)
  let twoN4 := Nat.mul 2 N4
  cond (Nat.ble twoN4 S4) true
    (let lo := Nat.add p2 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi3 lo) 1)) 1
     checkUB3 N4 S4 hi3 &&
     checkRangeTree (fun p3 => cond (isAdmissibleV2 p3) (checkP3Pair N4 S4 p3) true) hi3 depth lo)

/-- Check `p2 ≤ hi2` and every surviving admissible `p2 ∈ [18, hi2]` is covered by `specs`. -/
def checkP2Cover (N3 S3 hi2 : Nat) (specs : List (Nat × Nat)) : Bool :=
  let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi2 18) 1)) 1
  checkUB4 N3 S3 hi2 &&
  checkRangeTree (fun p2 =>
    cond (isAdmissibleV2 p2)
      (let p2sq := Nat.mul p2 p2
       let N4 := Nat.mul N3 p2sq
       let S4 := Nat.mul S3 (Nat.add (Nat.add p2sq p2) 1)
       cond (Nat.ble (Nat.mul 2 N4) S4) true
         (specs.any (fun e => Nat.beq e.1 p2)))
      true) hi2 depth 18

/-- Check every `(p2, hi3)` entry in `specs` over `(N3, S3)`. -/
def checkP2List (N3 S3 : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (p2, hi3) :: rest =>
    cond (checkP2One N3 S3 p2 hi3) (checkP2List N3 S3 rest) false

/-! ### Part 4: Concrete Specs & RefutationTree Registration -/

/-- Surviving `(p2, hi3)` specs for Config D (`3^4 * 5^16 * 17^2`). -/
def specsD : List (Nat × Nat) :=
  [(167, 1342), (239, 741), (281, 642), (311, 598),
   (353, 555), (383, 533), (449, 499), (479, 488)]

/-- Surviving `(p2, hi3)` specs for Config E (`3^12 * 5^6 * 17^2`), first half. -/
def specsE0 : List (Nat × Nat) :=
  [(281, 5302), (311, 3296), (353, 2318)]

/-- Surviving `(p2, hi3)` specs for Config E (`3^12 * 5^6 * 17^2`), second half. -/
def specsE1 : List (Nat × Nat) :=
  [(383, 1978), (449, 1578), (479, 1470), (593, 1228), (617, 1196),
   (647, 1161), (719, 1095), (743, 1078), (761, 1065), (839, 1021),
   (857, 1012), (881, 1002), (911, 989), (929, 982), (953, 974)]

/-- Full `(p2, hi3)` specs for Config E. -/
def specsE : List (Nat × Nat) := specsE0 ++ specsE1

/-- Leaf check type for Configs D & E, instantiating polymorphic `RefutationTree`. -/
inductive Div15ConfigDECheck where
  | configD : Div15ConfigDECheck
  | configE : Div15ConfigDECheck
  | omegaCeiling (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem : Nat) : Div15ConfigDECheck
  | cofactorPowDvd (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem idx : Nat) : Div15ConfigDECheck
  deriving Repr, BEq

/-- Polymorphic `RefutationTree` instantiation for Configs D & E. -/
abbrev Div15ConfigDETree := UALBF.Kernel.RefutationTree Div15ConfigDECheck

/-- Top-level pure-Init reflective checker for Configs D & E. -/
def checkDiv15ConfigDE : Div15ConfigDECheck → Bool
  | .configD =>
    checkP2Cover N3_D S3_D 485 specsD &&
    checkP2List N3_D S3_D specsD
  | .configE =>
    checkP2Cover N3_E S3_E 968 specsE &&
    checkP2List N3_E S3_E specsE0 &&
    checkP2List N3_E S3_E specsE1
  | .omegaCeiling es rem => UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries es rem
  | .cofactorPowDvd es rem idx => UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries es rem idx

end UALBF.QPN.Div15ConfigDE
