import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.Div15ConfigDECore
import Quasiperfect.Kernel.Div15MixedCore
import Quasiperfect.Kernel.RefutationTree.Core
/-!
# Pure-Kernel Reflective Checker (`15 ∣ N`, Config C: `(4, 6, 6, 2^4)`)

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable checker
functions and finite candidate specs with ZERO Mathlib imports.

Refutes `N = 3^4 * 5^6 * q^6 * p_1^2 * p_2^2 * p_3^2 * p_4^2` (`τ(N) = 19,845`):
- Mod-8 congruence `σ(N) ≡ 3 (mod 8)` forces `q % 8 ∈ {5, 7}` (instantly refuting `q = 17`).
- Subcase `17 ∤ N`: forces `q ≤ 80`, leaving `q ∈ {31, 47, 61, 79}`.
- Subcase `17 ∣ N, v_17 = 2` (`p_1 = 17`): four disjoint orderings of `q` among `{p_2, p_3, p_4}`
  (Pos 0..3), using `checkTree1680` (Pos 0, 1), `checkQuadFast` (Pos 2), and
  `checkSexticNoRoot` (Pos 3).
-/

namespace UALBF.QPN.Div15ConfigC

open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15Mixed
open UALBF.QPN.Div15ConfigDE

/-! ### Part 1: Constants & Admissibility -/

/-- `N0 = 3^4 * 5^6 = 1,265,625`. -/
def N0_C : Nat := 1265625

/-- `S0 = σ(3^4) * σ(5^6) = 121 * 19531 = 2,363,251`. -/
def S0_C : Nat := 2363251

/-- Pure-Init admissibility filter for `v_q(N) = 6` when `15 ∣ N`:
    `q > 5`, `q % 8 ∈ {5, 7}`, not excluded by `improvedPrimeFloorTable` (`floor ≥ 8`),
    not Cattaneo-bad for `v = 6`, and prime. -/
def isAdmissibleV6 (q : Nat) : Bool :=
  Nat.blt 5 q &&
  (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
  !isTableExcludedV6 q &&
  !isCattaneoBadV6 q &&
  isPrimeBool q

/-! ### Part 2: Subcase `17 ∤ N` -/

/-- Refute a single `(q, hi1, p1Specs)` entry when `17 ∤ N`. -/
def checkNo17Q (q hi1 : Nat) (p1Specs : List (Nat × Nat)) : Bool :=
  let Nq := Nat.mul N0_C (pow6 q)
  let Sq := Nat.mul S0_C (sigma6 q)
  let twoNq := Nat.mul 2 Nq
  cond (Nat.ble twoNq Sq) true
    (let depth1 := Nat.add (Nat.log2 (Nat.add (Nat.sub hi1 41) 1)) 1
     checkUB4 Nq Sq hi1 &&
     checkRangeTree (fun p1 =>
       cond (isAdmissibleV2 p1 && !Nat.beq p1 q)
         (let p1sq := Nat.mul p1 p1
          let N4 := Nat.mul Nq p1sq
          let S4 := Nat.mul Sq (Nat.add (Nat.add p1sq p1) 1)
          cond (Nat.ble (Nat.mul 2 N4) S4) true
            (p1Specs.any (fun e => Nat.beq e.1 p1)))
         true) hi1 depth1 41 &&
     checkP2List Nq Sq p1Specs)

/-- Verify every surviving admissible `q ∈ [7, 80]` is covered by `no17Specs`. -/
def checkNo17Cover (specs : List (Nat × Nat × List (Nat × Nat))) : Bool :=
  checkRangeTree (fun q =>
    cond (isAdmissibleV6 q)
      (let Nq := Nat.mul N0_C (pow6 q)
       let Sq := Nat.mul S0_C (sigma6 q)
       cond (Nat.ble (Nat.mul 2 Nq) Sq) true
         (specs.any (fun e => Nat.beq e.1 q)))
      true) 80 7 7

/-- Check all entries in `no17Specs`. -/
def checkNo17List : List (Nat × Nat × List (Nat × Nat)) → Bool
  | [] => true
  | (q, hi1, p1s) :: rest =>
    cond (checkNo17Q q hi1 p1s) (checkNo17List rest) false

/-! ### Part 3: Subcase `17 ∣ N, v_17 = 2` (Pos 0..3) -/

/-- Pos 0 (`q < p2 < p3 < p4`): refute a single `(q, hi2)` entry over `(N3, S3)`. -/
def checkPos0One (q hi2 : Nat) : Bool :=
  let N4 := Nat.mul N3 (pow6 q)
  let S4 := Nat.mul S3 (sigma6 q)
  let twoN4 := Nat.mul 2 N4
  cond (Nat.ble twoN4 S4) true
    (let lo := Nat.add q 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi2 lo) 1)) 1
     checkUB3 N4 S4 hi2 &&
     checkRangeTree (fun p2 => cond (isAdmissibleV2 p2) (checkP3Pair N4 S4 p2) true) hi2 depth lo)

/-- Pos 0 coverage: every surviving admissible `q ∈ [18, 485]` is in `specs`. -/
def checkPos0Cover (specs : List (Nat × Nat)) : Bool :=
  checkUB4 N3 S3 485 &&
  checkRangeTree (fun q =>
    cond (isAdmissibleV6 q)
      (let N4 := Nat.mul N3 (pow6 q)
       let S4 := Nat.mul S3 (sigma6 q)
       cond (Nat.ble (Nat.mul 2 N4) S4) true
         (specs.any (fun e => Nat.beq e.1 q)))
      true) 485 9 18

/-- Pos 0 list checker. -/
def checkPos0List : List (Nat × Nat) → Bool
  | [] => true
  | (q, hi2) :: rest => cond (checkPos0One q hi2) (checkPos0List rest) false

/-- Pos 1 (`p2 < q < p3 < p4`): refute a single `(p2, q)` pair over `(N4, S4)`. -/
def checkPos1Pair (N4 S4 q : Nat) : Bool :=
  let N5 := Nat.mul N4 (pow6 q)
  let S5 := Nat.mul S4 (sigma6 q)
  let twoN5 := Nat.mul 2 N5
  cond (Nat.ble twoN5 S5) true
    (let A5 := Nat.sub twoN5 S5
     let hi3 := Nat.add (Nat.div (Nat.mul 2 S5) A5) 2
     let m0 := Nat.div (Nat.add q 1) 1680
     let mHi := Nat.div hi3 1680
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub mHi m0) 1)) 1
     let ts := targetsForS6 S5
     checkTree1680 A5 S5 ts.1 ts.2.1 ts.2.2.1 ts.2.2.2 hi3 depth m0)

/-- Pos 1: refute a single `(p2, hi_b)` entry over `(N3, S3)`. -/
def checkPos1One (p2 hi_b : Nat) : Bool :=
  let p2sq := Nat.mul p2 p2
  let N4 := Nat.mul N3 p2sq
  let S4 := Nat.mul S3 (Nat.add (Nat.add p2sq p2) 1)
  let twoN4 := Nat.mul 2 N4
  cond (Nat.ble twoN4 S4) true
    (let lo := Nat.add p2 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_b lo) 1)) 1
     checkUB3 N4 S4 hi_b &&
     checkRangeTree (fun q => cond (isAdmissibleV6 q) (checkPos1Pair N4 S4 q) true) hi_b depth lo)

/-- Pos 1 list checker. -/
def checkPos1List : List (Nat × Nat) → Bool
  | [] => true
  | (p2, hi_b) :: rest => cond (checkPos1One p2 hi_b) (checkPos1List rest) false

/-- Pos 2 (`p2 < p3 < q < p4`): refute all candidate `q ∈ (p3, hi_c]` for `(N4, S4, p3)`. -/
def checkPos2Pair (N4 S4 p3 : Nat) : Bool :=
  let p3sq := Nat.mul p3 p3
  let N5 := Nat.mul N4 p3sq
  let S5 := Nat.mul S4 (Nat.add (Nat.add p3sq p3) 1)
  let twoN5 := Nat.mul 2 N5
  cond (Nat.ble twoN5 S5) true
    (let A5 := Nat.sub twoN5 S5
     let hi_c := Nat.add (Nat.div (Nat.mul 2 S5) A5) 2
     let lo := Nat.add p3 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_c lo) 1)) 1
     checkRangeTree (fun q =>
       cond ((Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
             !Nat.beq (Nat.mod q 3) 0 && !Nat.beq (Nat.mod q 5) 0 &&
             !Nat.beq (Nat.mod q 7) 0 && !Nat.beq (Nat.mod q 7) 1)
         (checkQuadFast (Nat.mul N5 (pow6 q)) (Nat.mul S5 (sigma6 q)))
         true) hi_c depth lo)

/-- Pos 2: refute a single `(p2, hi_b)` entry over `(N3, S3)`. -/
def checkPos2One (p2 hi_b : Nat) : Bool :=
  let p2sq := Nat.mul p2 p2
  let N4 := Nat.mul N3 p2sq
  let S4 := Nat.mul S3 (Nat.add (Nat.add p2sq p2) 1)
  let twoN4 := Nat.mul 2 N4
  cond (Nat.ble twoN4 S4) true
    (let lo := Nat.add p2 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_b lo) 1)) 1
     checkUB3 N4 S4 hi_b &&
     checkRangeTree (fun p3 => cond (isAdmissibleV2 p3) (checkPos2Pair N4 S4 p3) true) hi_b depth lo)

/-- Pos 2 list checker. -/
def checkPos2List : List (Nat × Nat) → Bool
  | [] => true
  | (p2, hi_b) :: rest => cond (checkPos2One p2 hi_b) (checkPos2List rest) false

/-- Pos 3 (`p2 < p3 < p4 < q`): refute all candidate `p4 ∈ (p3, hi_c]` via `checkSexticNoRoot`. -/
def checkPos3Pair (N4 S4 p3 : Nat) : Bool :=
  let p3sq := Nat.mul p3 p3
  let N5 := Nat.mul N4 p3sq
  let S5 := Nat.mul S4 (Nat.add (Nat.add p3sq p3) 1)
  let twoN5 := Nat.mul 2 N5
  cond (Nat.ble twoN5 S5) true
    (let A5 := Nat.sub twoN5 S5
     let hi_c := Nat.add (Nat.div (Nat.mul 2 S5) A5) 2
     let lo := Nat.add p3 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_c lo) 1)) 1
     checkRangeTree (fun p4 =>
       cond (Nat.beq (Nat.mod p4 24) 17 || Nat.beq (Nat.mod p4 24) 23)
         (let p4sq := Nat.mul p4 p4
          checkSexticNoRoot (Nat.mul N5 p4sq) (Nat.mul S5 (Nat.add (Nat.add p4sq p4) 1)))
         true) hi_c depth lo)

/-- Pos 3: refute a single `(p2, hi_b)` entry over `(N3, S3)`. -/
def checkPos3One (p2 hi_b : Nat) : Bool :=
  let p2sq := Nat.mul p2 p2
  let N4 := Nat.mul N3 p2sq
  let S4 := Nat.mul S3 (Nat.add (Nat.add p2sq p2) 1)
  let twoN4 := Nat.mul 2 N4
  cond (Nat.ble twoN4 S4) true
    (let lo := Nat.add p2 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_b lo) 1)) 1
     checkUB3 N4 S4 hi_b &&
     checkRangeTree (fun p3 => cond (isAdmissibleV2 p3) (checkPos3Pair N4 S4 p3) true) hi_b depth lo)

/-- Pos 3 list checker. -/
def checkPos3List : List (Nat × Nat) → Bool
  | [] => true
  | (p2, hi_b) :: rest => cond (checkPos3One p2 hi_b) (checkPos3List rest) false

/-! ### Part 4: Concrete Specs & RefutationTree Registration -/

/-- Surviving `17 ∤ N` specs for Config C. -/
def no17SpecsC : List (Nat × Nat × List (Nat × Nat)) :=
  [(31, 111, [(41, 268), (71, 138), (89, 122)]),
   (47, 85, [(41, 133), (71, 91)]),
   (61, 77, [(41, 109), (71, 79)]),
   (79, 72, [(41, 96), (71, 72)])]

/-- Pos 0 specs (first half). -/
def pos0SpecsC0 : List (Nat × Nat) :=
  [(149, 1974), (151, 1864), (157, 1609), (167, 1335), (173, 1221)]

/-- Pos 0 specs (second half). -/
def pos0SpecsC1 : List (Nat × Nat) :=
  [(229, 774), (263, 675), (269, 662), (271, 658), (293, 620),
   (311, 596), (317, 589), (349, 557), (359, 549), (367, 543),
   (439, 502), (461, 493), (479, 487)]

/-- Full Pos 0 specs. -/
def pos0SpecsC : List (Nat × Nat) := pos0SpecsC0 ++ pos0SpecsC1

/-- Surviving `p2` specs for Pos 1, 2, 3 (`17 ∣ N, v_17 = 2`). -/
def p2SpecsC_head : List (Nat × Nat) := [(167, 1334)]

def p2SpecsC_tail : List (Nat × Nat) :=
  [(239, 739), (281, 640), (311, 596), (353, 554), (383, 532), (449, 498), (479, 487)]

def p2SpecsC : List (Nat × Nat) := p2SpecsC_head ++ p2SpecsC_tail

/-- Leaf check type for Config C, instantiating polymorphic `RefutationTree`. -/
inductive Div15ConfigCCheck where
  | full : Div15ConfigCCheck
  | omegaCeiling (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem : Nat) : Div15ConfigCCheck
  | cofactorPowDvd (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem idx : Nat) : Div15ConfigCCheck
  deriving Repr, BEq

/-- Polymorphic `RefutationTree` instantiation for Config C. -/
abbrev Div15ConfigCTree := UALBF.Kernel.RefutationTree Div15ConfigCCheck

/-- Top-level pure-Init reflective checker for Config C. -/
def checkDiv15ConfigC : Div15ConfigCCheck → Bool
  | .full =>
    checkNo17Cover no17SpecsC &&
    checkNo17List no17SpecsC &&
    checkPos0Cover pos0SpecsC &&
    checkPos0List pos0SpecsC0 &&
    checkPos0List pos0SpecsC1 &&
    checkP2Cover N3 S3 485 p2SpecsC &&
    checkPos1List p2SpecsC &&
    checkPos2List p2SpecsC_head &&
    checkPos2List p2SpecsC_tail &&
    checkPos3List p2SpecsC
  | .omegaCeiling es rem => UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries es rem
  | .cofactorPowDvd es rem idx => UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries es rem idx

end UALBF.QPN.Div15ConfigC
