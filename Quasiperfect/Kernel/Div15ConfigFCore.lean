import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.Div15ConfigBCore
import Quasiperfect.Kernel.Div15ConfigCCore
import Quasiperfect.Kernel.Div15ConfigDECore
import Quasiperfect.Kernel.Div15MixedCore
import Quasiperfect.Kernel.RefutationTree.Core
/-!
# Pure-Kernel Reflective Checker (`15 ∣ N`, Config F: `(4, 6, 4, 4, 2^3)`)

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable checker
functions and finite candidate specs with ZERO Mathlib imports.

Refutes `N = 3^4 * 5^6 * q_1^4 * q_2^4 * p_1^2 * p_2^2 * p_3^2` (`τ(N) = 23,625`):
- Cattaneo's mod-8 rule forces `q_1 % 4 = 3` and `q_2 % 4 = 3` (hence `17 ≠ q_1, q_2`).
- Mod-5 forces `q_1 % 5 ≠ 1` and `q_2 % 5 ≠ 1`.
- Mod-3 congruence `σ(N) ≡ 1 (mod 3)` forces `q_1 % 3 = q_2 % 3` (allowing BOTH
  `q_1 % 3 = q_2 % 3 = 2` and `q_1 % 3 = q_2 % 3 = 1`).
- Subcase `17 ∤ N`: forces `q_1 ≤ 108`, leaving `q_1 ∈ {23, 43}` (4 positions of `q_2`
  among `{p_1, p_2, p_3}`) and `q_1 ∈ {67, 79, 83, 103, 107}` (9 `(q_1, q_2)` pairs).
- Subcase `17 ∣ N` (`p_1 = 17`): 6 disjoint orderings `O0..O5` of `{q_1, q_2, p_2, p_3}`.
-/

namespace UALBF.QPN.Div15ConfigF

open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15ConfigC
open UALBF.QPN.Div15ConfigDE
open UALBF.QPN.Div15Mixed

/-! ### Part 1: Admissibility & Shared Inner Checkers -/

/-- Pure-Init admissibility filter for `v_q(N) = 4` when `15 ∣ N`. -/
def isAdmissibleV4 (q : Nat) : Bool :=
  Nat.blt 5 q &&
  Nat.beq (Nat.mod q 4) 3 &&
  !Nat.beq (Nat.mod q 5) 1 &&
  !isTableExcludedV4 q &&
  !isCattaneoBadV4 q &&
  isPrimeBool q

/-- Check a single `(N5, S5)` prefix for two remaining `v = 2` primes `lo < p_a < p_b`
    using `checkTree1680`. -/
def checkTailV2V2 (N5 S5 lo : Nat) : Bool :=
  let twoN5 := Nat.mul 2 N5
  cond (Nat.ble twoN5 S5) true
    (let A5 := Nat.sub twoN5 S5
     let hi := Nat.add (Nat.div (Nat.mul 2 S5) A5) 2
     let m0 := Nat.div (Nat.add lo 1) 1680
     let mHi := Nat.div hi 1680
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub mHi m0) 1)) 1
     let ts := targetsForS6 S5
     checkTree1680 A5 S5 ts.1 ts.2.1 ts.2.2.1 ts.2.2.2 hi depth m0)

/-- Binary-tree strided range checker: verifies `f (x0 + k * step) = true` for all
    `k < 2^depth` with `x0 + k * step ≤ hi`, in logarithmic recursion depth. -/
def checkStepTree (f : Nat → Bool) (step hi : Nat) : Nat → Nat → Bool
  | 0, x => cond (Nat.blt hi x) true (f x)
  | depth + 1, x =>
    cond (Nat.blt hi x) true
      (cond (checkStepTree f step hi depth x)
            (checkStepTree f step hi depth (Nat.add x (Nat.mul step (Nat.shiftLeft 1 depth))))
            false)

/-- Check a single `(N5, S5)` prefix for `lo < q2 < p_last` (`v_{q2} = 4, v_{p_last} = 2`)
    with `q2 % 12 = r12` and `q2 % 5 ≠ 1`, using strided `checkStepTree` + `checkQuadFast`. -/
def checkTailV4V2 (N5 S5 lo r12 : Nat) : Bool :=
  let twoN5 := Nat.mul 2 N5
  cond (Nat.ble twoN5 S5) true
    (let A5 := Nat.sub twoN5 S5
     let hi := Nat.add (Nat.div (Nat.mul 2 S5) A5) 2
     let start := Nat.add lo 1
     let x0 := Nat.add start (Nat.mod (Nat.sub (Nat.add 12 r12) (Nat.mod start 12)) 12)
     let steps := Nat.div (Nat.sub hi x0) 12
     let depth := Nat.add (Nat.log2 (Nat.add steps 1)) 1
     checkStepTree (fun q2 =>
       cond (Nat.beq (Nat.mod q2 5) 1) true
         (checkQuadFast (Nat.mul N5 (pow4 q2)) (Nat.mul S5 (sigma4 q2)))) 12 hi depth x0)

/-- Check a single `(N5, S5)` prefix for `lo < p_a < q_last` (`v_{p_a} = 2, v_{q_last} = 4`)
    using mod-24 strided `checkStepTree` + `checkQuarticNoRoot`. -/
def checkTailV2V4 (N5 S5 lo : Nat) : Bool :=
  let twoN5 := Nat.mul 2 N5
  cond (Nat.ble twoN5 S5) true
    (let A5 := Nat.sub twoN5 S5
     let hi := Nat.add (Nat.div (Nat.mul 2 S5) A5) 2
     let b0 := Nat.mul 24 (Nat.div (Nat.add lo 1) 24)
     let steps := Nat.div (Nat.sub hi b0) 24
     let depth := Nat.add (Nat.log2 (Nat.add steps 1)) 1
     checkStepTree (fun b =>
       let p17 := Nat.add b 17
       let ok17 := cond (Nat.blt hi p17) true
         (let psq := Nat.mul p17 p17
          checkQuarticNoRoot (Nat.mul N5 psq) (Nat.mul S5 (Nat.add (Nat.add psq p17) 1)))
       cond ok17
         (let p23 := Nat.add b 23
          cond (Nat.blt hi p23) true
            (let psq := Nat.mul p23 p23
             checkQuarticNoRoot (Nat.mul N5 psq) (Nat.mul S5 (Nat.add (Nat.add psq p23) 1))))
         false) 24 hi depth b0)

/-- Check a single `(N5, S5)` prefix for `lo < q1 < q2` (`v_{q1} = v_{q2} = 4`)
    using mod-12 strided `checkStepTree` + `checkQuarticNoRoot`. -/
def checkTailV4V4 (N5 S5 lo : Nat) : Bool :=
  let twoN5 := Nat.mul 2 N5
  cond (Nat.ble twoN5 S5) true
    (let A5 := Nat.sub twoN5 S5
     let hi := Nat.add (Nat.div (Nat.mul 2 S5) A5) 2
     let b0 := Nat.mul 12 (Nat.div (Nat.add lo 1) 12)
     let steps := Nat.div (Nat.sub hi b0) 12
     let depth := Nat.add (Nat.log2 (Nat.add steps 1)) 1
     checkStepTree (fun b =>
       let q7 := Nat.add b 7
       let ok7 := cond (Nat.blt hi q7 || Nat.beq (Nat.mod q7 5) 1) true
         (checkQuarticNoRoot (Nat.mul N5 (pow4 q7)) (Nat.mul S5 (sigma4 q7)))
       cond ok7
         (let q11 := Nat.add b 11
          cond (Nat.blt hi q11 || Nat.beq (Nat.mod q11 5) 1) true
            (checkQuarticNoRoot (Nat.mul N5 (pow4 q11)) (Nat.mul S5 (sigma4 q11))))
         false) 12 hi depth b0)

/-! ### Part 2: Subcase `17 ∣ N` (`O0..O5`) Checkers -/

/-- `O0` (`q1 < q2 < p2 < p3`): refute `(q1, hi_b)` over `(N3, S3)`. -/
def checkO0One (q1 hi_b : Nat) : Bool :=
  let N4 := Nat.mul N3 (pow4 q1)
  let S4 := Nat.mul S3 (sigma4 q1)
  let r3 := Nat.mod q1 3
  cond (Nat.ble (Nat.mul 2 N4) S4) true
    (let lo := Nat.add q1 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_b lo) 1)) 1
     checkUB3 N4 S4 hi_b &&
     checkRangeTree (fun q2 =>
       cond (Nat.beq (Nat.mod q2 3) r3 && isAdmissibleV4 q2)
         (checkTailV2V2 (Nat.mul N4 (pow4 q2)) (Nat.mul S4 (sigma4 q2)) q2)
         true) hi_b depth lo)

def checkO0List : List (Nat × Nat) → Bool
  | [] => true
  | (q1, hi_b) :: rest => cond (checkO0One q1 hi_b) (checkO0List rest) false

/-- `O1` (`q1 < p2 < q2 < p3`): refute `p2 ∈ [lo, hi]` for fixed `q1` over `(N3, S3)`. -/
def checkO1Range (q1 lo hi : Nat) : Bool :=
  let N4 := Nat.mul N3 (pow4 q1)
  let S4 := Nat.mul S3 (sigma4 q1)
  let r12 := Nat.mod q1 12
  let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi lo) 1)) 1
  checkRangeTree (fun p2 =>
    cond (isAdmissibleV2 p2)
      (let psq := Nat.mul p2 p2
       checkTailV4V2 (Nat.mul N4 psq) (Nat.mul S4 (Nat.add (Nat.add psq p2) 1)) p2 r12)
      true) hi depth lo

def checkO1One (q1 hi_b : Nat) : Bool :=
  let N4 := Nat.mul N3 (pow4 q1)
  let S4 := Nat.mul S3 (sigma4 q1)
  cond (Nat.ble (Nat.mul 2 N4) S4) true
    (checkUB3 N4 S4 hi_b && checkO1Range q1 (Nat.add q1 1) hi_b)

def checkO1List : List (Nat × Nat) → Bool
  | [] => true
  | (q1, hi_b) :: rest => cond (checkO1One q1 hi_b) (checkO1List rest) false

/-- `O2` (`q1 < p2 < p3 < q2`): refute `p2 ∈ [lo, hi]` for fixed `q1` over `(N3, S3)`. -/
def checkO2Range (q1 lo hi : Nat) : Bool :=
  let N4 := Nat.mul N3 (pow4 q1)
  let S4 := Nat.mul S3 (sigma4 q1)
  let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi lo) 1)) 1
  checkRangeTree (fun p2 =>
    cond (isAdmissibleV2 p2)
      (let psq := Nat.mul p2 p2
       checkTailV2V4 (Nat.mul N4 psq) (Nat.mul S4 (Nat.add (Nat.add psq p2) 1)) p2)
      true) hi depth lo

def checkO2One (q1 hi_b : Nat) : Bool :=
  let N4 := Nat.mul N3 (pow4 q1)
  let S4 := Nat.mul S3 (sigma4 q1)
  cond (Nat.ble (Nat.mul 2 N4) S4) true
    (checkUB3 N4 S4 hi_b && checkO2Range q1 (Nat.add q1 1) hi_b)

def checkO2List : List (Nat × Nat) → Bool
  | [] => true
  | (q1, hi_b) :: rest => cond (checkO2One q1 hi_b) (checkO2List rest) false

/-- `O3` (`p2 < q1 < q2 < p3`): refute `(p2, hi_b)` over `(N3, S3)`. -/
def checkO3One (p2 hi_b : Nat) : Bool :=
  let psq := Nat.mul p2 p2
  let N4 := Nat.mul N3 psq
  let S4 := Nat.mul S3 (Nat.add (Nat.add psq p2) 1)
  cond (Nat.ble (Nat.mul 2 N4) S4) true
    (let lo := Nat.add p2 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_b lo) 1)) 1
     checkUB3 N4 S4 hi_b &&
     checkRangeTree (fun q1 =>
       cond (isAdmissibleV4 q1)
         (checkTailV4V2 (Nat.mul N4 (pow4 q1)) (Nat.mul S4 (sigma4 q1)) q1 (Nat.mod q1 12))
         true) hi_b depth lo)

def checkO3List : List (Nat × Nat) → Bool
  | [] => true
  | (p2, hi_b) :: rest => cond (checkO3One p2 hi_b) (checkO3List rest) false

/-- `O4` (`p2 < q1 < p3 < q2`): refute `(p2, hi_b)` over `(N3, S3)`. -/
def checkO4One (p2 hi_b : Nat) : Bool :=
  let psq := Nat.mul p2 p2
  let N4 := Nat.mul N3 psq
  let S4 := Nat.mul S3 (Nat.add (Nat.add psq p2) 1)
  cond (Nat.ble (Nat.mul 2 N4) S4) true
    (let lo := Nat.add p2 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_b lo) 1)) 1
     checkUB3 N4 S4 hi_b &&
     checkRangeTree (fun q1 =>
       cond (isAdmissibleV4 q1)
         (checkTailV2V4 (Nat.mul N4 (pow4 q1)) (Nat.mul S4 (sigma4 q1)) q1)
         true) hi_b depth lo)

def checkO4List : List (Nat × Nat) → Bool
  | [] => true
  | (p2, hi_b) :: rest => cond (checkO4One p2 hi_b) (checkO4List rest) false

/-- `O5` (`p2 < p3 < q1 < q2`): refute `(p2, hi_b)` over `(N3, S3)`. -/
def checkO5One (p2 hi_b : Nat) : Bool :=
  let psq := Nat.mul p2 p2
  let N4 := Nat.mul N3 psq
  let S4 := Nat.mul S3 (Nat.add (Nat.add psq p2) 1)
  cond (Nat.ble (Nat.mul 2 N4) S4) true
    (let lo := Nat.add p2 1
     let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_b lo) 1)) 1
     checkUB3 N4 S4 hi_b &&
     checkRangeTree (fun p3 =>
       cond (isAdmissibleV2 p3)
         (let p3sq := Nat.mul p3 p3
          checkTailV4V4 (Nat.mul N4 p3sq) (Nat.mul S4 (Nat.add (Nat.add p3sq p3) 1)) p3)
         true) hi_b depth lo)

def checkO5List : List (Nat × Nat) → Bool
  | [] => true
  | (p2, hi_b) :: rest => cond (checkO5One p2 hi_b) (checkO5List rest) false

/-- Coverage of surviving `q1 ∈ [18, 485]` for `17 ∣ N`. -/
def checkQ1Cover (specs : List (Nat × Nat)) : Bool :=
  checkUB4 N3 S3 485 &&
  checkRangeTree (fun q1 =>
    cond (isAdmissibleV4 q1)
      (let N4 := Nat.mul N3 (pow4 q1)
       let S4 := Nat.mul S3 (sigma4 q1)
       cond (Nat.ble (Nat.mul 2 N4) S4) true
         (specs.any (fun e => Nat.beq e.1 q1)))
      true) 485 9 18

/-! ### Part 3: Subcase `17 ∤ N` Checkers -/

/-- Check a single `(q1, q2, hi_p1)` entry for `17 ∤ N, q1 ≥ 67`. -/
def checkNo17Ge67Pair (N1 S1 q2 hi_p1 : Nat) : Bool :=
  let N2 := Nat.mul N1 (pow4 q2)
  let S2 := Nat.mul S1 (sigma4 q2)
  cond (Nat.ble (Nat.mul 2 N2) S2) true
    (let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_p1 41) 1)) 1
     checkUB3 N2 S2 hi_p1 &&
     checkRangeTree (fun p1 => cond (isAdmissibleV2 p1) (checkP3Pair N2 S2 p1) true)
       hi_p1 depth 41)

/-- Check `q1 ∈ {67, 79, 83, 103, 107}` for `17 ∤ N`: Euler bound on `q2 ≤ hi_q2`,
    coverage of `q2 ∈ (q1, hi_q2]`, and all `(q2, hi_p1)` pairs. -/
def checkNo17Ge67One (q1 hi_q2 : Nat) (q2s : List (Nat × Nat)) : Bool :=
  let N1 := Nat.mul N0_C (pow4 q1)
  let S1 := Nat.mul S0_C (sigma4 q1)
  let r3 := Nat.mod q1 3
  let lo := Nat.add q1 1
  let depth := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_q2 lo) 1)) 1
  Nat.ble (Nat.mul (Nat.mul S1 259079) (Nat.add hi_q2 1))
          (Nat.mul (Nat.mul (Nat.mul 2 N1) 246400) hi_q2) &&
  checkRangeTree (fun q2 =>
    cond (Nat.beq (Nat.mod q2 3) r3 && isAdmissibleV4 q2)
      (q2s.any (fun e => Nat.beq e.1 q2))
      true) hi_q2 depth lo &&
  q2s.all (fun e => checkNo17Ge67Pair N1 S1 e.1 e.2)

/-- Check `q1 ∈ {23, 43}` for `17 ∤ N`: all 4 positions of `q2` among `41 ≤ p1 < p2 < p3`. -/
def checkNo17SmallQ1 (q1 hi_b : Nat) : Bool :=
  let N1 := Nat.mul N0_C (pow4 q1)
  let S1 := Nat.mul S0_C (sigma4 q1)
  let r3 := Nat.mod q1 3
  let r12 := Nat.mod q1 12
  let loq := Nat.add q1 1
  let depthq := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_b loq) 1)) 1
  let depthp := Nat.add (Nat.log2 (Nat.add (Nat.sub hi_b 41) 1)) 1
  checkUB4 N1 S1 hi_b &&
  -- P0: q2 < p1 < p2 < p3 (q2 ∈ (q1, hi_b], p1 ∈ [41, hi1])
  checkRangeTree (fun q2 =>
    cond (Nat.beq (Nat.mod q2 3) r3 && isAdmissibleV4 q2)
      (let N2 := Nat.mul N1 (pow4 q2)
       let S2 := Nat.mul S1 (sigma4 q2)
       cond (Nat.ble (Nat.mul 2 N2) S2) true
         (checkUB3 N2 S2 250 &&
          checkRangeTree (fun p1 => cond (isAdmissibleV2 p1) (checkP3Pair N2 S2 p1) true)
            250 8 41))
      true) hi_b depthq loq &&
  -- P1, P2, P3: p1 ∈ [41, hi_b], p1 < ...
  checkRangeTree (fun p1 =>
    cond (isAdmissibleV2 p1)
      (let psq := Nat.mul p1 p1
       let N2 := Nat.mul N1 psq
       let S2 := Nat.mul S1 (Nat.add (Nat.add psq p1) 1)
       cond (Nat.ble (Nat.mul 2 N2) S2) true
         (let lo2 := Nat.add p1 1
          let hi2 := 300
          let depth2 := Nat.add (Nat.log2 (Nat.add (Nat.sub hi2 lo2) 1)) 1
          checkUB3 N2 S2 hi2 &&
          -- P1: p1 < q2 < p2 < p3
          checkRangeTree (fun q2 =>
            cond (Nat.beq (Nat.mod q2 3) r3 && isAdmissibleV4 q2)
              (checkTailV2V2 (Nat.mul N2 (pow4 q2)) (Nat.mul S2 (sigma4 q2)) q2)
              true) hi2 depth2 lo2 &&
          -- P2 & P3: p1 < p2 < ...
          checkRangeTree (fun p2 =>
            cond (isAdmissibleV2 p2)
              (let p2sq := Nat.mul p2 p2
               let N3' := Nat.mul N2 p2sq
               let S3' := Nat.mul S2 (Nat.add (Nat.add p2sq p2) 1)
               checkTailV4V2 N3' S3' p2 r12 && checkTailV2V4 N3' S3' p2)
              true) hi2 depth2 lo2))
      true) hi_b depthp 41

/-- Coverage of surviving `q1 ∈ [7, 108]` for `17 ∤ N`. -/
def checkNo17Q1Cover : Bool :=
  checkRangeTree (fun q1 =>
    cond (isAdmissibleV4 q1)
      (let N1 := Nat.mul N0_C (pow4 q1)
       let S1 := Nat.mul S0_C (sigma4 q1)
       cond (Nat.ble (Nat.mul 2 N1) S1) true
         (Nat.beq q1 23 || Nat.beq q1 43 || Nat.beq q1 67 || Nat.beq q1 79 ||
          Nat.beq q1 83 || Nat.beq q1 103 || Nat.beq q1 107))
      true) 108 7 7

/-! ### Part 4: Concrete Specs & RefutationTree Registration -/

def q1SpecsF_127 : List (Nat × Nat) := [(127, 8601)]

def q1SpecsF_rest : List (Nat × Nat) :=
  [(139, 2902), (179, 1131), (223, 798), (227, 781), (239, 739), (263, 675),
   (359, 549), (367, 543), (379, 535), (383, 532), (439, 502), (443, 500),
   (463, 492), (479, 487)]

def q1SpecsF : List (Nat × Nat) := q1SpecsF_127 ++ q1SpecsF_rest

def p2SpecsF : List (Nat × Nat) :=
  [(167, 1334), (239, 739), (311, 596), (353, 554), (383, 532), (449, 498), (479, 487)]

def no17Ge67SpecsF : List (Nat × Nat × List (Nat × Nat)) :=
  [(67, 289, [(79, 73), (103, 68), (127, 66), (139, 65), (223, 61)]),
   (79, 174, [(103, 65), (127, 62), (139, 62)]),
   (83, 157, [(107, 64)]),
   (103, 114, []),
   (107, 110, [])]

/-- Leaf check type for Config F, instantiating polymorphic `RefutationTree`. -/
inductive Div15ConfigFCheck where
  | full : Div15ConfigFCheck
  | omegaCeiling (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem : Nat) : Div15ConfigFCheck
  | cofactorPowDvd (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem idx : Nat) : Div15ConfigFCheck
  deriving Repr, BEq

/-- Polymorphic `RefutationTree` instantiation for Config F. -/
abbrev Div15ConfigFTree := UALBF.Kernel.RefutationTree Div15ConfigFCheck

/-- Top-level pure-Init reflective checker for Config F. -/
def checkDiv15ConfigF : Div15ConfigFCheck → Bool
  | .full =>
    checkNo17Q1Cover &&
    checkNo17SmallQ1 23 165 &&
    checkNo17SmallQ1 43 89 &&
    no17Ge67SpecsF.all (fun e => checkNo17Ge67One e.1 e.2.1 e.2.2) &&
    checkQ1Cover q1SpecsF &&
    checkP2Cover N3 S3 485 p2SpecsF &&
    checkO0List q1SpecsF_127 &&
    checkO0List q1SpecsF_rest &&
    checkUB3 (Nat.mul N3 (pow4 127)) (Nat.mul S3 (sigma4 127)) 8601 &&
    checkO1Range 127 128 2900 &&
    checkO1Range 127 2901 2920 &&
    checkO1Range 127 2921 3000 &&
    checkO1Range 127 3001 8601 &&
    checkO1List q1SpecsF_rest &&
    checkO2Range 127 128 2900 &&
    checkO2Range 127 2901 2920 &&
    checkO2Range 127 2921 3000 &&
    checkO2Range 127 3001 8601 &&
    checkO2List q1SpecsF_rest &&
    checkO3List p2SpecsF &&
    checkO4List p2SpecsF &&
    checkO5List p2SpecsF
  | .omegaCeiling es rem => UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries es rem
  | .cofactorPowDvd es rem idx => UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries es rem idx

end UALBF.QPN.Div15ConfigF
