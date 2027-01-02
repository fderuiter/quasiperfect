import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.Div15Omega20Core
import Quasiperfect.Kernel.RefutationTree.Core
/-!
# Pure-Kernel Mod-24 Reflective Quadratic Checker (`3 ∣ N`, `5 ∤ N`, `Ω(N) = 22`)

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable checker
functions and finite candidate specs with ZERO Mathlib imports.

Refutes the sole residual `3 ∣ N ∧ ¬(5 ∣ N)` configuration with `ω(N) = 8` and `Ω(N) = 22`:
`N = 3^4 * 7^4 * 43^4 * 17^2 * p_1^2 * p_2^2 * p_3^2 * p_4^2`
where `17 < p_1 < p_2 < p_3 < p_4` are square-admissible primes (`p % 24 ∈ {17, 23}`,
not table-excluded). Only two `(p_1, p_2)` pairs survive (`(41, 71)` and `(41, 89)`),
requiring just 5 raw `p_3` quadratic-bracket checks.
-/

namespace UALBF.QPN.Div3Omega22

open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20

/-- Exact prefix `N_0 = 3^4 * 7^4 * 43^4 * 17^2 = 192,153,740,974,209`. -/
def N0 : Nat := 192153740974209

/-- Exact divisor-sum prefix `S_0 = σ(3^4) * σ(7^4) * σ(43^4) * σ(17^2)
    = 121 * 2801 * 3500201 * 307 = 364,191,528,298,147`. -/
def S0 : Nat := 364191528298147

/-- Check `S_0 * σ((hi + 1)^2)^4 ≤ 2 * N_0 * (hi + 1)^8`, forcing `p_1 ≤ hi`. -/
def checkP1UpperBound (hi : Nat) : Bool :=
  let u := Nat.add hi 1
  let u2 := Nat.mul u u
  let su := Nat.add (Nat.add u2 u) 1
  let su2 := Nat.mul su su
  let u4 := Nat.mul u2 u2
  Nat.ble (Nat.mul S0 (Nat.mul su2 su2)) (Nat.mul (Nat.mul 2 N0) (Nat.mul u4 u4))

/-- Check a single `p_1` candidate against `(N_0, S_0)`. -/
def checkP1Cand (allowed : List Nat) (p1 : Nat) : Bool :=
  cond (isComposite p1) true
    (cond (isTableExcluded p1) true
      (let p1sq := Nat.mul p1 p1
       let s1 := Nat.add (Nat.add p1sq p1) 1
       cond (Nat.ble (Nat.mul 2 (Nat.mul N0 p1sq)) (Nat.mul S0 s1)) true
         (memNatList p1 allowed)))

/-- Check both `24 * m + 17` and `24 * m + 23` in `(17, hi]` as `p_1` candidates. -/
def checkP1Mod24Step (allowed : List Nat) (hi m : Nat) : Bool :=
  let base := Nat.mul 24 m
  let r1 := Nat.add base 17
  let r2 := Nat.add base 23
  let ok1 := cond (Nat.ble r1 17) true (cond (Nat.blt hi r1) true (checkP1Cand allowed r1))
  cond ok1
    (cond (Nat.ble r2 17) true (cond (Nat.blt hi r2) true (checkP1Cand allowed r2)))
    false

/-- Sweep `m ∈ [m0, m0 + steps)` for `p_1 ∈ (17, hi]`. -/
def checkP1Range (allowed : List Nat) (hi : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, m =>
    cond (checkP1Mod24Step allowed hi m)
      (checkP1Range allowed hi steps (Nat.add m 1))
      false

/-- Surviving `p_1` candidates for `3^4 * 7^4 * 43^4 * 17^2`. -/
def p1Candidates : List Nat := [41, 71]

/-- Per-`p_1` upper bound `p2_hi` and surviving `p_2` list. -/
def p2Specs : List (Nat × Nat × List Nat) := [
  (41, 103, [71, 89]),
  (71, 76, [])
]

/-- The 2 surviving `(p_1, p_2, p3_hi)` triples. -/
def allPairs : List (Nat × Nat × Nat) := [
  (41, 71, 134),
  (41, 89, 112)
]

/-- Check `p_1 ≤ 74` and every mod-24 `p_1 ∈ (17, 74]` is refuted or in `p1Candidates`. -/
def checkP1All : Bool :=
  checkP1UpperBound 74 && checkP1Range p1Candidates 74 4 0

/-- Check a single `(p1, p2_hi, allowed)` entry in `p2Specs`. -/
def checkP2SpecEntry (entry : Nat × Nat × List Nat) : Bool :=
  let (p1, hi, allowed) := entry
  let p1sq := Nat.mul p1 p1
  let N1 := Nat.mul N0 p1sq
  let S1 := Nat.mul S0 (Nat.add (Nat.add p1sq p1) 1)
  let m0 := Nat.div p1 24
  let mEnd := Nat.div hi 24
  checkP3UpperBound N1 S1 hi &&
    checkP3Range N1 S1 p1 hi allowed (Nat.add (Nat.sub mEnd m0) 1) m0

/-- Check all `p2Specs` entries. -/
def checkP2SpecsAll : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | e :: rest => cond (checkP2SpecEntry e) (checkP2SpecsAll rest) false

/-- Check that every `(p1, p2)` in `p2Specs` is covered by `allPairs`. -/
def checkP2CoverageList (p1 : Nat) : List Nat → Bool
  | [] => true
  | p2 :: rest =>
    cond (memTripleList p1 p2 allPairs) (checkP2CoverageList p1 rest) false

/-- Check that all `p2Specs` entries are covered by `allPairs`. -/
def checkP2SpecsCover : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | (p1, _, p2s) :: rest => cond (checkP2CoverageList p1 p2s) (checkP2SpecsCover rest) false

/-- Check a single `(p1, p2, p3_hi)` triple with binary-tree depth `4` (`2^4 = 16` blocks). -/
def checkPairFull (entry : Nat × Nat × Nat) : Bool :=
  let (p1, p2, hi) := entry
  let p1sq := Nat.mul p1 p1
  let p2sq := Nat.mul p2 p2
  let N2 := Nat.mul (Nat.mul N0 p1sq) p2sq
  let S2 := Nat.mul (Nat.mul S0 (Nat.add (Nat.add p1sq p1) 1))
    (Nat.add (Nat.add p2sq p2) 1)
  let m0 := Nat.div p2 24
  let mEnd := Nat.div hi 24
  Nat.blt mEnd (Nat.add m0 16) &&
    checkP4UpperBound N2 S2 hi &&
    checkP4Tree N2 S2 p2 hi 4 m0

/-- Check all triples in `allPairs`. -/
def checkPairsList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | e :: rest => cond (checkPairFull e) (checkPairsList rest) false

/-- Check that `p1` appears as the first component of some entry in `specs`. -/
def memP2SpecList (p1 : Nat) : List (Nat × Nat × List Nat) → Bool
  | [] => false
  | (a, _, _) :: rest => cond (Nat.beq a p1) true (memP2SpecList p1 rest)

/-- Check that every candidate in `xs` has an entry in `p2Specs`. -/
def checkP1CoverList : List Nat → Bool
  | [] => true
  | x :: rest => cond (memP2SpecList x p2Specs) (checkP1CoverList rest) false

/-- Check that every `p1 ∈ p1Candidates` is covered by `p2Specs`. -/
def checkP1Cover : Bool :=
  checkP1CoverList p1Candidates

/-- Leaf check type for `3 ∣ N, 5 ∤ N, ω(N) = 8, Ω(N) = 22`, instantiating
    polymorphic `RefutationTree`. -/
inductive Div3Omega22Check where
  | full : Div3Omega22Check
  | p1All : Div3Omega22Check
  | p1Cover : Div3Omega22Check
  | p2Specs : Div3Omega22Check
  | p2Cover : Div3Omega22Check
  | pairs : Div3Omega22Check
  | p1UpperBound (hi : Nat) : Div3Omega22Check
  | quadNoRoot (N6 S6 : Nat) : Div3Omega22Check
  | omegaCeiling (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem : Nat) : Div3Omega22Check
  | cofactorPowDvd (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem idx : Nat) : Div3Omega22Check
  deriving Repr, BEq

/-- Polymorphic `RefutationTree` instantiation for `Div3Omega22`. -/
abbrev Div3Omega22Tree := UALBF.Kernel.RefutationTree Div3Omega22Check

/-- Top-level pure-Init reflective checker for `Div3Omega22`. -/
def checkDiv3Omega22 : Div3Omega22Check → Bool
  | .full =>
    checkP1All &&
    checkP1Cover &&
    checkP2SpecsAll p2Specs &&
    checkP2SpecsCover p2Specs &&
    checkPairsList allPairs
  | .p1All => checkP1All
  | .p1Cover => checkP1Cover
  | .p2Specs => checkP2SpecsAll p2Specs
  | .p2Cover => checkP2SpecsCover p2Specs
  | .pairs => checkPairsList allPairs
  | .p1UpperBound hi => checkP1UpperBound hi
  | .quadNoRoot N6 S6 => checkQuadNoRoot N6 S6
  | .omegaCeiling es rem => UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries es rem
  | .cofactorPowDvd es rem idx => UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries es rem idx

end UALBF.QPN.Div3Omega22
