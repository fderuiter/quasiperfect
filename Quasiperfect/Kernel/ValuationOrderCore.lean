import NumberTheory.ReflectivePrimitives
import NumberTheory.PrimalityCert
import Quasiperfect.Kernel.ReflectiveCertCore
/-!
# Pure-Kernel Multiplicative-Order Valuation Floor Verifier Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) certificate data types,
executable verifier functions, and the 70-prime improved valuation floor table
for `bounds_manifest.json`, with ZERO Mathlib imports.

All hot-path functions use direct `Nat` primitives (`Nat.add`, `Nat.sub`,
`Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.pow`, `Nat.beq`, `Nat.ble`, `Nat.blt`,
`Nat.shiftLeft`, `Nat.gcd`, `Nat.log2`) and `cond` for fast, deterministic
pure-kernel reduction via `decide` / `rfl`.
-/

namespace UALBF.QPN.ValuationOrder

/-! ### Part 1: Shared Layer 1 & QPN Primitives -/

abbrev noDivRange := NumberTheory.ReflectivePrimitives.noDivRange
abbrev isPrimeSmall := NumberTheory.ReflectivePrimitives.isPrimeSmall
abbrev modPowAux := NumberTheory.ReflectivePrimitives.modPowAux
abbrev modPow := NumberTheory.ReflectivePrimitives.modPow
abbrev prodPrimePows := NumberTheory.ReflectivePrimitives.prodPrimePows

abbrev PrimalityCert := NumberTheory.PrimalityCert.PrimalityCert
abbrev checkPrimalityCert := NumberTheory.PrimalityCert.checkPrimalityCert
abbrev checkPocklingtonFactors := NumberTheory.PrimalityCert.checkPocklingtonFactors

abbrev ExpWitness := UALBF.QPN.ReflectiveCertCore.ExpWitness
abbrev allowedMod8 := UALBF.QPN.ReflectiveCertCore.allowedMod8

/-! ### Part 2: Multiplicative-Order Valuation Floor Witness Checker -/

/-- Walk even exponents `v, v + 2, ..., v + 2 * (steps - 1)`, checking a canonical
    `ExpWitness` for every mod-8-admissible exponent. -/
def checkWitnessesLoop (p : Nat) : Nat → Nat → List (Nat × ExpWitness) → Bool
  | 0, _, ws => ws.isEmpty
  | steps + 1, v, ws =>
    cond (allowedMod8 p v)
      (match ws with
       | [] => false
       | (wv, w) :: rest =>
         cond (Nat.beq wv v)
           (cond (UALBF.QPN.ReflectiveCertCore.checkExpWitness false (fun _ => false) p v w)
             (checkWitnessesLoop p steps (Nat.add v 2) rest)
             false)
           false)
      (checkWitnessesLoop p steps (Nat.add v 2) ws)

/-- Certified unconditional valuation floor entry `v_p(N) ≥ floor` for odd prime `p`. -/
structure PrimeFloorEntry where
  p : Nat
  floor : Nat
  witnesses : List (Nat × ExpWitness)
  deriving Repr, BEq

/-- Verify a single `PrimeFloorEntry`: `p` is an odd prime `< 1026^2`, `floor ≥ 2` is even,
    and every mod-8-admissible even exponent `2 ≤ v < floor` is ruled out by a certified witness. -/
def checkPrimeFloor (e : PrimeFloorEntry) : Bool :=
  cond (isPrimeSmall e.p)
    (cond (Nat.beq (Nat.mod e.p 2) 1)
      (cond (Nat.ble 2 e.floor)
        (cond (Nat.beq (Nat.mod e.floor 2) 0)
          (checkWitnessesLoop e.p (Nat.div (Nat.sub e.floor 2) 2) 2 e.witnesses)
          false)
        false)
      false)
    false

/-- Verify every entry in a prime valuation floor table. -/
def checkFloorTable : List PrimeFloorEntry → Bool
  | [] => true
  | e :: rest =>
    cond (checkPrimeFloor e) (checkFloorTable rest) false

/-- Pure-Init lookup verifying that `(p, floor)` appears in a floor table. -/
def hasFloor (p floor : Nat) : List PrimeFloorEntry → Bool
  | [] => false
  | e :: rest =>
    cond (Nat.beq e.p p && Nat.beq e.floor floor) true (hasFloor p floor rest)

/-! ### Part 3: Certified 70-Prime Improved Valuation Floor Table (`bounds_manifest.json`) -/

/-- All 70 improved unconditional valuation floors among the 128 odd primes in
    `bounds_manifest.json` (`3` through `727`), strictly tightening the Cattaneo mod-8 baseline
    via multiplicative-order witnesses `q ≡ 5, 7 (mod 8)` with trial-division or Pocklington
    primality certificates. -/
def improvedPrimeFloorTable : List PrimeFloorEntry := [
  ⟨11, 16, [(4, .certifiedPrime 5 (.smallPrime 5)), (8, .certifiedPrime 7 (.smallPrime 7)), (12, .certifiedPrime 1093 (.smallPrime 1093))]⟩,
  ⟨19, 16, [(4, .certifiedPrime 151 (.smallPrime 151)), (8, .certifiedPrime 127 (.smallPrime 127)), (12, .certifiedPrime 599 (.smallPrime 599))]⟩,
  ⟨23, 4, [(2, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨29, 22, [
    (6, .certifiedPrime 7 (.smallPrime 7)),
    (8, .certifiedPrime 13 (.smallPrime 13)),
    (14, .certifiedPrime 13 (.smallPrime 13)),
    (16, .certifiedPrime 3911 (.smallPrime 3911))
  ]⟩,
  ⟨37, 30, [
    (6, .certifiedPrime 71 (.smallPrime 71)),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (14, .certifiedPrime 7 (.smallPrime 7)),
    (16, .certifiedPrime 613 (.smallPrime 613)),
    (22, .certifiedPrime 47 (.smallPrime 47)),
    (24, .certifiedPrime 4271 (.smallPrime 4271))
  ]⟩,
  ⟨47, 6, [(2, .certifiedPrime 37 (.smallPrime 37)), (4, .certifiedPrime 31 (.smallPrime 31))]⟩,
  ⟨53, 30, [
    (6, .certifiedPrime 29 (.smallPrime 29)),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (14, .certifiedPrime 7 (.smallPrime 7)),
    (16, .certifiedPrime 647 (.smallPrime 647)),
    (22, .certifiedPrime 47 (.smallPrime 47)),
    (24, .certifiedPrime 5581 (.smallPrime 5581))
  ]⟩,
  ⟨59, 12, [(4, .certifiedPrime 151 (.smallPrime 151)), (8, .certifiedPrime 3541 (.smallPrime 3541))]⟩,
  ⟨79, 4, [(2, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨101, 30, [
    (6, .certifiedPrime 71 (.smallPrime 71)),
    (8, .certifiedPrime 10303 (.smallPrime 10303)),
    (14, .certifiedPrime 5 (.smallPrime 5)),
    (16, .certifiedPrime 239 (.smallPrime 239)),
    (22, .certifiedPrime 47 (.smallPrime 47)),
    (24, .certifiedPrime 5 (.smallPrime 5))
  ]⟩,
  ⟨113, 10, [(2, .certifiedPrime 13 (.smallPrime 13)), (8, .certifiedPrime 13 (.smallPrime 13))]⟩,
  ⟨131, 16, [(4, .certifiedPrime 5 (.smallPrime 5)), (8, .certifiedPrime 17293 (.smallPrime 17293)), (12, .certifiedPrime 13 (.smallPrime 13))]⟩,
  ⟨137, 10, [(2, .certifiedPrime 7 (.smallPrime 7)), (8, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨151, 6, [(2, .certifiedPrime 7 (.smallPrime 7)), (4, .certifiedPrime 5 (.smallPrime 5))]⟩,
  ⟨157, 16, [(6, .certifiedPrime 12503 (.smallPrime 12503)), (8, .certifiedPrime 8269 (.smallPrime 8269)), (14, .certifiedPrime 8269 (.smallPrime 8269))]⟩,
  ⟨163, 12, [(4, .certifiedPrime 31 (.smallPrime 31)), (8, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨173, 16, [
    (6, .certifiedPrime 3144079 (.pocklington 3144079 2 24953 126 [(24953, 1)] [.smallPrime 24953])),
    (8, .certifiedPrime 30103 (.smallPrime 30103)),
    (14, .certifiedPrime 30103 (.smallPrime 30103))
  ]⟩,
  ⟨181, 16, [(6, .certifiedPrime 29 (.smallPrime 29)), (8, .certifiedPrime 79 (.smallPrime 79)), (14, .certifiedPrime 5 (.smallPrime 5))]⟩,
  ⟨191, 12, [
    (2, .certifiedPrime 7 (.smallPrime 7)),
    (4, .certifiedPrime 5 (.smallPrime 5)),
    (6, .certifiedPrime 127 (.smallPrime 127)),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (10, .certifiedPrime 34179328063 (.pocklington 34179328063 2 3672827 9306 [(3672827, 1)] [.pocklington 3672827 2 1836413 2 [(1836413, 1)] [.pocklington 1836413 2 19961 92 [(19961, 1)] [.smallPrime 19961]]]))
  ]⟩,
  ⟨193, 16, [(2, .certifiedPrime 7 (.smallPrime 7)), (8, .certifiedPrime 7 (.smallPrime 7)), (10, .certifiedPrime 23 (.smallPrime 23))]⟩,
  ⟨197, 30, [
    (6, .certifiedPrime 7 (.smallPrime 7)),
    (8, .certifiedPrime 2053 (.smallPrime 2053)),
    (14, .certifiedPrime 2053 (.smallPrime 2053)),
    (16, .certifiedPrime 613 (.smallPrime 613)),
    (22, .certifiedPrime 47 (.smallPrime 47)),
    (24, .certifiedPrime 661 (.smallPrime 661))
  ]⟩,
  ⟨211, 36, [
    (4, .certifiedPrime 5 (.smallPrime 5)),
    (8, .certifiedPrime 13 (.smallPrime 13)),
    (12, .certifiedPrime 37181 (.smallPrime 37181)),
    (16, .certifiedPrime 239 (.smallPrime 239)),
    (20, .certifiedPrime 7 (.smallPrime 7)),
    (24, .certifiedPrime 5 (.smallPrime 5)),
    (28, .certifiedPrime 74953823981 (.pocklington 74953823981 2 18461533 4060 [(449, 1), (41117, 1)] [.smallPrime 449, .smallPrime 41117])),
    (32, .certifiedPrime 13 (.smallPrime 13))
  ]⟩,
  ⟨233, 16, [(2, .certifiedPrime 7 (.smallPrime 7)), (8, .certifiedPrime 7 (.smallPrime 7)), (10, .certifiedPrime 23 (.smallPrime 23))]⟩,
  ⟨251, 12, [(4, .certifiedPrime 5 (.smallPrime 5)), (8, .certifiedPrime 1471 (.smallPrime 1471))]⟩,
  ⟨257, 16, [(2, .certifiedPrime 61 (.smallPrime 61)), (8, .certifiedPrime 61 (.smallPrime 61)), (10, .certifiedPrime 23 (.smallPrime 23))]⟩,
  ⟨263, 4, [(2, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨269, 16, [(6, .certifiedPrime 631 (.smallPrime 631)), (8, .certifiedPrime 13 (.smallPrime 13)), (14, .certifiedPrime 13 (.smallPrime 13))]⟩,
  ⟨277, 16, [(6, .certifiedPrime 29 (.smallPrime 29)), (8, .certifiedPrime 7 (.smallPrime 7)), (14, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨281, 10, [(2, .certifiedPrime 109 (.smallPrime 109)), (8, .certifiedPrime 109 (.smallPrime 109))]⟩,
  ⟨283, 28, [
    (4, .certifiedPrime 31 (.smallPrime 31)),
    (8, .certifiedPrime 367 (.smallPrime 367)),
    (12, .certifiedPrime 79 (.smallPrime 79)),
    (16, .certifiedPrime 2381 (.smallPrime 2381)),
    (20, .certifiedPrime 367 (.smallPrime 367)),
    (24, .certifiedPrime 31 (.smallPrime 31))
  ]⟩,
  ⟨307, 28, [
    (4, .certifiedPrime 1621 (.smallPrime 1621)),
    (8, .certifiedPrime 733 (.smallPrime 733)),
    (12, .certifiedPrime 53 (.smallPrime 53)),
    (16, .certifiedPrime 16661 (.smallPrime 16661)),
    (20, .certifiedPrime 733 (.smallPrime 733)),
    (24, .certifiedPrime 1621 (.smallPrime 1621))
  ]⟩,
  ⟨313, 16, [(2, .certifiedPrime 181 (.smallPrime 181)), (8, .certifiedPrime 181 (.smallPrime 181)), (10, .certifiedPrime 199 (.smallPrime 199))]⟩,
  ⟨331, 28, [
    (4, .certifiedPrime 5 (.smallPrime 5)),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (12, .certifiedPrime 53 (.smallPrime 53)),
    (16, .certifiedPrime 7580566663 (.pocklington 7580566663 2 1109243 6834 [(1109243, 1)] [.pocklington 1109243 2 17891 62 [(17891, 1)] [.smallPrime 17891]])),
    (20, .certifiedPrime 7 (.smallPrime 7)),
    (24, .certifiedPrime 5 (.smallPrime 5))
  ]⟩,
  ⟨347, 16, [(4, .certifiedPrime 311 (.smallPrime 311)), (8, .certifiedPrime 7 (.smallPrime 7)), (12, .certifiedPrime 3797 (.smallPrime 3797))]⟩,
  ⟨359, 4, [(2, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨367, 4, [(2, .certifiedPrime 13 (.smallPrime 13))]⟩,
  ⟨373, 22, [
    (6, .certifiedPrime 29 (.smallPrime 29)),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (14, .certifiedPrime 7 (.smallPrime 7)),
    (16, .certifiedPrime 103 (.smallPrime 103))
  ]⟩,
  ⟨389, 16, [(6, .certifiedPrime 127 (.smallPrime 127)), (8, .certifiedPrime 7 (.smallPrime 7)), (14, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨397, 30, [
    (6, .certifiedPrime 29 (.smallPrime 29)),
    (8, .certifiedPrime 31 (.smallPrime 31)),
    (14, .certifiedPrime 31 (.smallPrime 31)),
    (16, .certifiedPrime 55718734439 (.pocklington 55718734439 2 16225607 3434 [(313, 1), (51839, 1)] [.smallPrime 313, .smallPrime 51839])),
    (22, .certifiedPrime 47 (.smallPrime 47)),
    (24, .certifiedPrime 24903325661 (.pocklington 24903325661 2 6257117 3980 [(397, 1), (15761, 1)] [.smallPrime 397, .smallPrime 15761]))
  ]⟩,
  ⟨401, 10, [(2, .certifiedPrime 7 (.smallPrime 7)), (8, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨419, 12, [(4, .certifiedPrime 31 (.smallPrime 31)), (8, .certifiedPrime 13 (.smallPrime 13))]⟩,
  ⟨421, 40, [
    (6, .certifiedPrime 7 (.smallPrime 7)),
    (8, .certifiedPrime 59221 (.smallPrime 59221)),
    (14, .certifiedPrime 5 (.smallPrime 5)),
    (16, .certifiedPrime 103 (.smallPrime 103)),
    (22, .certifiedPrime 1151 (.smallPrime 1151)),
    (24, .certifiedPrime 5 (.smallPrime 5)),
    (30, .certifiedPrime 171045911 (.pocklington 171045911 2 78823 2170 [(78823, 1)] [.smallPrime 78823])),
    (32, .certifiedPrime 59221 (.smallPrime 59221)),
    (38, .certifiedPrime 59221 (.smallPrime 59221))
  ]⟩,
  ⟨431, 16, [
    (2, .certifiedPrime 7 (.smallPrime 7)),
    (4, .certifiedPrime 5 (.smallPrime 5)),
    (6, .certifiedPrime 29 (.smallPrime 29)),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (10, .certifiedPrime 87653303 (.pocklington 87653303 2 3984241 22 [(1129, 1), (3529, 1)] [.smallPrime 1129, .smallPrime 3529])),
    (12, .certifiedPrime 2029 (.smallPrime 2029)),
    (14, .certifiedPrime 5 (.smallPrime 5))
  ]⟩,
  ⟨433, 10, [(2, .certifiedPrime 37 (.smallPrime 37)), (8, .certifiedPrime 37 (.smallPrime 37))]⟩,
  ⟨439, 4, [(2, .certifiedPrime 31 (.smallPrime 31))]⟩,
  ⟨457, 16, [(2, .certifiedPrime 7 (.smallPrime 7)), (8, .certifiedPrime 7 (.smallPrime 7)), (10, .certifiedPrime 661 (.smallPrime 661))]⟩,
  ⟨467, 36, [
    (4, .certifiedPrime 31 (.smallPrime 31)),
    (8, .certifiedPrime 11503 (.smallPrime 11503)),
    (12, .certifiedPrime 157 (.smallPrime 157)),
    (16, .certifiedPrime 50287 (.smallPrime 50287)),
    (20, .certifiedPrime 11503 (.smallPrime 11503)),
    (24, .certifiedPrime 31 (.smallPrime 31)),
    (28, .certifiedPrime 349 (.smallPrime 349)),
    (32, .certifiedPrime 11503 (.smallPrime 11503))
  ]⟩,
  ⟨487, 16, [
    (2, .certifiedPrime 7 (.smallPrime 7)),
    (4, .certifiedPrime 181 (.smallPrime 181)),
    (6, .certifiedPrime 29 (.smallPrime 29)),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (10, .certifiedPrime 23 (.smallPrime 23)),
    (12, .certifiedPrime 53 (.smallPrime 53)),
    (14, .certifiedPrime 7 (.smallPrime 7))
  ]⟩,
  ⟨491, 40, [
    (4, .certifiedPrime 5 (.smallPrime 5)),
    (8, .certifiedPrime 37 (.smallPrime 37)),
    (12, .certifiedPrime 911 (.smallPrime 911)),
    (16, .certifiedPrime 103 (.smallPrime 103)),
    (20, .certifiedPrime 7 (.smallPrime 7)),
    (24, .certifiedPrime 5 (.smallPrime 5)),
    (28, .certifiedPrime 19141 (.smallPrime 19141)),
    (32, .certifiedPrime 37 (.smallPrime 37)),
    (36, .certifiedPrime 54983 (.smallPrime 54983))
  ]⟩,
  ⟨499, 12, [(4, .certifiedPrime 101 (.smallPrime 101)), (8, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨503, 4, [(2, .certifiedPrime 13 (.smallPrime 13))]⟩,
  ⟨509, 30, [
    (6, .certifiedPrime 29 (.smallPrime 29)),
    (8, .certifiedPrime 6037 (.smallPrime 6037)),
    (14, .certifiedPrime 6037 (.smallPrime 6037)),
    (16, .certifiedPrime 17239 (.smallPrime 17239)),
    (22, .certifiedPrime 375009343 (.pocklington 375009343 2 2717459 138 [(1579, 1), (1721, 1)] [.smallPrime 1579, .smallPrime 1721])),
    (24, .certifiedPrime 6114099671 (.pocklington 6114099671 2 1196497 5110 [(157, 1), (7621, 1)] [.smallPrime 157, .smallPrime 7621]))
  ]⟩,
  ⟨521, 10, [(2, .certifiedPrime 31 (.smallPrime 31)), (8, .certifiedPrime 31 (.smallPrime 31))]⟩,
  ⟨547, 40, [
    (4, .certifiedPrime 431 (.smallPrime 431)),
    (8, .certifiedPrime 613 (.smallPrime 613)),
    (12, .certifiedPrime 13 (.smallPrime 13)),
    (16, .certifiedPrime 52837 (.smallPrime 52837)),
    (20, .certifiedPrime 7 (.smallPrime 7)),
    (24, .certifiedPrime 431 (.smallPrime 431)),
    (28, .certifiedPrime 2437 (.smallPrime 2437)),
    (32, .certifiedPrime 613 (.smallPrime 613)),
    (36, .certifiedPrime 109707531023 (.pocklington 109707531023 2 4736531 23162 [(4736531, 1)] [.pocklington 4736531 2 473653 10 [(311, 1), (1523, 1)] [.smallPrime 311, .smallPrime 1523]]))
  ]⟩,
  ⟨569, 10, [(2, .certifiedPrime 7 (.smallPrime 7)), (8, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨571, 16, [(4, .certifiedPrime 5 (.smallPrime 5)), (8, .certifiedPrime 7 (.smallPrime 7)), (12, .certifiedPrime 79 (.smallPrime 79))]⟩,
  ⟨599, 6, [(2, .certifiedPrime 7 (.smallPrime 7)), (4, .certifiedPrime 2221 (.smallPrime 2221))]⟩,
  ⟨601, 18, [
    (2, .certifiedPrime 13 (.smallPrime 13)),
    (8, .certifiedPrime 13 (.smallPrime 13)),
    (10, .certifiedPrime 23 (.smallPrime 23)),
    (16, .certifiedPrime 2585910053 (.pocklington 2585910053 2 3457099 748 [(1319, 1), (2621, 1)] [.smallPrime 1319, .smallPrime 2621]))
  ]⟩,
  ⟨607, 18, [
    (2, .certifiedPrime 13 (.smallPrime 13)),
    (4, .certifiedPrime 61 (.smallPrime 61)),
    (6, .certifiedPrime 54517 (.smallPrime 54517)),
    (8, .certifiedPrime 13 (.smallPrime 13)),
    (10, .certifiedPrime 23 (.smallPrime 23)),
    (12, .certifiedPrime 53 (.smallPrime 53)),
    (14, .certifiedPrime 13 (.smallPrime 13)),
    (16, .certifiedPrime 647 (.smallPrime 647))
  ]⟩,
  ⟨613, 30, [
    (6, .certifiedPrime 71 (.smallPrime 71)),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (14, .certifiedPrime 7 (.smallPrime 7)),
    (16, .certifiedPrime 72504389 (.pocklington 72504389 2 96931 748 [(96931, 1)] [.smallPrime 96931])),
    (22, .certifiedPrime 47 (.smallPrime 47)),
    (24, .certifiedPrime 53551 (.smallPrime 53551))
  ]⟩,
  ⟨619, 28, [
    (4, .certifiedPrime 61 (.smallPrime 61)),
    (8, .certifiedPrime 6733 (.smallPrime 6733)),
    (12, .certifiedPrime 53 (.smallPrime 53)),
    (16, .certifiedPrime 534311 (.smallPrime 534311)),
    (20, .certifiedPrime 6733 (.smallPrime 6733)),
    (24, .certifiedPrime 61 (.smallPrime 61))
  ]⟩,
  ⟨641, 18, [
    (2, .certifiedPrime 7 (.smallPrime 7)),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (10, .certifiedPrime 28909 (.smallPrime 28909)),
    (16, .certifiedPrime 103 (.smallPrime 103))
  ]⟩,
  ⟨653, 16, [(6, .certifiedPrime 21757 (.smallPrime 21757)), (8, .certifiedPrime 7 (.smallPrime 7)), (14, .certifiedPrime 7 (.smallPrime 7))]⟩,
  ⟨659, 12, [(4, .certifiedPrime 31 (.smallPrime 31)), (8, .certifiedPrime 13 (.smallPrime 13))]⟩,
  ⟨661, 16, [(6, .certifiedPrime 29 (.smallPrime 29)), (8, .certifiedPrime 145861 (.smallPrime 145861)), (14, .certifiedPrime 5 (.smallPrime 5))]⟩,
  ⟨683, 28, [
    (4, .certifiedPrime 1151 (.smallPrime 1151)),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (12, .certifiedPrime 53 (.smallPrime 53)),
    (16, .certifiedPrime 15572749 (.pocklington 15572749 2 76337 204 [(23, 1), (3319, 1)] [.smallPrime 23, .smallPrime 3319])),
    (20, .certifiedPrime 7 (.smallPrime 7)),
    (24, .certifiedPrime 1151 (.smallPrime 1151))
  ]⟩,
  ⟨691, 12, [(4, .certifiedPrime 5 (.smallPrime 5)), (8, .certifiedPrime 8389 (.smallPrime 8389))]⟩,
  ⟨701, 16, [(6, .certifiedPrime 7 (.smallPrime 7)), (8, .certifiedPrime 492103 (.smallPrime 492103)), (14, .certifiedPrime 5 (.smallPrime 5))]⟩,
  ⟨709, 16, [
    (6, .certifiedPrime 8407757 (.pocklington 8407757 2 300277 28 [(300277, 1)] [.smallPrime 300277])),
    (8, .certifiedPrime 7 (.smallPrime 7)),
    (14, .certifiedPrime 7 (.smallPrime 7))
  ]⟩,
  ⟨719, 4, [(2, .certifiedPrime 487 (.smallPrime 487))]⟩
]

end UALBF.QPN.ValuationOrder
