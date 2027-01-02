import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.ValuationOrderCore
import Quasiperfect.Kernel.Div15Omega20Core
import Quasiperfect.Kernel.RefutationTree.Core
/-!
# Pure-Kernel Mod-24 Reflective Checker (`15 ∣ N`, Config B)

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable checker
functions and finite candidate specs with ZERO Mathlib imports.

Refutes `15 ∣ N` Config B:
`N = 3^4 * 5^6 * q^4 * p_1^2 * p_2^2 * p_3^2 * p_4^2`
across the two non-trivial subcases (since `17 ∣ N, v_17 = 4` is refuted directly
by Cattaneo's mod-8 rule):
1. `17 ∤ N`: mod-3 congruence `σ(N) ≡ 1 (mod 3)` forces `q ≡ 2 (mod 3)`, Cattaneo
   forces `q % 8 ∈ {3, 7}` (hence `q % 24 ∈ {11, 23}`), `5 ∣ N` forces `q % 5 ≠ 1`,
   and the Euler bound forces `q ≤ 80`, leaving only `q = 23` (3 pairs, 44 raw `p_3`).
2. `17 ∣ N, v_17 = 2, v_q = 4`: four disjoint orderings of `{q, p_1, p_2, p_3}`
   (Pos 0..3), where `q ≠ 167` via `71 ∣ σ(167^4)`, using quadratic-bracket checks
   (Pos 0..2) and quartic-bracket checks (Pos 3).
-/

namespace UALBF.QPN.Div15ConfigB

open NumberTheory.ReflectivePrimitives
open UALBF.QPN.ValuationOrder
open UALBF.QPN.Div15Omega20

/-! ### Part 1: Shared Constants and Helper Functions -/

/-- Exact `σ(q^4) = q^4 + q^3 + q^2 + q + 1`. -/
def sigma4 (q : Nat) : Nat :=
  let q2 := Nat.mul q q
  let q3 := Nat.mul q2 q
  let q4 := Nat.mul q2 q2
  Nat.add (Nat.add (Nat.add (Nat.add q4 q3) q2) q) 1

/-- Exact `q^4`. -/
def pow4 (q : Nat) : Nat :=
  let q2 := Nat.mul q q
  Nat.mul q2 q2

/-- Exact prefix `N_23 = 3^4 * 5^6 * 23^4 = 354,173,765,625`. -/
def N23 : Nat := 354173765625

/-- Exact divisor-sum prefix `S_23 = σ(3^4) * σ(5^6) * σ(23^4) = 121 * 19531 * 292561`. -/
def S23 : Nat := 691395075811

/-- Exact prefix `N_179_383 = N3 * 179^4 * 383^2` for dominant Pos-0 pair `(179, 383)`. -/
def N5_179_383 : Nat := Nat.mul (Nat.mul N3 (pow4 179)) (Nat.mul 383 383)

/-- Exact divisor-sum prefix `S_179_383 = S3 * σ(179^4) * σ(383^2)` for `(179, 383)`. -/
def S5_179_383 : Nat :=
  Nat.mul (Nat.mul S3 (sigma4 179)) (Nat.add (Nat.add (Nat.mul 383 383) 383) 1)

/-- Pure-Init lookup verifying that `q` has a certified floor `≥ 6` in `table`. -/
def hasFloorGe6 (q : Nat) : List PrimeFloorEntry → Bool
  | [] => false
  | e :: rest =>
    cond (Nat.beq e.p q && Nat.ble 6 e.floor) true (hasFloorGe6 q rest)

/-- Returns `true` iff `q` is certified to have `v_q(N) ≥ 6` in `improvedPrimeFloorTable`. -/
def isTableExcludedV4 (q : Nat) : Bool :=
  hasFloorGe6 q improvedPrimeFloorTable

/-- Pure-Init refutation of a 6-prime prefix `(N_6, S_6)` for a final quartic prime `q^4`:
    either `2 * N_6 ≤ S_6`, or with `A = 2 * N_6 - S_6 > 0`, `C = S_6 - 1`, `k = S_6 / A`,
    the quartic `A * x^4 - S_6 * (x^3 + x^2 + x) - C = 0` has no natural root `x ≥ 2`
    because `x = k + 1` is not a root and at `x = k + 2` (or `k + 1`) `LHS > RHS`. -/
def checkQuarticNoRoot (N6 S6 : Nat) : Bool :=
  let twoN6 := Nat.mul 2 N6
  cond (Nat.ble twoN6 S6) true
    (let A := Nat.sub twoN6 S6
     let C := Nat.sub S6 1
     let k := Nat.div S6 A
     let k1 := Nat.add k 1
     let k1_2 := Nat.mul k1 k1
     let k1_3 := Nat.mul k1_2 k1
     let k1_4 := Nat.mul k1_2 k1_2
     let lhs1 := Nat.mul A k1_4
     let rhs1 := Nat.add (Nat.mul S6 (Nat.add (Nat.add k1_3 k1_2) k1)) C
     cond (Nat.beq lhs1 rhs1) false
       (cond (Nat.blt rhs1 lhs1) true
         (let k2 := Nat.add k 2
          let k2_2 := Nat.mul k2 k2
          let k2_3 := Nat.mul k2_2 k2
          let k2_4 := Nat.mul k2_2 k2_2
          let lhs2 := Nat.mul A k2_4
          let rhs2 := Nat.add (Nat.mul S6 (Nat.add (Nat.add k2_3 k2_2) k2)) C
          Nat.blt rhs2 lhs2)))

/-! ### Part 2: Euler Upper-Bound Checkers (Valid for Mixed `v = 2` and `v = 4`) -/

/-- Check `S_pref * (hi + 1)^4 ≤ 2 * N_pref * hi^4`, forcing `min(a,b,c,d) ≤ hi`. -/
def checkEulerUB4 (Np Sp hi : Nat) : Bool :=
  let u := Nat.add hi 1
  let u2 := Nat.mul u u
  let h2 := Nat.mul hi hi
  Nat.ble (Nat.mul Sp (Nat.mul u2 u2)) (Nat.mul (Nat.mul 2 Np) (Nat.mul h2 h2))

/-- Check `S_pref * (hi + 1)^3 ≤ 2 * N_pref * hi^3`, forcing `min(b,c,d) ≤ hi`. -/
def checkEulerUB3 (Np Sp hi : Nat) : Bool :=
  let u := Nat.add hi 1
  let u3 := Nat.mul (Nat.mul u u) u
  let h3 := Nat.mul (Nat.mul hi hi) hi
  Nat.ble (Nat.mul Sp u3) (Nat.mul (Nat.mul 2 Np) h3)

/-- Check `S_pref * (hi + 1)^2 ≤ 2 * N_pref * hi^2`, forcing `min(c,d) ≤ hi`. -/
def checkEulerUB2 (Np Sp hi : Nat) : Bool :=
  let u := Nat.add hi 1
  Nat.ble (Nat.mul Sp (Nat.mul u u)) (Nat.mul (Nat.mul 2 Np) (Nat.mul hi hi))

/-- Check `S_23 * σ((hi + 1)^2)^4 ≤ 2 * N_23 * (hi + 1)^8`, forcing `p_1 ≤ hi`. -/
def checkN23P1UB (hi : Nat) : Bool :=
  let u := Nat.add hi 1
  let u2 := Nat.mul u u
  let su := Nat.add (Nat.add u2 u) 1
  let su2 := Nat.mul su su
  let u4 := Nat.mul u2 u2
  Nat.ble (Nat.mul S23 (Nat.mul su2 su2)) (Nat.mul (Nat.mul 2 N23) (Nat.mul u4 u4))

/-! ### Part 3: Mod-24 `{11, 23}` Filter & Sweep Checkers for `q` (`v_q = 4`) -/

/-- Check a single `q` candidate (`q % 24 ∈ {11, 23}`): composite, `q % 5 = 1`, `q = 167`,
    table-excluded (`floor ≥ 6`), overflow (`2 * Np * q^4 ≤ Sp * σ(q^4)`), or in `allowed`. -/
def checkQCand (Np Sp : Nat) (allowed : List Nat) (q : Nat) : Bool :=
  cond (isComposite q) true
    (cond (Nat.beq (Nat.mod q 5) 1) true
      (cond (Nat.beq q 167) true
        (cond (isTableExcludedV4 q) true
          (cond (Nat.ble (Nat.mul 2 (Nat.mul Np (pow4 q))) (Nat.mul Sp (sigma4 q))) true
            (memNatList q allowed)))))

/-- Check both `24 * m + 11` and `24 * m + 23` in `(lo, hi]` as `q` candidates. -/
def checkQMod24Step (Np Sp lo hi : Nat) (allowed : List Nat) (m : Nat) : Bool :=
  let base := Nat.mul 24 m
  let r1 := Nat.add base 11
  let r2 := Nat.add base 23
  let ok1 := cond (Nat.ble r1 lo) true (cond (Nat.blt hi r1) true (checkQCand Np Sp allowed r1))
  cond ok1
    (cond (Nat.ble r2 lo) true (cond (Nat.blt hi r2) true (checkQCand Np Sp allowed r2)))
    false

/-- Sweep `m ∈ [m0, m0 + steps)` for `q ∈ (lo, hi]`. -/
def checkQRange (Np Sp lo hi : Nat) (allowed : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, m =>
    cond (checkQMod24Step Np Sp lo hi allowed m)
      (checkQRange Np Sp lo hi allowed steps (Nat.add m 1))
      false

/-- Check a raw `q` candidate in Pos 2 (`p_1 < p_2 < q < p_3`) via `checkQuadNoRoot`. -/
def checkPos2QVal (N5 S5 q : Nat) : Bool :=
  checkQuadNoRoot (Nat.mul N5 (pow4 q)) (Nat.mul S5 (sigma4 q))

/-- Check both `24 * m + 11` and `24 * m + 23` in `(p2, hi]` for Pos 2. -/
def checkPos2QMod24Step (N5 S5 p2 hi m : Nat) : Bool :=
  let base := Nat.mul 24 m
  let r1 := Nat.add base 11
  let r2 := Nat.add base 23
  let ok1 := cond (Nat.ble r1 p2) true (cond (Nat.blt hi r1) true (checkPos2QVal N5 S5 r1))
  cond ok1
    (cond (Nat.ble r2 p2) true (cond (Nat.blt hi r2) true (checkPos2QVal N5 S5 r2)))
    false

/-- Binary-tree sweep for Pos 2 (`m ∈ [m0, m0 + 2^depth)`). -/
def checkPos2QTree (N5 S5 p2 hi : Nat) : Nat → Nat → Bool
  | 0, m => checkPos2QMod24Step N5 S5 p2 hi m
  | depth + 1, m =>
    cond (Nat.blt hi (Nat.add (Nat.mul 24 m) 11)) true
      (cond (checkPos2QTree N5 S5 p2 hi depth m)
        (checkPos2QTree N5 S5 p2 hi depth (Nat.add m (Nat.shiftLeft 1 depth)))
        false)

/-- Check a raw `p_3` candidate in Pos 3 (`p_1 < p_2 < p_3 < q`) via `checkQuarticNoRoot`. -/
def checkPos3P3Val (N5 S5 p3 : Nat) : Bool :=
  let p3sq := Nat.mul p3 p3
  let s3 := Nat.add (Nat.add p3sq p3) 1
  checkQuarticNoRoot (Nat.mul N5 p3sq) (Nat.mul S5 s3)

/-- Check both `24 * m + 17` and `24 * m + 23` in `(p2, hi]` for Pos 3. -/
def checkPos3Mod24Step (N5 S5 p2 hi m : Nat) : Bool :=
  let base := Nat.mul 24 m
  let r1 := Nat.add base 17
  let r2 := Nat.add base 23
  let ok1 := cond (Nat.ble r1 p2) true (cond (Nat.blt hi r1) true (checkPos3P3Val N5 S5 r1))
  cond ok1
    (cond (Nat.ble r2 p2) true (cond (Nat.blt hi r2) true (checkPos3P3Val N5 S5 r2)))
    false

/-- Binary-tree sweep for Pos 3 (`m ∈ [m0, m0 + 2^depth)`). -/
def checkPos3Tree (N5 S5 p2 hi : Nat) : Nat → Nat → Bool
  | 0, m => checkPos3Mod24Step N5 S5 p2 hi m
  | depth + 1, m =>
    cond (Nat.blt hi (Nat.add (Nat.mul 24 m) 17)) true
      (cond (checkPos3Tree N5 S5 p2 hi depth m)
        (checkPos3Tree N5 S5 p2 hi depth (Nat.add m (Nat.shiftLeft 1 depth)))
        false)

/-! ### Part 4: Subcase 1a (`17 ∤ N`, `q = 23`) Specs -/

def no17P1Candidates : List Nat := [71, 89]

def no17P2Specs : List (Nat × Nat × List Nat) := [
  (71, 299, [167, 239]),
  (89, 232, [167])
]

def no17Pairs : List (Nat × Nat × Nat) := [
  (71, 167, 496),
  (71, 239, 342),
  (89, 167, 289)
]

def checkNo17P1All : Bool :=
  checkN23P1UB 165 && checkP3Range N23 S23 17 165 no17P1Candidates 7 0

def checkNo17P2SpecEntry (entry : Nat × Nat × List Nat) : Bool :=
  let (p1, hi, allowed) := entry
  let p1sq := Nat.mul p1 p1
  let N4 := Nat.mul N23 p1sq
  let S4 := Nat.mul S23 (Nat.add (Nat.add p1sq p1) 1)
  let m0 := Nat.div p1 24
  let mEnd := Nat.div hi 24
  checkP3UpperBound N4 S4 hi &&
    checkP3Range N4 S4 p1 hi allowed (Nat.add (Nat.sub mEnd m0) 1) m0

def checkNo17P2SpecsAll : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | e :: rest => cond (checkNo17P2SpecEntry e) (checkNo17P2SpecsAll rest) false

def checkNo17PairFull (entry : Nat × Nat × Nat) : Bool :=
  let (p1, p2, hi) := entry
  let p1sq := Nat.mul p1 p1
  let p2sq := Nat.mul p2 p2
  let N5 := Nat.mul (Nat.mul N23 p1sq) p2sq
  let S5 := Nat.mul (Nat.mul S23 (Nat.add (Nat.add p1sq p1) 1))
    (Nat.add (Nat.add p2sq p2) 1)
  let m0 := Nat.div p2 24
  let mEnd := Nat.div hi 24
  Nat.blt mEnd (Nat.add m0 32) &&
    checkP4UpperBound N5 S5 hi &&
    checkP4Tree N5 S5 p2 hi 5 m0

def checkNo17PairsList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | e :: rest => cond (checkNo17PairFull e) (checkNo17PairsList rest) false

/-! ### Part 5: Subcase 1c (`17 ∣ N, v_17 = 2, v_q = 4`) Pos 0..3 Specs -/

def pos0QCandidates : List Nat := [179, 227, 239, 263, 359, 383, 443, 479]

def pos0P1Specs : List (Nat × Nat × List Nat) := [
  (179, 1131, [383, 449, 479, 593, 617, 647, 743, 761, 809, 839, 857, 863, 881, 887,
               911, 929, 953, 977, 983, 1031, 1049, 1097, 1103]),
  (227, 781, [311, 353, 383, 449, 479, 593, 617, 647, 743, 761]),
  (239, 739, [311, 353, 383, 449, 479, 593, 617, 647]),
  (263, 675, [311, 353, 383, 449, 479, 593, 617, 647]),
  (359, 549, [383, 449, 479]),
  (383, 532, [449, 479]),
  (443, 500, [449, 479]),
  (479, 487, [])
]

def pos0OtherPairs : List (Nat × Nat × Nat) := [
  (179, 449, 4738), (179, 479, 3560), (179, 593, 2075), (179, 617, 1942),
  (179, 647, 1810), (179, 743, 1533), (179, 761, 1496), (179, 809, 1414),
  (179, 839, 1371), (179, 857, 1348), (179, 863, 1340), (179, 881, 1319),
  (179, 887, 1313), (179, 911, 1287), (179, 929, 1270), (179, 953, 1249),
  (179, 977, 1229), (179, 983, 1224), (179, 1031, 1190), (179, 1049, 1178),
  (179, 1097, 1150), (179, 1103, 1146),
  (227, 311, 3234), (227, 353, 1996), (227, 383, 1633), (227, 449, 1243),
  (227, 479, 1143), (227, 593, 930), (227, 617, 902), (227, 647, 873),
  (227, 743, 803), (227, 761, 792),
  (239, 311, 2379), (239, 353, 1634), (239, 383, 1382), (239, 449, 1092),
  (239, 479, 1015), (239, 593, 843), (239, 617, 820), (239, 647, 795),
  (263, 311, 1634), (263, 353, 1244), (263, 383, 1093), (263, 449, 903),
  (263, 479, 849), (263, 593, 726), (263, 617, 709), (263, 647, 690),
  (359, 383, 702), (359, 449, 618), (359, 479, 593),
  (383, 449, 587), (383, 479, 563),
  (443, 449, 531), (443, 479, 512)
]

def pos1QSpecs : List (Nat × Nat × List Nat) := [
  (167, 1334, [479, 503, 563, 587, 647, 719, 743, 827, 839, 863, 887, 947, 983,
               1019, 1103, 1163, 1187, 1223, 1259, 1283, 1307, 1319]),
  (239, 739, [263, 359, 383, 443, 479, 503, 563, 587, 647, 719]),
  (311, 596, [359, 383, 443, 479, 503, 563, 587]),
  (353, 554, [359, 383, 443, 479, 503]),
  (383, 532, [443, 479, 503]),
  (449, 498, [479]),
  (479, 487, [])
]

def pos1Pairs : List (Nat × Nat × Nat) := [
  (167, 479, 12634), (167, 503, 7748), (167, 563, 4252), (167, 587, 3682),
  (167, 647, 2852), (167, 719, 2335), (167, 743, 2219), (167, 827, 1926),
  (167, 839, 1895), (167, 863, 1837), (167, 887, 1785), (167, 947, 1678),
  (167, 983, 1626), (167, 1019, 1579), (167, 1103, 1491), (167, 1163, 1441),
  (167, 1187, 1423), (167, 1223, 1398), (167, 1259, 1376), (167, 1283, 1362),
  (167, 1307, 1349), (167, 1319, 1343),
  (239, 263, 7948), (239, 359, 1573), (239, 383, 1382), (239, 443, 1110),
  (239, 479, 1015), (239, 503, 966), (239, 563, 876), (239, 587, 849),
  (239, 647, 795), (239, 719, 749),
  (311, 359, 891), (311, 383, 827), (311, 443, 721), (311, 479, 679),
  (311, 503, 657), (311, 563, 614), (311, 587, 601),
  (353, 359, 761), (353, 383, 714), (353, 443, 633), (353, 479, 601), (353, 503, 584),
  (383, 443, 592), (383, 479, 563), (383, 503, 548),
  (449, 479, 508)
]

/-! ### Part 6: Top-Level Checkers for Pos 0..3 -/

def checkPos0QAll : Bool :=
  checkEulerUB4 N3 S3 485 && checkQRange N3 S3 6 485 pos0QCandidates 21 0

def checkPos0P1SpecEntry (entry : Nat × Nat × List Nat) : Bool :=
  let (q, hi, allowed) := entry
  let N4 := Nat.mul N3 (pow4 q)
  let S4 := Nat.mul S3 (sigma4 q)
  let m0 := Nat.div q 24
  let mEnd := Nat.div hi 24
  checkP3UpperBound N4 S4 hi &&
    checkP3Range N4 S4 q hi allowed (Nat.add (Nat.sub mEnd m0) 1) m0

def checkPos0P1SpecsAll : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | e :: rest => cond (checkPos0P1SpecEntry e) (checkPos0P1SpecsAll rest) false

def checkPos0PairFull (entry : Nat × Nat × Nat) : Bool :=
  let (q, p1, hi) := entry
  let p1sq := Nat.mul p1 p1
  let N5 := Nat.mul (Nat.mul N3 (pow4 q)) p1sq
  let S5 := Nat.mul (Nat.mul S3 (sigma4 q)) (Nat.add (Nat.add p1sq p1) 1)
  let m0 := Nat.div p1 24
  let mEnd := Nat.div hi 24
  Nat.blt mEnd (Nat.add m0 256) &&
    checkP4UpperBound N5 S5 hi &&
    checkP4Tree N5 S5 p1 hi 8 m0

def checkPos0PairsList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | e :: rest => cond (checkPos0PairFull e) (checkPos0PairsList rest) false

def check179_383_Chunk (m0 : Nat) : Bool :=
  checkP4Tree N5_179_383 S5_179_383 383 53532 9 m0

def checkPos1QSpecEntry (entry : Nat × Nat × List Nat) : Bool :=
  let (p1, hi, allowed) := entry
  let p1sq := Nat.mul p1 p1
  let N4 := Nat.mul N3 p1sq
  let S4 := Nat.mul S3 (Nat.add (Nat.add p1sq p1) 1)
  let m0 := Nat.div p1 24
  let mEnd := Nat.div hi 24
  checkEulerUB3 N4 S4 hi &&
    checkQRange N4 S4 p1 hi allowed (Nat.add (Nat.sub mEnd m0) 1) m0

def checkPos1QSpecsAll : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | e :: rest => cond (checkPos1QSpecEntry e) (checkPos1QSpecsAll rest) false

def checkPos1PairFull (entry : Nat × Nat × Nat) : Bool :=
  let (p1, q, hi) := entry
  let p1sq := Nat.mul p1 p1
  let N5 := Nat.mul (Nat.mul N3 p1sq) (pow4 q)
  let S5 := Nat.mul (Nat.mul S3 (Nat.add (Nat.add p1sq p1) 1)) (sigma4 q)
  let m0 := Nat.div q 24
  let mEnd := Nat.div hi 24
  Nat.blt mEnd (Nat.add m0 512) &&
    checkP4UpperBound N5 S5 hi &&
    checkP4Tree N5 S5 q hi 9 m0

def checkPos1PairsList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | e :: rest => cond (checkPos1PairFull e) (checkPos1PairsList rest) false

def checkPos23P1All : Bool :=
  checkEulerUB4 N3 S3 485 && checkP2Range p2Candidates 485 21 0

def checkPos23P2SpecEntry (entry : Nat × Nat × List Nat) : Bool :=
  let (p1, hi, allowed) := entry
  let p1sq := Nat.mul p1 p1
  let N4 := Nat.mul N3 p1sq
  let S4 := Nat.mul S3 (Nat.add (Nat.add p1sq p1) 1)
  let m0 := Nat.div p1 24
  let mEnd := Nat.div hi 24
  checkEulerUB3 N4 S4 hi &&
    checkP3Range N4 S4 p1 hi allowed (Nat.add (Nat.sub mEnd m0) 1) m0

def checkPos23P2SpecsAll : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | e :: rest => cond (checkPos23P2SpecEntry e) (checkPos23P2SpecsAll rest) false

def checkPos2PairFull (entry : Nat × Nat × Nat) : Bool :=
  let (p1, p2, hi) := entry
  let p1sq := Nat.mul p1 p1
  let p2sq := Nat.mul p2 p2
  let N5 := Nat.mul (Nat.mul N3 p1sq) p2sq
  let S5 := Nat.mul (Nat.mul S3 (Nat.add (Nat.add p1sq p1) 1))
    (Nat.add (Nat.add p2sq p2) 1)
  let m0 := Nat.div p2 24
  let mEnd := Nat.div hi 24
  Nat.blt mEnd (Nat.add m0 1024) &&
    checkEulerUB2 N5 S5 hi &&
    checkPos2QTree N5 S5 p2 hi 10 m0

def checkPos2PairsList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | e :: rest => cond (checkPos2PairFull e) (checkPos2PairsList rest) false

def checkPos2_167_449_Chunk (m0 : Nat) : Bool :=
  checkPos2QTree N5_167_449 S5_167_449 449 107960 9 m0

def checkPos3PairFull (entry : Nat × Nat × Nat) : Bool :=
  let (p1, p2, hi) := entry
  let p1sq := Nat.mul p1 p1
  let p2sq := Nat.mul p2 p2
  let N5 := Nat.mul (Nat.mul N3 p1sq) p2sq
  let S5 := Nat.mul (Nat.mul S3 (Nat.add (Nat.add p1sq p1) 1))
    (Nat.add (Nat.add p2sq p2) 1)
  let m0 := Nat.div p2 24
  let mEnd := Nat.div hi 24
  Nat.blt mEnd (Nat.add m0 1024) &&
    checkEulerUB2 N5 S5 hi &&
    checkPos3Tree N5 S5 p2 hi 10 m0

def checkPos3PairsList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | e :: rest => cond (checkPos3PairFull e) (checkPos3PairsList rest) false

def checkPos3_167_449_Chunk (m0 : Nat) : Bool :=
  checkPos3Tree N5_167_449 S5_167_449 449 107960 9 m0

def checkSpecCovers (cands : List Nat) (specs : List (Nat × Nat × List Nat)) : Bool :=
  cands.all (fun x => specs.any (fun e => Nat.beq e.1 x))
def checkSpecsPos (specs : List (Nat × Nat × List Nat)) : Bool :=
  specs.all (fun e => Nat.ble 1 e.2.1)
def checkTriplesPos (ts : List (Nat × Nat × Nat)) : Bool :=
  ts.all (fun e => Nat.ble 1 e.2.2)
def checkSpecsCoverTriples (specs : List (Nat × Nat × List Nat)) (ts : List (Nat × Nat × Nat)) : Bool :=
  specs.all (fun e => e.2.2.all (fun y => memTripleList e.1 y ts))
def checkSpecsCoverTriplesExcept (ex1 ex2 : Nat)
    (specs : List (Nat × Nat × List Nat)) (ts : List (Nat × Nat × Nat)) : Bool :=
  specs.all (fun e => e.2.2.all (fun y => (Nat.beq e.1 ex1 && Nat.beq y ex2) || memTripleList e.1 y ts))

def checkNo17Full : Bool :=
  checkNo17P1All && checkSpecCovers no17P1Candidates no17P2Specs &&
  checkNo17P2SpecsAll no17P2Specs && checkSpecsCoverTriples no17P2Specs no17Pairs &&
  checkNo17PairsList no17Pairs
def checkPos0Full : Bool :=
  checkPos0QAll && checkSpecCovers pos0QCandidates pos0P1Specs &&
  checkPos0P1SpecsAll pos0P1Specs && checkSpecsCoverTriplesExcept 179 383 pos0P1Specs pos0OtherPairs &&
  checkPos0PairsList (pos0OtherPairs.take 28) && checkPos0PairsList (pos0OtherPairs.drop 28) &&
  checkP4UpperBound N5_179_383 S5_179_383 53532 &&
  [15, 527, 1039, 1551, 2063].all check179_383_Chunk
def checkPos1Full : Bool :=
  checkPos23P1All && checkSpecCovers p2Candidates pos1QSpecs && checkSpecsPos pos1QSpecs &&
  checkPos1QSpecsAll pos1QSpecs && checkSpecsCoverTriples pos1QSpecs pos1Pairs &&
  checkPos1PairsList (pos1Pairs.take 24) && checkPos1PairsList (pos1Pairs.drop 24)
def checkPos23Cover : Bool :=
  checkPos23P1All && checkSpecCovers p2Candidates p3Specs && checkSpecsPos p3Specs &&
  checkPos23P2SpecsAll p3Specs && checkSpecsCoverTriplesExcept 167 449 p3Specs otherPairs &&
  checkTriplesPos otherPairs && checkEulerUB2 N5_167_449 S5_167_449 107960
def checkPos2Full : Bool :=
  checkPos23Cover && checkPos2PairsList (otherPairs.take 23) &&
  checkPos2PairsList (otherPairs.drop 23) &&
  [18, 530, 1042, 1554, 2066, 2578, 3090, 3602, 4114].all checkPos2_167_449_Chunk
def checkPos3Full : Bool :=
  checkPos23Cover && checkPos3PairsList (otherPairs.take 23) &&
  checkPos3PairsList (otherPairs.drop 23) &&
  [18, 530, 1042, 1554, 2066, 2578, 3090, 3602, 4114].all checkPos3_167_449_Chunk

/-- Leaf check type for `15 ∣ N` Config B, instantiating polymorphic `RefutationTree`. -/
inductive Div15ConfigBCheck where
  | full | no17 | pos0 | pos1 | pos2 | pos3 : Div15ConfigBCheck
  | quadNoRoot (N6 S6 : Nat) | quarticNoRoot (N6 S6 : Nat) : Div15ConfigBCheck
  | omegaCeiling (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem : Nat) : Div15ConfigBCheck
  | cofactorPowDvd (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem idx : Nat) : Div15ConfigBCheck
  deriving Repr, BEq

abbrev Div15ConfigBTree := UALBF.Kernel.RefutationTree Div15ConfigBCheck

def checkDiv15ConfigB : Div15ConfigBCheck → Bool
  | .full => checkNo17Full && checkPos0Full && checkPos1Full && checkPos2Full && checkPos3Full
  | .no17 => checkNo17Full
  | .pos0 => checkPos0Full
  | .pos1 => checkPos1Full
  | .pos2 => checkPos2Full
  | .pos3 => checkPos3Full
  | .quadNoRoot N6 S6 => checkQuadNoRoot N6 S6
  | .quarticNoRoot N6 S6 => checkQuarticNoRoot N6 S6
  | .omegaCeiling es rem => UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries es rem
  | .cofactorPowDvd es rem idx => UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries es rem idx

end UALBF.QPN.Div15ConfigB
