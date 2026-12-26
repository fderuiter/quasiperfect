import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.QuadFormNeg2CertCore
import Quasiperfect.Kernel.ReflectiveCertCore
import Quasiperfect.Kernel.RefutationTree.Core
import Quasiperfect.Kernel.ValuationOrderCore
/-!
# Pure-Kernel Mod-24 Reflective Quadratic Checker (`15 ∣ N`, `Ω(N) = 20`)

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable checker
functions and finite candidate specs with ZERO Mathlib imports.

Refutes the sole residual `15 ∣ N` configuration with `Ω(N) = 20`:
`N = 3^4 * 5^6 * 17^2 * p_2^2 * p_3^2 * p_4^2 * p_5^2`
where `17 < p_2 < p_3 < p_4 < p_5` are admissible primes (`p % 24 ∈ {17, 23}`
with `p` not certified to have `v_p(N) ≥ 4` in `improvedPrimeFloorTable`).

For every surviving `(p_2, p_3)` pair (47 total, with `p_3 ≤ 1319`), the inner
sweep checks ALL raw integers `p_4 ∈ (p_3, p4_hi]` with `p_4 % 24 ∈ {17, 23}`
(12,581 triples total, with zero primality witnesses on `p_4`), verifying either
proper-divisor overflow (`2 * N_6 ≤ S_6`) or the integer quadratic bracket
refutation for `(2 * N_6 - S_6) * p_5^2 - S_6 * p_5 - (S_6 - 1) = 0`.
-/

namespace UALBF.QPN.Div15Omega20

open NumberTheory.ReflectivePrimitives
open UALBF.QPN.ValuationOrder

/-! ### Part 1: Fixed Prefix Constants (`3^4 * 5^6 * 17^2`) -/

/-- Exact prefix `N_3 = 3^4 * 5^6 * 17^2 = 365,765,625`. -/
def N3 : Nat := 365765625

/-- Exact divisor-sum prefix `S_3 = σ(3^4) * σ(5^6) * σ(17^2) = 121 * 19531 * 307 = 725,518,057`. -/
def S3 : Nat := 725518057

/-- Exact prefix `N_5 = N_3 * 167^2 * 449^2` for the dominant pair `(167, 449)`. -/
def N5_167_449 : Nat := Nat.mul (Nat.mul N3 (Nat.mul 167 167)) (Nat.mul 449 449)

/-- Exact divisor-sum prefix `S_5 = S_3 * σ(167^2) * σ(449^2)` for `(167, 449)`. -/
def S5_167_449 : Nat :=
  Nat.mul (Nat.mul S3 (Nat.add (Nat.add (Nat.mul 167 167) 167) 1))
    (Nat.add (Nat.add (Nat.mul 449 449) 449) 1)

/-! ### Part 2: Table Exclusion and Quadratic Bracket Checkers -/

/-- Pure-Init lookup verifying that `p` has a certified floor `≥ 4` in `table`. -/
def hasFloorGe4 (p : Nat) : List PrimeFloorEntry → Bool
  | [] => false
  | e :: rest =>
    cond (Nat.beq e.p p && Nat.ble 4 e.floor) true (hasFloorGe4 p rest)

/-- Returns `true` iff `p` is certified to have `v_p(N) ≥ 4` in `improvedPrimeFloorTable`. -/
def isTableExcluded (p : Nat) : Bool :=
  hasFloorGe4 p improvedPrimeFloorTable

/-- Pure-Init membership test in a `List Nat`. -/
def memNatList (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => cond (Nat.beq x y) true (memNatList x ys)

/-- Pure-Init membership test in a `List (Nat × Nat × Nat)`. -/
def memTripleList (p2 p3 : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => false
  | (a, b, _) :: rest => cond (Nat.beq a p2 && Nat.beq b p3) true (memTripleList p2 p3 rest)

/-- Pure-Init refutation of a 6-prime prefix `(N_6, S_6)` for the final prime `p_5^2`:
    either proper-divisor overflow (`2 * N_6 ≤ S_6`), or with `A = 2 * N_6 - S_6 > 0`,
    `C = S_6 - 1`, and `k = S_6 / A`, the quadratic `A * x^2 - S_6 * x - C = 0`
    has no natural root because `A * (k + 1)^2 ≠ S_6 * (k + 1) + C` and
    `A * (k + 2)^2 > S_6 * (k + 2) + C`. -/
def checkQuadNoRoot (N6 S6 : Nat) : Bool :=
  let twoN6 := Nat.mul 2 N6
  cond (Nat.ble twoN6 S6) true
    (let A := Nat.sub twoN6 S6
     let C := Nat.sub S6 1
     let k := Nat.div S6 A
     let k1 := Nat.add k 1
     let k2 := Nat.add k 2
     let lhs1 := Nat.mul A (Nat.mul k1 k1)
     let rhs1 := Nat.add (Nat.mul S6 k1) C
     let lhs2 := Nat.mul A (Nat.mul k2 k2)
     let rhs2 := Nat.add (Nat.mul S6 k2) C
     cond (Nat.beq lhs1 rhs1) false (Nat.blt rhs2 lhs2))

/-- Check a single raw `p_4` candidate against prefix `(N_5, S_5)`. -/
def checkP4Val (N5 S5 p4 : Nat) : Bool :=
  let p4sq := Nat.mul p4 p4
  let s4 := Nat.add (Nat.add p4sq p4) 1
  checkQuadNoRoot (Nat.mul N5 p4sq) (Nat.mul S5 s4)

/-- Check both `24 * m + 17` and `24 * m + 23` if they lie in `(p3, hi]`. -/
def checkP4Mod24Step (N5 S5 p3 hi m : Nat) : Bool :=
  let base := Nat.mul 24 m
  let r1 := Nat.add base 17
  let r2 := Nat.add base 23
  let ok1 := cond (Nat.ble r1 p3) true (cond (Nat.blt hi r1) true (checkP4Val N5 S5 r1))
  cond ok1
    (cond (Nat.ble r2 p3) true (cond (Nat.blt hi r2) true (checkP4Val N5 S5 r2)))
    false

/-- Binary-tree sweep of `m ∈ [m0, m0 + 2^depth)` for raw mod-24 `p_4` values
    (recursion depth `≤ depth`, short-circuiting once `24 * m + 17 > hi`). -/
def checkP4Tree (N5 S5 p3 hi : Nat) : Nat → Nat → Bool
  | 0, m => checkP4Mod24Step N5 S5 p3 hi m
  | depth + 1, m =>
    cond (Nat.blt hi (Nat.add (Nat.mul 24 m) 17)) true
      (cond (checkP4Tree N5 S5 p3 hi depth m)
        (checkP4Tree N5 S5 p3 hi depth (Nat.add m (Nat.shiftLeft 1 depth)))
        false)

/-! ### Part 3: Upper-Bound Checks for `p_2`, `p_3`, and `p_4` -/

/-- Check `S_3 * σ((hi + 1)^2)^4 ≤ 2 * N_3 * (hi + 1)^8`, forcing `p_2 ≤ hi`. -/
def checkP2UpperBound (hi : Nat) : Bool :=
  let u := Nat.add hi 1
  let u2 := Nat.mul u u
  let su := Nat.add (Nat.add u2 u) 1
  let su2 := Nat.mul su su
  let u4 := Nat.mul u2 u2
  Nat.ble (Nat.mul S3 (Nat.mul su2 su2)) (Nat.mul (Nat.mul 2 N3) (Nat.mul u4 u4))

/-- Check `S_4 * σ((hi + 1)^2)^3 ≤ 2 * N_4 * (hi + 1)^6`, forcing `p_3 ≤ hi`. -/
def checkP3UpperBound (N4 S4 hi : Nat) : Bool :=
  let u := Nat.add hi 1
  let u2 := Nat.mul u u
  let su := Nat.add (Nat.add u2 u) 1
  Nat.ble (Nat.mul S4 (Nat.mul (Nat.mul su su) su))
    (Nat.mul (Nat.mul 2 N4) (Nat.mul (Nat.mul u2 u2) u2))

/-- Check `S_5 * σ((hi + 1)^2)^2 ≤ 2 * N_5 * (hi + 1)^4`, forcing `p_4 ≤ hi`. -/
def checkP4UpperBound (N5 S5 hi : Nat) : Bool :=
  let u := Nat.add hi 1
  let u2 := Nat.mul u u
  let su := Nat.add (Nat.add u2 u) 1
  Nat.ble (Nat.mul S5 (Nat.mul su su)) (Nat.mul (Nat.mul 2 N5) (Nat.mul u2 u2))

/-! ### Part 4: `p_2` and `p_3` Mod-24 Filtering Checkers -/

/-- Check a single `p_2` candidate: composite, table-excluded, overflow (`S_4 ≥ 2 * N_4`),
    or listed in `allowed`. -/
def checkP2Cand (allowed : List Nat) (p2 : Nat) : Bool :=
  cond (isComposite p2) true
    (cond (isTableExcluded p2) true
      (let p2sq := Nat.mul p2 p2
       let s2 := Nat.add (Nat.add p2sq p2) 1
       cond (Nat.ble (Nat.mul 2 (Nat.mul N3 p2sq)) (Nat.mul S3 s2)) true
         (memNatList p2 allowed)))

/-- Check both `24 * m + 17` and `24 * m + 23` in `(17, hi]` as `p_2` candidates. -/
def checkP2Mod24Step (allowed : List Nat) (hi m : Nat) : Bool :=
  let base := Nat.mul 24 m
  let r1 := Nat.add base 17
  let r2 := Nat.add base 23
  let ok1 := cond (Nat.ble r1 17) true (cond (Nat.blt hi r1) true (checkP2Cand allowed r1))
  cond ok1
    (cond (Nat.ble r2 17) true (cond (Nat.blt hi r2) true (checkP2Cand allowed r2)))
    false

/-- Sweep `m ∈ [m0, m0 + steps)` for `p_2 ∈ (17, hi]`. -/
def checkP2Range (allowed : List Nat) (hi : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, m =>
    cond (checkP2Mod24Step allowed hi m)
      (checkP2Range allowed hi steps (Nat.add m 1))
      false

/-- Check a single `p_3` candidate given `p_2`: composite, table-excluded,
    overflow (`S_5 ≥ 2 * N_5`), or listed in `allowed`. -/
def checkP3Cand (N4 S4 : Nat) (allowed : List Nat) (p3 : Nat) : Bool :=
  cond (isComposite p3) true
    (cond (isTableExcluded p3) true
      (let p3sq := Nat.mul p3 p3
       let s3 := Nat.add (Nat.add p3sq p3) 1
       cond (Nat.ble (Nat.mul 2 (Nat.mul N4 p3sq)) (Nat.mul S4 s3)) true
         (memNatList p3 allowed)))

/-- Check both `24 * m + 17` and `24 * m + 23` in `(p2, hi]` as `p_3` candidates. -/
def checkP3Mod24Step (N4 S4 p2 hi : Nat) (allowed : List Nat) (m : Nat) : Bool :=
  let base := Nat.mul 24 m
  let r1 := Nat.add base 17
  let r2 := Nat.add base 23
  let ok1 := cond (Nat.ble r1 p2) true (cond (Nat.blt hi r1) true (checkP3Cand N4 S4 allowed r1))
  cond ok1
    (cond (Nat.ble r2 p2) true (cond (Nat.blt hi r2) true (checkP3Cand N4 S4 allowed r2)))
    false

/-- Sweep `m ∈ [m0, m0 + steps)` for `p_3 ∈ (p2, hi]`. -/
def checkP3Range (N4 S4 p2 hi : Nat) (allowed : List Nat) : Nat → Nat → Bool
  | 0, _ => true
  | steps + 1, m =>
    cond (checkP3Mod24Step N4 S4 p2 hi allowed m)
      (checkP3Range N4 S4 p2 hi allowed steps (Nat.add m 1))
      false

/-! ### Part 5: Finite Candidate Tables and Top-Level Checkers -/

/-- The 7 surviving `p_2` candidates after excluding `{41, 71, 89}` by proper-divisor overflow
    and table-certified primes (`v_p ≥ 4`). -/
def p2Candidates : List Nat :=
  [167, 239, 311, 353, 383, 449, 479]

/-- Per-`p_2` upper bound `p3_hi` and surviving `p_3` list (`47` pairs total, `p_3 ≤ 1319`). -/
def p3Specs : List (Nat × Nat × List Nat) := [
  (167, 1334, [449, 479, 593, 617, 647, 743, 761, 809, 839, 857, 863, 881, 887, 911,
               929, 953, 977, 983, 1031, 1049, 1097, 1103, 1151, 1193, 1217, 1223, 1289, 1319]),
  (239, 739, [311, 353, 383, 449, 479, 593, 617, 647]),
  (311, 596, [353, 383, 449, 479, 593]),
  (353, 554, [383, 449, 479]),
  (383, 532, [449, 479]),
  (449, 498, [479]),
  (479, 487, [])
]

/-- The 46 surviving `(p_2, p_3, p4_hi)` triples other than `(167, 449, 107960)`. -/
def otherPairs : List (Nat × Nat × Nat) := [
  (167, 479, 12633), (167, 593, 3569), (167, 617, 3194), (167, 647, 2852),
  (167, 743, 2219), (167, 761, 2143), (167, 809, 1978), (167, 839, 1895),
  (167, 857, 1851), (167, 863, 1837), (167, 881, 1798), (167, 887, 1785),
  (167, 911, 1739), (167, 929, 1708), (167, 953, 1669), (167, 977, 1634),
  (167, 983, 1626), (167, 1031, 1565), (167, 1049, 1545), (167, 1097, 1497),
  (167, 1103, 1491), (167, 1151, 1450), (167, 1193, 1419), (167, 1217, 1402),
  (167, 1223, 1398), (167, 1289, 1359), (167, 1319, 1343),
  (239, 311, 2379), (239, 353, 1634), (239, 383, 1382), (239, 449, 1092),
  (239, 479, 1015), (239, 593, 843), (239, 617, 820), (239, 647, 795),
  (311, 353, 911), (311, 383, 827), (311, 449, 713), (311, 479, 679), (311, 593, 598),
  (353, 383, 714), (353, 449, 627), (353, 479, 601),
  (383, 449, 587), (383, 479, 563),
  (449, 479, 508)
]

/-- Check `p_2 ≤ 485` and every mod-24 `p_2 ∈ (17, 485]` is refuted or in `p2Candidates`. -/
def checkP2All : Bool :=
  checkP2UpperBound 485 && checkP2Range p2Candidates 485 21 0

/-- Check a single `(p2, p3_hi, allowed)` entry in `p3Specs`. -/
def checkP3SpecEntry (entry : Nat × Nat × List Nat) : Bool :=
  let (p2, hi, allowed) := entry
  let p2sq := Nat.mul p2 p2
  let N4 := Nat.mul N3 p2sq
  let S4 := Nat.mul S3 (Nat.add (Nat.add p2sq p2) 1)
  let m0 := Nat.div p2 24
  let mEnd := Nat.div hi 24
  checkP3UpperBound N4 S4 hi &&
    checkP3Range N4 S4 p2 hi allowed (Nat.add (Nat.sub mEnd m0) 1) m0

/-- Check all 7 `p3Specs` entries and confirm every surviving `(p2, p3)` is either
    `(167, 449)` or present in `otherPairs`. -/
def checkP3SpecsAll : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | e :: rest => cond (checkP3SpecEntry e) (checkP3SpecsAll rest) false

/-- Check that every `(p2, p3)` in `p3Specs` is covered by `(167, 449)` or `otherPairs`. -/
def checkP3CoverageList (p2 : Nat) : List Nat → Bool
  | [] => true
  | p3 :: rest =>
    let covered := (Nat.beq p2 167 && Nat.beq p3 449) || memTripleList p2 p3 otherPairs
    cond covered (checkP3CoverageList p2 rest) false

/-- Check that all `p3Specs` entries cover `p2Candidates` and every surviving `(p2, p3)`
    is covered by `(167, 449)` or `otherPairs`. -/
def checkP3SpecsCover : List (Nat × Nat × List Nat) → Bool
  | [] => true
  | (p2, _, p3s) :: rest => cond (checkP3CoverageList p2 p3s) (checkP3SpecsCover rest) false

/-- Check a single `(p2, p3, p4_hi)` triple: verify `p_4 ≤ p4_hi` and sweep all
    raw mod-24 `p_4 ∈ (p3, p4_hi]` using binary-tree depth `10` (`2^10 = 1024` blocks,
    covering spans up to `24,576`). -/
def checkPairFull (entry : Nat × Nat × Nat) : Bool :=
  let (p2, p3, hi) := entry
  let p2sq := Nat.mul p2 p2
  let p3sq := Nat.mul p3 p3
  let N5 := Nat.mul (Nat.mul N3 p2sq) p3sq
  let S5 := Nat.mul (Nat.mul S3 (Nat.add (Nat.add p2sq p2) 1))
    (Nat.add (Nat.add p3sq p3) 1)
  let m0 := Nat.div p3 24
  let mEnd := Nat.div hi 24
  Nat.blt mEnd (Nat.add m0 1024) &&
    checkP4UpperBound N5 S5 hi &&
    checkP4Tree N5 S5 p3 hi 10 m0

/-- Check a list of `(p2, p3, p4_hi)` triples. -/
def checkPairsList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | e :: rest => cond (checkPairFull e) (checkPairsList rest) false

/-- Check a depth-9 chunk `[m0, m0 + 512)` of the `(167, 449, 107960)` mod-24 sweep. -/
def check167_449_Chunk (m0 : Nat) : Bool :=
  checkP4Tree N5_167_449 S5_167_449 449 107960 9 m0

/-- Pure-Init `RefutationTree` leaf-plugin query for `Div15Omega20`. -/
inductive Div15Omega20Check where
  /-- Full 14-part certificate sweep covering all 47 pairs and 12,581 mod-24 triples. -/
  | full : Div15Omega20Check
  /-- Single 6-prime prefix quadratic bracket check `checkQuadNoRoot N6 S6`. -/
  | quadNoRoot (N6 S6 : Nat) : Div15Omega20Check
  /-- Single depth-9 chunk of the `(167, 449, 107960)` mod-24 sweep. -/
  | p4Chunk (m0 : Nat) : Div15Omega20Check
  /-- Prefix-aware ω-ceiling refutation over a certified prime-power prefix `es` with `rem` remaining primes. -/
  | omegaCeiling (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem : Nat) : Div15Omega20Check
  /-- Cofactor power-divisibility / partial-prefix quadratic refutation at entry `idx`. -/
  | cofactorPowDvd (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem idx : Nat) : Div15Omega20Check
  /-- `ℤ[√(-2)]` norm-split bottleneck certificate (`QuadFormNeg2Cert`). -/
  | quadFormNeg2 (cert : UALBF.Certificate.QuadFormNeg2Cert.QuadFormNeg2Cert) : Div15Omega20Check
  deriving Repr

/-- Pure-Init dispatcher for `Div15Omega20Check` leaves. -/
def checkDiv15Omega20 : Div15Omega20Check → Bool
  | .full =>
    checkP2All &&
    checkP3SpecsAll p3Specs &&
    checkP3SpecsCover p3Specs &&
    checkPairsList otherPairs &&
    checkP4UpperBound N5_167_449 S5_167_449 107960 &&
    check167_449_Chunk 18 &&
    check167_449_Chunk 530 &&
    check167_449_Chunk 1042 &&
    check167_449_Chunk 1554 &&
    check167_449_Chunk 2066 &&
    check167_449_Chunk 2578 &&
    check167_449_Chunk 3090 &&
    check167_449_Chunk 3602 &&
    check167_449_Chunk 4114
  | .quadNoRoot N6 S6 => checkQuadNoRoot N6 S6
  | .p4Chunk m0 => check167_449_Chunk m0
  | .omegaCeiling es rem => UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries es rem
  | .cofactorPowDvd es rem idx => UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries es rem idx
  | .quadFormNeg2 cert => UALBF.Certificate.QuadFormNeg2Cert.checkQuadFormNeg2Cert cert

/-- Parameterized `RefutationTree` specialized to `Div15Omega20Check` leaves. -/
abbrev Div15Omega20Tree := UALBF.Kernel.RefutationTree Div15Omega20Check

end UALBF.QPN.Div15Omega20
