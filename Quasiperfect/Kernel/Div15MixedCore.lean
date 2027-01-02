import NumberTheory.ReflectivePrimitives
import NumberTheory.PrimalityCert
import Quasiperfect.Kernel.ValuationOrderCore
import Quasiperfect.Kernel.Div15Omega20Core
import Quasiperfect.Kernel.Div15ConfigBCore
import Quasiperfect.Kernel.RefutationTree.Core
/-!
# Shared Pure-Init Reflective Primitives for `15 ∣ N` Mixed-Exponent & 8-Prime Profiles

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable checker
functions with ZERO Mathlib imports:
- `pow6`, `sigma6`, `hasFloorGe8`, `isTableExcludedV6`, `checkSexticNoRoot` (for `v_q = 6`)
- Cattaneo modular filters (`isCattaneoBadV2`, `isCattaneoBadV4`, `isCattaneoBadV6`)
  and explicit prime-witness checker `checkCattaneoPrimeWit`
- Fast quadratic bracket checker `checkQuadFast` and single-use mod-48 / mod-1680
  wheel sweep `checkWheel1680` / `checkTree1680`.
-/

namespace UALBF.QPN.Div15Mixed

open NumberTheory.ReflectivePrimitives
open UALBF.QPN.ValuationOrder
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB

/-! ### Part 1: Sextic Powers, Table Exclusion, and Sextic Bracket Checker -/

/-- Exact `q^6`. -/
def pow6 (q : Nat) : Nat :=
  let q2 := Nat.mul q q
  let q3 := Nat.mul q2 q
  Nat.mul q3 q3

/-- Exact `σ(q^6) = q^6 + q^5 + q^4 + q^3 + q^2 + q + 1`. -/
def sigma6 (q : Nat) : Nat :=
  let q2 := Nat.mul q q
  let q3 := Nat.mul q2 q
  let q4 := Nat.mul q2 q2
  let q5 := Nat.mul q4 q
  let q6 := Nat.mul q3 q3
  Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (Nat.add q6 q5) q4) q3) q2) q) 1

/-- Pure-Init lookup verifying that `q` has a certified floor `≥ 8` in `table`. -/
def hasFloorGe8 (q : Nat) : List PrimeFloorEntry → Bool
  | [] => false
  | e :: rest =>
    cond (Nat.beq e.p q && Nat.ble 8 e.floor) true (hasFloorGe8 q rest)

/-- Returns `true` iff `q` is certified to have `v_q(N) ≥ 8` in `improvedPrimeFloorTable`. -/
def isTableExcludedV6 (q : Nat) : Bool :=
  hasFloorGe8 q improvedPrimeFloorTable

/-- Pure-Init refutation of a 6-prime prefix `(N_6, S_6)` for a final sextic prime `q^6`:
    either `2 * N_6 ≤ S_6`, or with `A = 2 * N_6 - S_6 > 0`, `C = S_6 - 1`, `k = S_6 / A`,
    the sextic `A * x^6 - S_6 * (x^5 + x^4 + x^3 + x^2 + x) - C = 0` has no natural root `x ≥ 2`
    because `x = k + 1` is not a root and at `x = k + 1` or `k + 2` we have `LHS > RHS`. -/
def checkSexticNoRoot (N6 S6 : Nat) : Bool :=
  let twoN6 := Nat.mul 2 N6
  cond (Nat.ble twoN6 S6) true
    (let A := Nat.sub twoN6 S6
     let C := Nat.sub S6 1
     let k := Nat.div S6 A
     let k1 := Nat.add k 1
     let k1_2 := Nat.mul k1 k1
     let k1_3 := Nat.mul k1_2 k1
     let k1_4 := Nat.mul k1_2 k1_2
     let k1_5 := Nat.mul k1_4 k1
     let k1_6 := Nat.mul k1_3 k1_3
     let lhs1 := Nat.mul A k1_6
     let rhs1 := Nat.add (Nat.mul S6 (Nat.add (Nat.add (Nat.add (Nat.add k1_5 k1_4) k1_3) k1_2) k1)) C
     cond (Nat.beq lhs1 rhs1) false
       (cond (Nat.blt rhs1 lhs1) true
         (let k2 := Nat.add k 2
          let k2_2 := Nat.mul k2 k2
          let k2_3 := Nat.mul k2_2 k2
          let k2_4 := Nat.mul k2_2 k2_2
          let k2_5 := Nat.mul k2_4 k2
          let k2_6 := Nat.mul k2_3 k2_3
          let lhs2 := Nat.mul A k2_6
          let rhs2 := Nat.add (Nat.mul S6 (Nat.add (Nat.add (Nat.add (Nat.add k2_5 k2_4) k2_3) k2_2) k2)) C
          Nat.blt rhs2 lhs2)))

/-! ### Part 2: Cattaneo Modular Filters and Prime Witness Checker -/

/-- Pure-Init Cattaneo filter for `v_p(N) = 2`: returns `true` iff `p^2 + p + 1` is divisible
    by a small prime `q ∈ {7, 13, 31, 37, 61, 79}` (all `q ≡ 5, 7 (mod 8)`). -/
def isCattaneoBadV2 (p : Nat) : Bool :=
  let r7 := Nat.mod p 7
  cond (Nat.beq r7 2 || Nat.beq r7 4) true
  (let r13 := Nat.mod p 13
   cond (Nat.beq r13 3 || Nat.beq r13 9) true
   (let r31 := Nat.mod p 31
    cond (Nat.beq r31 5 || Nat.beq r31 25) true
    (let r37 := Nat.mod p 37
     cond (Nat.beq r37 10 || Nat.beq r37 26) true
     (let r61 := Nat.mod p 61
      cond (Nat.beq r61 13 || Nat.beq r61 47) true
      (let r79 := Nat.mod p 79
       Nat.beq r79 23 || Nat.beq r79 55)))))

/-- Pure-Init Cattaneo filter for `v_q(N) = 4`: returns `true` iff `σ(q^4)` is divisible
    by a small prime `r ∈ {31, 61, 71, 101}` (all `r ≡ 5, 7 (mod 8)`). -/
def isCattaneoBadV4 (q : Nat) : Bool :=
  let r31 := Nat.mod q 31
  cond (Nat.beq r31 2 || Nat.beq r31 4 || Nat.beq r31 8 || Nat.beq r31 16) true
  (let r61 := Nat.mod q 61
   cond (Nat.beq r61 9 || Nat.beq r61 20 || Nat.beq r61 34 || Nat.beq r61 58) true
   (let r71 := Nat.mod q 71
    cond (Nat.beq r71 5 || Nat.beq r71 25 || Nat.beq r71 54 || Nat.beq r71 57) true
    (let r101 := Nat.mod q 101
     Nat.beq r101 36 || Nat.beq r101 84 || Nat.beq r101 87 || Nat.beq r101 95)))

/-- Pure-Init Cattaneo filter for `v_q(N) = 6`: returns `true` iff `σ(q^6)` is divisible
    by a small prime `r ∈ {7, 29, 71, 127}` (all `r ≡ 5, 7 (mod 8)`). -/
def isCattaneoBadV6 (q : Nat) : Bool :=
  cond (Nat.beq (Nat.mod q 7) 1) true
  (let r29 := Nat.mod q 29
   cond (Nat.beq r29 7 || Nat.beq r29 16 || Nat.beq r29 20 ||
         Nat.beq r29 23 || Nat.beq r29 24 || Nat.beq r29 25) true
   (let r71 := Nat.mod q 71
    cond (Nat.beq r71 20 || Nat.beq r71 30 || Nat.beq r71 32 ||
          Nat.beq r71 37 || Nat.beq r71 45 || Nat.beq r71 48) true
    (let r127 := Nat.mod q 127
     Nat.beq r127 2 || Nat.beq r127 4 || Nat.beq r127 8 ||
     Nat.beq r127 16 || Nat.beq r127 32 || Nat.beq r127 64)))

/-- Pure-Init Cattaneo witness check for `v_p(N) = 2`: verifies `q = cert.target` is prime,
    `q % 8 ∈ {5, 7}`, and `q ∣ p^2 + p + 1`. -/
def checkCattaneoPrimeWit (p : Nat) (cert : PrimalityCert) : Bool :=
  let q := cert.target
  checkPrimalityCert cert &&
  (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
  Nat.beq (Nat.mod (Nat.add (Nat.add (Nat.mul p p) p) 1) q) 0

/-! ### Part 3: Fast Quadratic Checker & Mod-1680 Wheel with Single-Use Mod-48 Fast Path -/

/-- Exact fast quadratic refutation for `A * x^2 - S * (x + 1) + 1 = 0`:
    since `x = k + 1` (`k = S / A`) is the unique possible natural root, it suffices to
    verify `r * (k + 2) ≠ A + 1` where `r = S % A`. -/
def checkQuadFast (N6 S6 : Nat) : Bool :=
  let twoN6 := Nat.mul 2 N6
  cond (Nat.ble twoN6 S6) true
    (let A := Nat.sub twoN6 S6
     let k := Nat.div S6 A
     let r := Nat.mod S6 A
     cond (Nat.beq (Nat.mul r (Nat.add k 2)) (Nat.add A 1)) false true)

/-- Slow-path exact check for `p_5` given `A6 = 2 * N6 - S6` and `S6`. -/
def checkP5Slow (A6 S6 p : Nat) : Bool :=
  let p2 := Nat.mul p p
  let A7 := Nat.sub (Nat.mul A6 p2) (Nat.mul S6 (Nat.add p 1))
  let S7 := Nat.mul S6 (Nat.add (Nat.add p2 p) 1)
  let k := Nat.div S7 A7
  let r := Nat.mod S7 A7
  cond (Nat.beq (Nat.mul r (Nat.add k 2)) (Nat.add A7 1)) false true

/-- Single-use mod-48 fast path for `p_5` given `A6 = 2 * N6 - S6`, `S6`, and the unique
    required residue `t = (p_6 - 1) % 48` forced by `σ(N) ≡ 3 (mod 16)` and `p_6 ≡ 2 (mod 3)`. -/
def checkP5Fast (A6 S6 t p : Nat) : Bool :=
  cond
    (Nat.beq
      (Nat.mod
        (Nat.div
          (Nat.mul S6 (Nat.add (Nat.add (Nat.mul p p) p) 1))
          (Nat.sub (Nat.mul A6 (Nat.mul p p)) (Nat.mul S6 (Nat.add p 1))))
        48)
      t)
    (checkP5Slow A6 S6 p)
    true

def checkWheel1680_0 (A6 S6 t1 t7 t9 t15 b : Nat) : Bool :=
  cond (checkP5Fast A6 S6 t1 (Nat.add b 17))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 41))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 47))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 71))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 89))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 113))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 143))
    (checkP5Fast A6 S6 t7 (Nat.add b 167)) false) false) false) false) false) false) false

def checkWheel1680_1 (A6 S6 t1 t7 t9 t15 b : Nat) : Bool :=
  cond (checkP5Fast A6 S6 t1 (Nat.add b 209))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 239))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 257))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 281))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 311))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 353))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 377))
    (checkP5Fast A6 S6 t15 (Nat.add b 383)) false) false) false) false) false) false) false

def checkWheel1680_2 (A6 S6 t1 t7 t9 t15 b : Nat) : Bool :=
  cond (checkP5Fast A6 S6 t7 (Nat.add b 407))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 449))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 479))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 503))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 521))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 551))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 593))
    (checkP5Fast A6 S6 t9 (Nat.add b 617)) false) false) false) false) false) false) false

def checkWheel1680_3 (A6 S6 t1 t7 t9 t15 b : Nat) : Bool :=
  cond (checkP5Fast A6 S6 t7 (Nat.add b 647))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 671))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 689))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 713))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 719))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 743))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 761))
    (checkP5Fast A6 S6 t7 (Nat.add b 839)) false) false) false) false) false) false) false

def checkWheel1680_4 (A6 S6 t1 t7 t9 t15 b : Nat) : Bool :=
  cond (checkP5Fast A6 S6 t9 (Nat.add b 857))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 881))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 887))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 911))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 929))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 953))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 983))
    (checkP5Fast A6 S6 t15 (Nat.add b 1007)) false) false) false) false) false) false) false

def checkWheel1680_5 (A6 S6 t1 t7 t9 t15 b : Nat) : Bool :=
  cond (checkP5Fast A6 S6 t9 (Nat.add b 1049))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 1079))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 1097))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 1121))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 1151))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 1193))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 1217))
    (checkP5Fast A6 S6 t7 (Nat.add b 1223)) false) false) false) false) false) false) false

def checkWheel1680_6 (A6 S6 t1 t7 t9 t15 b : Nat) : Bool :=
  cond (checkP5Fast A6 S6 t15 (Nat.add b 1247))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 1289))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 1319))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 1343))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 1361))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 1391))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 1433))
    (checkP5Fast A6 S6 t1 (Nat.add b 1457)) false) false) false) false) false) false) false

def checkWheel1680_7 (A6 S6 t1 t7 t9 t15 b : Nat) : Bool :=
  cond (checkP5Fast A6 S6 t15 (Nat.add b 1487))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 1511))
    (cond (checkP5Fast A6 S6 t9 (Nat.add b 1529))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 1553))
    (cond (checkP5Fast A6 S6 t7 (Nat.add b 1559))
    (cond (checkP5Fast A6 S6 t15 (Nat.add b 1583))
    (cond (checkP5Fast A6 S6 t1 (Nat.add b 1601))
    (checkP5Fast A6 S6 t15 (Nat.add b 1679)) false) false) false) false) false) false) false

/-- Unrolled 64-residue mod-1680 wheel (`r % 24 ∈ {17, 23}`, `5 ∤ r`, `r % 7 ∉ {0, 2, 4}`). -/
def checkWheel1680 (A6 S6 t1 t7 t9 t15 b : Nat) : Bool :=
  cond (checkWheel1680_0 A6 S6 t1 t7 t9 t15 b)
  (cond (checkWheel1680_1 A6 S6 t1 t7 t9 t15 b)
  (cond (checkWheel1680_2 A6 S6 t1 t7 t9 t15 b)
  (cond (checkWheel1680_3 A6 S6 t1 t7 t9 t15 b)
  (cond (checkWheel1680_4 A6 S6 t1 t7 t9 t15 b)
  (cond (checkWheel1680_5 A6 S6 t1 t7 t9 t15 b)
  (cond (checkWheel1680_6 A6 S6 t1 t7 t9 t15 b)
        (checkWheel1680_7 A6 S6 t1 t7 t9 t15 b) false) false) false) false) false) false) false

/-- Binary-tree sweep of `m ∈ [m0, m0 + 2^depth)` over mod-1680 wheel blocks,
    short-circuiting once `1680 * m + 17 > hi`. -/
def checkTree1680 (A6 S6 t1 t7 t9 t15 hi : Nat) : Nat → Nat → Bool
  | 0, m => checkWheel1680 A6 S6 t1 t7 t9 t15 (Nat.mul 1680 m)
  | d + 1, m =>
    cond (Nat.blt hi (Nat.add (Nat.mul 1680 m) 17)) true
      (cond (checkTree1680 A6 S6 t1 t7 t9 t15 hi d m)
        (checkTree1680 A6 S6 t1 t7 t9 t15 hi d (Nat.add m (Nat.shiftLeft 1 d)))
        false)

/-- Target `(t1, t7, t9, t15)` for `(p_6 - 1) % 48` determined by `S6 % 16 ∈ {1, 3, 9, 11}`. -/
def targetsForS6 (S6 : Nat) : Nat × Nat × Nat × Nat :=
  match Nat.mod S6 16 with
  | 1  => (46, 40, 22, 16)
  | 3  => (40, 22, 16, 46)
  | 9  => (22, 16, 46, 40)
  | 11 => (16, 46, 40, 22)
  | _  => (0, 0, 0, 0)

/-- Leaf check type for `Div15Mixed`, instantiating polymorphic `RefutationTree`. -/
inductive Div15MixedCheck where
  | omegaCeiling (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem : Nat) : Div15MixedCheck
  | cofactorPowDvd (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem idx : Nat) : Div15MixedCheck
  deriving Repr, BEq

/-- Polymorphic `RefutationTree` instantiation for `Div15Mixed`. -/
abbrev Div15MixedTree := UALBF.Kernel.RefutationTree Div15MixedCheck

/-- Pure-Init reflective dispatcher for `Div15MixedCheck` leaves. -/
def checkDiv15Mixed : Div15MixedCheck → Bool
  | .omegaCeiling es rem => UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries es rem
  | .cofactorPowDvd es rem idx => UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries es rem idx

end UALBF.QPN.Div15Mixed
