import NumberTheory.FarkasLP.Core
import Quasiperfect.Kernel.LRATCore

/-!
# Zero-Mathlib Farkas-Dual LP & LRAT Proof-Compression Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Int`/`Bool`/`List`/`Option`) inductive
types and executable checkers shared between:
- `Quasiperfect/Kernel/FarkasLP.lean` (soundness proofs over `ℝ` and QPNs)
- `Quasiperfect/Kernel/LRATBridge.lean` (soundness proofs for RUP/LRAT and QPNs)
- `Search/CertEmitter.lean` (`lake exe cert-emitter` native witness emitter)

Re-exports the general exact-rational `QNum` and Farkas-dual LP core from Layer 1
(`NumberTheory.FarkasLP.Core`), keeping QPN-specific row builders, `QPNLinearRow`,
and certificate constants in Layer 2.

Keeping this core strictly zero-Mathlib and zero-`Lean.Data.Json` guarantees fast
kernel `decide` reduction and instant native executable linking.
-/

namespace UALBF.Certificate.FarkasLP

export NumberTheory.FarkasLP (QNum LinearConstraint FarkasCert coeffAt dualCol dualRhs
  allValidQ allNonnegQ allValidConstraints checkDualColsAux checkFarkasCert)

namespace QNum
export NumberTheory.FarkasLP.QNum (zero one negOne ofInt ofNat valid norm add mul neg sub
  isNonneg isNeg logEulerUpper logTwoLower logEulerUpperPade)
end QNum

/-- Build a standard QPN Farkas LP system for a prime basis `basis`, tail lower-bound prime
    `tailPrime`, and omega cap `k` (`ω(N) ≤ k`). -/
def buildBaseConstraints (basis : List Nat) (tailPrime k : Nat) : List LinearConstraint :=
  let m := basis.length
  let abundCoeffs := (basis.map (fun p => QNum.neg (QNum.logEulerUpperPade p))) ++
    [QNum.neg (QNum.logEulerUpperPade tailPrime)]
  let abundRow : LinearConstraint := ⟨abundCoeffs, QNum.neg QNum.logTwoLower⟩
  let cardRow : LinearConstraint := ⟨List.replicate (m + 1) QNum.one, QNum.ofNat k⟩
  let unitRows : List LinearConstraint :=
    (List.range m).map fun j =>
      ⟨(List.replicate j QNum.zero) ++ [QNum.one], QNum.one⟩
  abundRow :: cardRow :: unitRows

/-- Build an analytical Farkas dual multiplier vector for `buildBaseConstraints basis tailPrime k`. -/
def buildBaseMultipliers (basis : List Nat) (tailPrime : Nat) : List QNum :=
  let wTail := QNum.logEulerUpperPade tailPrime
  let unitMults := basis.map fun p =>
    let diff := QNum.sub (QNum.logEulerUpperPade p) wTail
    cond diff.isNonneg diff QNum.zero
  QNum.one :: wTail :: unitMults

/-- Construct a complete `FarkasCert` refuting `ω(N) ≤ k` for primes outside `basis`
    bounded below by `tailPrime`. -/
def buildOmegaFarkasCert (basis : List Nat) (tailPrime k : Nat) : FarkasCert :=
  { numVars := basis.length + 1
    constraints := buildBaseConstraints basis tailPrime k
    multipliers := buildBaseMultipliers basis tailPrime }

/-! ### Part 2b: Extensible Typed `QPNLinearRow` System & Verifier -/

/-- Extensible typed linear inequality rows over the QPN prime-indicator vector
    `x = (x_0, ..., x_{m-1}, x_tail)` for a prime basis `basis` of length `m`. -/
inductive QPNLinearRow where
  /-- Logarithmic abundancy row:
      `-∑_{j < m} logEulerUpperPade(basis[j]) * x_j - logEulerUpperPade(tailPrime) * x_tail ≤ -logTwoLower`. -/
  | abundancy (tailPrime : Nat)
  /-- Cardinality upper bound: `∑_{j ≤ m} x_j ≤ k` (i.e. `ω(N) ≤ k`). -/
  | cardinality (k : Nat)
  /-- Unit indicator upper bound: `x_j ≤ 1`. -/
  | unitBound (j : Nat)
  /-- Cyclotomic / pairwise prime exclusion: `x_a + x_b ≤ 1`. -/
  | pairExclusion (a b : Nat)
  /-- General Pace Nielsen discharging cut: `∑_j coeffs[j] * x_j ≤ rhs`. -/
  | dischargingCut (coeffs : List QNum) (rhs : QNum)
  deriving Repr, BEq, Inhabited

/-- Lower a typed `QPNLinearRow` into a raw `LinearConstraint` over `basis.length + 1` variables. -/
def QPNLinearRow.toLinearConstraint (basis : List Nat) : QPNLinearRow → LinearConstraint
  | .abundancy tailPrime =>
    let coeffs := (basis.map (fun p => QNum.neg (QNum.logEulerUpperPade p))) ++
      [QNum.neg (QNum.logEulerUpperPade tailPrime)]
    ⟨coeffs, QNum.neg QNum.logTwoLower⟩
  | .cardinality k =>
    ⟨List.replicate (basis.length + 1) QNum.one, QNum.ofNat k⟩
  | .unitBound j =>
    ⟨(List.replicate j QNum.zero) ++ [QNum.one], QNum.one⟩
  | .pairExclusion a b =>
    let numVars := basis.length + 1
    let coeffs := (List.range numVars).map fun j =>
      if j == a || j == b then QNum.one else QNum.zero
    ⟨coeffs, QNum.one⟩
  | .dischargingCut coeffs rhs =>
    ⟨coeffs, rhs⟩

/-- Lower a typed `QPNLinearRow` system and dual multipliers into a `FarkasCert`. -/
def lowerQPNFarkasCert (basis : List Nat) (rows : List QPNLinearRow)
    (multipliers : List QNum) : FarkasCert :=
  { numVars := basis.length + 1
    constraints := rows.map (QPNLinearRow.toLinearConstraint basis)
    multipliers := multipliers }

/-- Pure-kernel checker for typed QPN Farkas-dual LP certificates. -/
def checkQPNFarkasCert (basis : List Nat) (rows : List QPNLinearRow)
    (multipliers : List QNum) : Bool :=
  checkFarkasCert (lowerQPNFarkasCert basis rows multipliers)

/-- Sum of positive prefix coefficients `∑_{j < m} max(0, coeffs[j])` in exact rational arithmetic. -/
def sumPosPrefixCoeffs (coeffs : List QNum) : Nat → QNum
  | 0 => QNum.zero
  | m + 1 =>
    let prev := sumPosPrefixCoeffs coeffs m
    let c := coeffAt coeffs m
    if c.isNonneg then QNum.add prev c else prev

/-- Pure-kernel reflective checker for `.dischargingCut coeffs rhs` over `qpnIndicator`:
    verifies `coeffs.length ≤ basis.length + 1`, all coefficients and `rhs` are valid rationals,
    the tail coefficient satisfies `c_tail ≤ 0`, and `∑_{j < m} max(0, c_j) ≤ rhs`. -/
def checkDischargingCut (basis : List Nat) (coeffs : List QNum) (rhs : QNum) : Bool :=
  decide (coeffs.length ≤ basis.length + 1) &&
  allValidQ coeffs &&
  rhs.valid &&
  (QNum.neg (coeffAt coeffs basis.length)).isNonneg &&
  (QNum.sub rhs (sumPosPrefixCoeffs coeffs basis.length)).isNonneg

/-- Build the standard typed QPN rows (abundancy, cardinality, unit bounds) for `(basis, tailPrime, k)`. -/
def buildOmegaQPNRows (basis : List Nat) (tailPrime k : Nat) : List QPNLinearRow :=
  .abundancy tailPrime :: .cardinality k :: (List.range basis.length).map QPNLinearRow.unitBound

/-- Build typed QPN rows with an additional pairwise cyclotomic exclusion `x_a + x_b ≤ 1`. -/
def buildPairExclQPNRows (basis : List Nat) (tailPrime k a b : Nat) : List QPNLinearRow :=
  buildOmegaQPNRows basis tailPrime k ++ [.pairExclusion a b]

/-- Analytical dual multipliers for `buildPairExclQPNRows basis tailPrime k a b`
    when `basis[a] < basis[b] < tailPrime`. -/
def buildPairExclMultipliers (basis : List Nat) (tailPrime a b : Nat) : List QNum :=
  let wTail := QNum.logEulerUpperPade tailPrime
  let wa := QNum.logEulerUpperPade (basis.getD a 2)
  let wb := QNum.logEulerUpperPade (basis.getD b 2)
  let yPair :=
    let d := QNum.sub wb wTail
    cond d.isNonneg d QNum.zero
  let adjUnitMults := (List.range basis.length).map fun j =>
    if j == a then
      let d := QNum.sub wa wb
      cond d.isNonneg d QNum.zero
    else if j == b then
      QNum.zero
    else
      let d := QNum.sub (QNum.logEulerUpperPade (basis.getD j 2)) wTail
      cond d.isNonneg d QNum.zero
  QNum.one :: wTail :: (adjUnitMults ++ [yPair])

/-- Prime basis for coprime-to-15 (`3 ∤ N`, `5 ∤ N`) refuting `ω(N) ≤ 8` in one LP step. -/
def coprime15Basis : List Nat := [7, 11, 13, 17, 19, 23, 29, 31]

/-- Pure-kernel Farkas certificate refuting `3 ∤ N ∧ 5 ∤ N ∧ ω(N) ≤ 8`. -/
def coprime15Omega9Cert : FarkasCert :=
  buildOmegaFarkasCert coprime15Basis 37 8

/-- Prime basis for coprime-to-3 and coprime-to-7 (`3 ∤ N`, `7 ∤ N`) refuting `ω(N) ≤ 8`. -/
def coprime21Basis : List Nat := [5, 11, 13, 17, 19, 23, 29, 31]

/-- Pure-kernel Farkas certificate refuting `3 ∤ N ∧ 7 ∤ N ∧ ω(N) ≤ 8`. -/
def coprime21Omega9Cert : FarkasCert :=
  buildOmegaFarkasCert coprime21Basis 37 8

/-- Prime basis for `3 ∣ N` with `{5, 7, 11, 13}` excluded, refuting `ω(N) ≤ 7` and `ω(N) ≤ 8`. -/
def div3TailBasis : List Nat := [3, 17, 19, 23, 29, 31, 37]

/-- Pure-kernel Farkas certificate refuting `5, 7, 11, 13 ∤ N` and `ω(N) ≤ 7`. -/
def div3Omega8Cert : FarkasCert :=
  buildOmegaFarkasCert div3TailBasis 41 7

/-- Typed QPN rows for the tight `3 ∣ N`, `{5, 7, 11, 13} ∤ N`, `ω(N) ≤ 8` regime (`ω(N) ≥ 9`). -/
def div3TailOmega9Rows : List QPNLinearRow :=
  buildOmegaQPNRows div3TailBasis 41 8

/-- Analytical dual multipliers for `div3TailOmega9Rows`. -/
def div3TailOmega9Mults : List QNum :=
  buildBaseMultipliers div3TailBasis 41

/-- Prime basis for coprime-to-3 with `{5, 7}` pairwise exclusion refuting `ω(N) ≤ 8`. -/
def coprime3PairExclBasis : List Nat := [5, 7, 11, 13, 17, 19, 23, 29]

/-- Typed QPN rows for coprime-to-3 with pair exclusion `x_5 + x_7 ≤ 1` refuting `ω(N) ≤ 8`. -/
def coprime3PairExclOmega9Rows : List QPNLinearRow :=
  buildPairExclQPNRows coprime3PairExclBasis 31 8 0 1

/-- Analytical dual multipliers for `coprime3PairExclOmega9Rows`. -/
def coprime3PairExclOmega9Mults : List QNum :=
  buildPairExclMultipliers coprime3PairExclBasis 31 0 1

end UALBF.Certificate.FarkasLP
