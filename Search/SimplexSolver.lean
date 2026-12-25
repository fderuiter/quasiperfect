import Quasiperfect.Kernel.CompressionCore

/-!
# Exact-Rational Farkas-Dual LP Solver (Non-TCB)

Implements a total, bounded-fuel exact-rational simplex solver with Bland's
anti-cycling rule and `QNum.norm` GCD normalization at every pivot.

Given a linear system `A x ≤ b` (`numVars` variables, `m` constraints), the
solver minimizes `bᵀ y` over the compact polytope:
  `-Aᵀ y + s = 0`,  `∑_{i=0}^{m-1} y_i + t = 1`,  `y ≥ 0, s ≥ 0, t ≥ 0`.

Starting from the canonical feasible basis `(s_0, ..., s_{n-1}, t)` (`y = 0, s = 0, t = 1`),
Bland's rule guarantees finite termination without cycling. Any solution with
optimal objective `bᵀ y < 0` yields a valid nonnegative Farkas dual witness `y`
satisfying `Aᵀ y ≥ 0` and `bᵀ y < 0`, which is self-checked via `checkFarkasCert`
and `checkQPNFarkasCert`.

This module sits strictly outside the Trusted Computing Base (`Search/`): only
the emitted `QNum` multipliers enter the Lean kernel via `checkQPNFarkasCert`.
-/

namespace Search.SimplexSolver

open UALBF.Certificate.FarkasLP

/-! ### Part 1: Exact `QNum` Comparison & Division -/

def qIsZero (q : QNum) : Bool :=
  q.num == 0

def qIsPos (q : QNum) : Bool :=
  q.valid && decide (0 < q.num)

def qLt (a b : QNum) : Bool :=
  decide (a.num * Int.ofNat b.den < b.num * Int.ofNat a.den)

def qEq (a b : QNum) : Bool :=
  decide (a.num * Int.ofNat b.den = b.num * Int.ofNat a.den)

def qDiv (a b : QNum) : QNum :=
  if b.num == 0 then
    QNum.zero
  else if 0 < b.num then
    QNum.norm (a.num * Int.ofNat b.den) (Nat.mul a.den b.num.natAbs)
  else
    QNum.norm (-(a.num * Int.ofNat b.den)) (Nat.mul a.den b.num.natAbs)

/-! ### Part 2: Exact-Rational Simplex Tableau with Bland's Rule -/

/-- State of an exact-rational simplex tableau.
    `rows` has `numRows + 1` rows (`0..numRows-1` constraints, `numRows` objective row),
    each of length `totalVars + 1` (last column is RHS). -/
structure Tableau where
  numVars : Nat
  numConstraints : Nat
  totalVars : Nat
  rows : Array (Array QNum)
  basis : Array Nat
  deriving Repr, Inhabited

/-- Initialize the canonical feasible dual tableau for `A x ≤ b` (`n` vars, `m` constraints):
    - Rows `0..n-1`: `s_j - ∑_i a_{i,j} y_i = 0` (basic var `m + j`, RHS `0`)
    - Row `n`:       `t + ∑_i y_i = 1`           (basic var `m + n`, RHS `1`)
    - Row `n + 1`:   reduced costs `b_i` on `y_i`, `0` elsewhere, objective RHS `0`. -/
def initDualTableau (numVars : Nat) (constraints : List LinearConstraint) : Tableau := Id.run do
  let m := constraints.length
  let n := numVars
  let totalVars := m + n + 1
  let csArr := constraints.toArray
  let mut tab : Array (Array QNum) := Array.replicate (n + 2) (Array.replicate (totalVars + 1) QNum.zero)
  for j in [:n] do
    let mut row := Array.replicate (totalVars + 1) QNum.zero
    for i in [:m] do
      let c := csArr[i]!
      let aij := coeffAt c.coeffs j
      row := row.set! i (QNum.neg aij)
    row := row.set! (m + j) QNum.one
    tab := tab.set! j row
  let mut normRow := Array.replicate (totalVars + 1) QNum.zero
  for i in [:m] do
    normRow := normRow.set! i QNum.one
  normRow := normRow.set! (m + n) QNum.one
  normRow := normRow.set! totalVars QNum.one
  tab := tab.set! n normRow
  let mut objRow := Array.replicate (totalVars + 1) QNum.zero
  for i in [:m] do
    let c := csArr[i]!
    objRow := objRow.set! i c.rhs
  tab := tab.set! (n + 1) objRow
  let mut basis : Array Nat := Array.mkEmpty (n + 1)
  for j in [:n] do
    basis := basis.push (m + j)
  basis := basis.push (m + n)
  return {
    numVars := n
    numConstraints := m
    totalVars := totalVars
    rows := tab
    basis := basis
  }

/-- Bland's entering variable rule: smallest column index `< totalVars` with reduced cost `< 0`. -/
def selectEntering (tab : Tableau) : Option Nat := Id.run do
  let objRow := tab.rows[tab.numVars + 1]!
  for col in [:tab.totalVars] do
    if (objRow[col]!).isNeg then
      return some col
  return none

/-- Bland's leaving variable rule: minimum ratio `rhs_r / a_{r, enter}` over `a_{r, enter} > 0`,
    breaking ties by smallest basic variable index `basis[r]`. -/
def selectLeaving (tab : Tableau) (enter : Nat) : Option Nat := Id.run do
  let numConRows := tab.numVars + 1
  let rhsCol := tab.totalVars
  let mut bestRow : Option Nat := none
  let mut bestRatio : QNum := QNum.zero
  let mut bestBasisVar : Nat := 0
  for r in [:numConRows] do
    let row := tab.rows[r]!
    let a := row[enter]!
    if qIsPos a then
      let ratio := qDiv (row[rhsCol]!) a
      let bvar := tab.basis[r]!
      match bestRow with
      | none =>
        bestRow := some r
        bestRatio := ratio
        bestBasisVar := bvar
      | some _ =>
        if qLt ratio bestRatio || (qEq ratio bestRatio && bvar < bestBasisVar) then
          bestRow := some r
          bestRatio := ratio
          bestBasisVar := bvar
  return bestRow

/-- Perform a single exact-rational pivot on `(leave, enter)` with GCD normalization. -/
def pivot (tab : Tableau) (leave enter : Nat) : Tableau := Id.run do
  let numAllRows := tab.numVars + 2
  let numCols := tab.totalVars + 1
  let pivRowOld := tab.rows[leave]!
  let pivElem := pivRowOld[enter]!
  let mut pivRow := Array.mkEmpty numCols
  for c in [:numCols] do
    pivRow := pivRow.push (qDiv (pivRowOld[c]!) pivElem)
  let mut newRows := tab.rows.set! leave pivRow
  for r in [:numAllRows] do
    if r != leave then
      let oldRow := newRows[r]!
      let factor := oldRow[enter]!
      if !qIsZero factor then
        let mut updated := Array.mkEmpty numCols
        for c in [:numCols] do
          let v := QNum.sub (oldRow[c]!) (QNum.mul factor (pivRow[c]!))
          updated := updated.push v
        newRows := newRows.set! r updated
  let newBasis := tab.basis.set! leave enter
  return { tab with rows := newRows, basis := newBasis }

/-- Total bounded-fuel simplex loop (zero `partial`). Returns `(finalTableau, pivotCount)`. -/
def simplexLoop : Nat → Tableau → Nat → (Tableau × Nat)
  | 0, tab, iters => (tab, iters)
  | fuel + 1, tab, iters =>
    match selectEntering tab with
    | none => (tab, iters)
    | some enter =>
      match selectLeaving tab enter with
      | none => (tab, iters)
      | some leave =>
        simplexLoop fuel (pivot tab leave enter) (iters + 1)

/-- Extract the `m` dual multipliers `y_0, ..., y_{m-1}` from the final basis. -/
def extractMultipliers (tab : Tableau) : List QNum := Id.run do
  let m := tab.numConstraints
  let rhsCol := tab.totalVars
  let mut y := Array.replicate m QNum.zero
  for r in [:tab.numVars + 1] do
    let bvar := tab.basis[r]!
    if bvar < m then
      y := y.set! bvar ((tab.rows[r]!)[rhsCol]!)
  return y.toList

/-- Solve for nonnegative `QNum` Farkas dual multipliers for a raw linear system `A x ≤ b`
    and self-verify the result with `checkFarkasCert`. -/
def solveFarkasDual (numVars : Nat) (constraints : List LinearConstraint)
    (maxIters : Nat := 2000) : Option (FarkasCert × Nat) :=
  let initTab := initDualTableau numVars constraints
  let (finalTab, iters) := simplexLoop maxIters initTab 0
  let mults := extractMultipliers finalTab
  let cert : FarkasCert := {
    numVars := numVars
    constraints := constraints
    multipliers := mults
  }
  if checkFarkasCert cert then some (cert, iters) else none

/-- Solve for nonnegative `QNum` Farkas dual multipliers for a typed `QPNLinearRow` system
    and self-verify the result with `checkQPNFarkasCert`. -/
def solveQPNFarkasDual (basis : List Nat) (rows : List QPNLinearRow)
    (maxIters : Nat := 2000) : Option (List QNum × Nat) :=
  let constraints := rows.map (QPNLinearRow.toLinearConstraint basis)
  match solveFarkasDual (basis.length + 1) constraints maxIters with
  | some (cert, iters) =>
    if checkQPNFarkasCert basis rows cert.multipliers then
      some (cert.multipliers, iters)
    else
      none
  | none => none

/-! ### Part 3: Lean 4 Certificate Definition Emitter -/

def renderQNumLean (q : QNum) : String :=
  s!"⟨{q.num}, {q.den}⟩"

def renderQPNRowLean : QPNLinearRow → String
  | .abundancy tailPrime => s!".abundancy {tailPrime}"
  | .cardinality k => s!".cardinality {k}"
  | .unitBound j => s!".unitBound {j}"
  | .pairExclusion a b => s!".pairExclusion {a} {b}"
  | .dischargingCut coeffs rhs =>
    let cs := ", ".intercalate (coeffs.map renderQNumLean)
    s!".dischargingCut [{cs}] {renderQNumLean rhs}"

/-- Emit ready-to-compile Lean 4 definitions for a solved `QPNLinearRow` certificate. -/
def renderLeanQPNFarkasDef (namePrefix : String) (basis : List Nat)
    (rows : List QPNLinearRow) (mults : List QNum) : String :=
  let basisStr := ", ".intercalate (basis.map toString)
  let rowsStr := ",\n    ".intercalate (rows.map renderQPNRowLean)
  let multsStr := ",\n    ".intercalate (mults.map renderQNumLean)
  s!"def {namePrefix}Basis : List Nat := [{basisStr}]\n\n" ++
  s!"def {namePrefix}Rows : List QPNLinearRow :=\n  [ {rowsStr} ]\n\n" ++
  s!"def {namePrefix}Mults : List QNum :=\n  [ {multsStr} ]\n\n" ++
  s!"theorem {namePrefix}_cert_valid :\n" ++
  s!"    checkQPNFarkasCert {namePrefix}Basis {namePrefix}Rows {namePrefix}Mults = true := by\n" ++
  s!"  decide\n"

end Search.SimplexSolver
