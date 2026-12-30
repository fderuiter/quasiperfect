/-!
# Zero-Mathlib Rational Arithmetic (`QNum`) & Farkas-Dual LP Core (Layer 1)

Contains ONLY pure Lean 4 `Init` (`Nat`/`Int`/`Bool`/`List`/`Option`) inductive
types and executable checkers with ZERO Mathlib imports and ZERO `Lean.Data.Json`
imports, guaranteeing fast pure-kernel `decide` / `rfl` reduction and instant
native executable linking.

Strictly Layer 1: completely general linear programming over exact rationals with
zero domain-specific assumptions.
-/

namespace NumberTheory.FarkasLP

/-! ### Part 1: Pure-Kernel Rational Representation (`QNum`) -/

/-- Exact rational number `num / den` (`den > 0` when valid) for pure-kernel verification. -/
structure QNum where
  num : Int
  den : Nat
  deriving Repr, BEq, Inhabited

namespace QNum

def zero : QNum := ⟨0, 1⟩
def one : QNum := ⟨1, 1⟩
def negOne : QNum := ⟨-1, 1⟩

def ofInt (n : Int) : QNum := ⟨n, 1⟩
def ofNat (n : Nat) : QNum := ⟨Int.ofNat n, 1⟩

def valid (q : QNum) : Bool :=
  Nat.blt 0 q.den

def norm (n : Int) (d : Nat) : QNum :=
  let g := Nat.gcd n.natAbs d
  cond (Nat.beq g 0) zero ⟨n / Int.ofNat g, Nat.div d g⟩

def add (a b : QNum) : QNum :=
  norm (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) (Nat.mul a.den b.den)

def mul (a b : QNum) : QNum :=
  norm (a.num * b.num) (Nat.mul a.den b.den)

def neg (a : QNum) : QNum :=
  ⟨-a.num, a.den⟩

def sub (a b : QNum) : QNum :=
  add a (neg b)

def isNonneg (q : QNum) : Bool :=
  q.valid && decide (0 ≤ q.num)

def isNeg (q : QNum) : Bool :=
  q.valid && decide (q.num < 0)

/-- Cubic rational upper bound on `log(p / (p - 1))`:
    `1/(p-1) - 1/(2(p-1)^2) + 1/(3(p-1)^3) = (6(p-1)^2 - 3(p-1) + 2) / (6(p-1)^3)`. -/
def logEulerUpper (p : Nat) : QNum :=
  let m := p - 1
  let num : Int := Int.ofNat ((6 * (m * m) - 3 * m) + 2)
  let den : Nat := 6 * (m * (m * m))
  norm num den

/-- 9-digit rational lower bound on `Real.log 2`, justified by Mathlib `Real.log_two_gt_d9`. -/
def logTwoLower : QNum := ⟨693147180, 1000000000⟩

/-- Tight Padé-series rational upper bound on `log(p / (p - 1))` for `p ≥ 2`.
    Setting `m = 2p - 1` and `u = 1 / m`, `p / (p - 1) = (1 + u) / (1 - u)` and
    `log((1 + u) / (1 - u)) ≤ 2 * (u + u^3 / 3 + u^5 / (5 * (1 - u^2)))
                             = 2 * (15 * m^4 - 10 * m^2 - 2) / (15 * m^3 * (m^2 - 1))`. -/
def logEulerUpperPade (p : Nat) : QNum :=
  if p < 2 then zero
  else
    let m := 2 * p - 1
    let m2 := m * m
    let m3 := m2 * m
    let m4 := m2 * m2
    let num : Int := Int.ofNat (2 * (15 * m4 - 10 * m2 - 2))
    let den : Nat := 15 * m3 * (m2 - 1)
    norm num den

end QNum

/-! ### Part 2: Linear Constraints & Farkas-Dual Certificate Checker -/

/-- A linear inequality `∑_j coeffs[j] * x_j ≤ rhs`. -/
structure LinearConstraint where
  coeffs : List QNum
  rhs : QNum
  deriving Repr, BEq, Inhabited

/-- A Farkas-dual LP refutation certificate for a system `A x ≤ b`, `x ≥ 0`. -/
structure FarkasCert where
  numVars : Nat
  constraints : List LinearConstraint
  multipliers : List QNum
  deriving Repr, BEq, Inhabited

/-- Lookup coefficient `j` in a constraint (defaulting to `0` past the list end). -/
def coeffAt (cs : List QNum) (j : Nat) : QNum :=
  match cs[j]? with
  | some q => q
  | none => QNum.zero

/-- Compute the dual combination `∑_i y_i * a_{i,j}` for variable column `j`. -/
def dualCol (constraints : List LinearConstraint) (multipliers : List QNum) (j : Nat) : QNum :=
  match constraints, multipliers with
  | c :: cs, y :: ys => QNum.add (QNum.mul y (coeffAt c.coeffs j)) (dualCol cs ys j)
  | _, _ => QNum.zero

/-- Compute the dual right-hand side `∑_i y_i * b_i`. -/
def dualRhs (constraints : List LinearConstraint) (multipliers : List QNum) : QNum :=
  match constraints, multipliers with
  | c :: cs, y :: ys => QNum.add (QNum.mul y c.rhs) (dualRhs cs ys)
  | _, _ => QNum.zero

/-- Check that every `QNum` in a list is valid (`den > 0`). -/
def allValidQ : List QNum → Bool
  | [] => true
  | q :: qs => q.valid && allValidQ qs

/-- Check that every multiplier is valid and nonnegative (`y_i ≥ 0`). -/
def allNonnegQ : List QNum → Bool
  | [] => true
  | q :: qs => q.isNonneg && allNonnegQ qs

/-- Check that every constraint has valid coefficients, valid RHS, and length `≤ numVars`. -/
def allValidConstraints (numVars : Nat) : List LinearConstraint → Bool
  | [] => true
  | c :: cs =>
    Nat.ble c.coeffs.length numVars && allValidQ c.coeffs && c.rhs.valid &&
      allValidConstraints numVars cs

/-- Check that `dualCol constraints multipliers j ≥ 0` for all `j < n`. -/
def checkDualColsAux (constraints : List LinearConstraint) (multipliers : List QNum) : Nat → Bool
  | 0 => true
  | j + 1 => (dualCol constraints multipliers j).isNonneg &&
      checkDualColsAux constraints multipliers j

/-- Pure-kernel Farkas-dual refutation checker.
    Returns `true` iff `multipliers ≥ 0`, `yᵀ A ≥ 0` on all `numVars` columns,
    and `yᵀ b < 0`. -/
def checkFarkasCert (cert : FarkasCert) : Bool :=
  Nat.beq cert.constraints.length cert.multipliers.length &&
  allValidConstraints cert.numVars cert.constraints &&
  allNonnegQ cert.multipliers &&
  checkDualColsAux cert.constraints cert.multipliers cert.numVars &&
  (dualRhs cert.constraints cert.multipliers).isNeg

end NumberTheory.FarkasLP
