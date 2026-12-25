/-!
# Zero-Mathlib Farkas-Dual LP & LRAT Proof-Compression Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Int`/`Bool`/`List`/`Option`) inductive
types and executable checkers shared between:
- `Quasiperfect/Kernel/FarkasLP.lean` (soundness proofs over `ℝ` and QPNs)
- `Quasiperfect/Kernel/LRATBridge.lean` (soundness proofs for RUP/LRAT and QPNs)
- `Search/CertEmitter.lean` (`lake exe cert-emitter` native witness emitter)

Keeping this core strictly zero-Mathlib and zero-`Lean.Data.Json` guarantees fast
kernel `decide` reduction and instant native executable linking.
-/

namespace UALBF.Certificate.FarkasLP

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

namespace UALBF.Certificate.LRATBridge

/-! ### Part 3: Pure-Kernel CNF & LRAT Data Types -/

/-- A propositional literal: variable index `var` with polarity `pos`. -/
structure Lit where
  var : Nat
  pos : Bool
  deriving Repr, BEq, Inhabited

namespace Lit

def neg (l : Lit) : Lit :=
  ⟨l.var, !l.pos⟩

def eval (val : Nat → Bool) (l : Lit) : Bool :=
  cond l.pos (val l.var) (!(val l.var))

end Lit

/-- A disjunctive clause of literals. -/
abbrev Clause := List Lit

namespace Clause

def eval (val : Nat → Bool) : Clause → Bool
  | [] => false
  | l :: ls => l.eval val || eval val ls

end Clause

/-- An ID-indexed CNF clause database (matching LRAT clause IDs). -/
abbrev CNF := List (Nat × Clause)

namespace CNF

def eval (val : Nat → Bool) : CNF → Bool
  | [] => true
  | (_, c) :: cs => Clause.eval val c && eval val cs

end CNF

/-- An LRAT proof step: RUP clause addition with ordered hint IDs, or clause deletion. -/
inductive LRATStep where
  | addRUP (id : Nat) (clause : Clause) (hints : List Nat)
  | delClauses (ids : List Nat)
  deriving Repr, BEq, Inhabited

/-- A complete LRAT refutation proof. -/
abbrev LRATProof := List LRATStep

/-- Look up a clause by ID in the active database. -/
def lookupClause (db : CNF) (id : Nat) : Option Clause :=
  match db with
  | [] => none
  | (cid, c) :: rest => cond (Nat.beq cid id) (some c) (lookupClause rest id)

/-- Check membership of a literal in a partial assignment list. -/
def litIn (l : Lit) : List Lit → Bool
  | [] => false
  | x :: xs => cond (x == l) true (litIn l xs)

/-- Check membership of a clause ID in a deletion list. -/
def natIn (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => cond (Nat.beq y x) true (natIn x ys)

/-- Delete all clauses whose IDs appear in `ids`. -/
def deleteClauses (db : CNF) (ids : List Nat) : CNF :=
  db.filter fun entry => !(natIn entry.1 ids)

/-- Reduce a clause `c` under a list `pa` of literals assumed TRUE. -/
def reduceClause (pa : List Lit) : Clause → Option Clause
  | [] => some []
  | l :: ls =>
    cond (litIn l pa) none
      (match reduceClause pa ls with
       | none => none
       | some rem => cond (litIn l.neg pa) (some rem) (some (l :: rem)))

/-- Verify a RUP hint chain `hints` starting from partial assignment `pa`. -/
def checkRUPAux (db : CNF) (pa : List Lit) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match lookupClause db hid with
    | none => false
    | some c =>
      match reduceClause pa c with
      | none => false
      | some [] => true
      | some [u] => checkRUPAux db (u :: pa) rest
      | some _ => false

/-- Check whether `clause` is a Reverse Unit Propagation (RUP) consequence of `db`. -/
def checkRUP (db : CNF) (clause : Clause) (hints : List Nat) : Bool :=
  checkRUPAux db (clause.map Lit.neg) hints

/-- Pure-kernel LRAT refutation checker. -/
def checkLRAT (db : CNF) : LRATProof → Bool
  | [] => false
  | .addRUP id clause hints :: rest =>
    cond (checkRUP db clause hints)
      (cond clause.isEmpty true (checkLRAT ((id, clause) :: db) rest))
      false
  | .delClauses ids :: rest =>
    checkLRAT (deleteClauses db ids) rest

/-- Atomic QPN predicates encoded as SAT variables in coupled modular + LTE + mod-8 instances. -/
inductive QPNAtom where
  | primeDiv (p : Nat)
  | exactVal (p e : Nat)
  | valGe (p k : Nat)
  | sigmaMod (m r : Nat)
  | nMod (m r : Nat)
  deriving Repr, BEq, Inhabited

/-- Atom table for the coupled modular + LTE + mod-8 + cyclotomic SAT instance. -/
def coupledDemoAtoms : List QPNAtom :=
  [ .primeDiv 3,
    .primeDiv 11,
    .exactVal 3 2,
    .exactVal 5 1,
    .exactVal 7 1,
    .sigmaMod 1296 163 ]

/-- Coupled CNF database encoding modular + LTE + mod-8 + cyclotomic constraints. -/
def coupledDemoCNF : CNF :=
  [ (1, [⟨0, true⟩]),
    (2, [⟨1, true⟩]),
    (3, [⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩]),
    (4, [⟨2, false⟩, ⟨1, false⟩]),
    (5, [⟨3, false⟩]),
    (6, [⟨0, false⟩, ⟨4, false⟩]),
    (7, [⟨0, false⟩, ⟨5, true⟩]) ]

/-- 3-step pure-kernel LRAT proof refuting `coupledDemoCNF`. -/
def coupledDemoProof : LRATProof :=
  [ .addRUP 8 [⟨2, false⟩] [2, 4],
    .addRUP 9 [⟨4, false⟩] [1, 6],
    .addRUP 10 [] [8, 5, 9, 3] ]

end UALBF.Certificate.LRATBridge
