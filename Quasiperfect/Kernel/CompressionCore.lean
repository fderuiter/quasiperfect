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
  let abundCoeffs := (basis.map (fun p => QNum.neg (QNum.logEulerUpper p))) ++
    [QNum.neg (QNum.logEulerUpper tailPrime)]
  let abundRow : LinearConstraint := ⟨abundCoeffs, ⟨-693, 1000⟩⟩
  let cardRow : LinearConstraint := ⟨List.replicate (m + 1) QNum.one, QNum.ofNat k⟩
  let unitRows : List LinearConstraint :=
    (List.range m).map fun j =>
      ⟨(List.replicate j QNum.zero) ++ [QNum.one], QNum.one⟩
  abundRow :: cardRow :: unitRows

/-- Build an analytical Farkas dual multiplier vector for `buildBaseConstraints basis tailPrime k`. -/
def buildBaseMultipliers (basis : List Nat) (tailPrime : Nat) : List QNum :=
  let wTail := QNum.logEulerUpper tailPrime
  let unitMults := basis.map fun p =>
    let diff := QNum.sub (QNum.logEulerUpper p) wTail
    cond diff.isNonneg diff QNum.zero
  QNum.one :: wTail :: unitMults

/-- Construct a complete `FarkasCert` refuting `ω(N) ≤ k` for primes outside `basis`
    bounded below by `tailPrime`. -/
def buildOmegaFarkasCert (basis : List Nat) (tailPrime k : Nat) : FarkasCert :=
  { numVars := basis.length + 1
    constraints := buildBaseConstraints basis tailPrime k
    multipliers := buildBaseMultipliers basis tailPrime }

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

/-- Prime basis for `3 ∣ N` with `{5, 7, 11, 13}` excluded, refuting `ω(N) ≤ 7` (`ω(N) ≥ 8`). -/
def div3TailBasis : List Nat := [3, 17, 19, 23, 29, 31, 37]

/-- Pure-kernel Farkas certificate refuting `5, 7, 11, 13 ∤ N` and `ω(N) ≤ 7`. -/
def div3Omega8Cert : FarkasCert :=
  buildOmegaFarkasCert div3TailBasis 41 7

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
