import Quasiperfect.Kernel.CompressionCore

/-!
# Dynamic Native Lean 4 SAT/LRAT Refutation Synthesizer (Non-TCB)

Implements a total, bounded-fuel DPLL/RUP-based SAT solver and LRAT proof
synthesizer targeting the exact zero-Mathlib kernel types (`Lit`, `Clause`,
`CNF`, `LRATStep`, `LRATProof`, `checkRUP`, `checkLRAT`) from
`Quasiperfect/Kernel/CompressionCore.lean`.

Algorithm:
1. **Unit Propagation with Reason Tracking (`propagate`)**: starting from an
   assumption assignment `pa = C.map Lit.neg`, repeatedly scans `db` for unit
   or falsified clauses, recording the exact ordered clause-ID hint chain
   required by `checkRUPAux`.
2. **DPLL-to-LRAT Clause Derivation (`deriveClause`)**:
   - If unit propagation from `C.map Lit.neg` reaches a conflict with hint chain
     `hints`, emit `.addRUP nextId C hints` (guaranteed to satisfy `checkRUP`).
   - Otherwise pick the smallest unassigned variable `v` appearing in `db`:
     first recursively derive `⟨v, false⟩ :: C` into `db₁`, then recursively
     derive `C` from `db₁` (where `⟨v, false⟩ :: C` now immediately propagates
     `⟨v, false⟩`, strictly reducing the number of unassigned variables).
3. **Self-Verification (`solveLRAT`)**: verifies the synthesized proof in memory
   against `UALBF.Certificate.LRATBridge.checkLRAT db proof` before returning.

This module sits strictly outside the Trusted Computing Base (`Search/`), uses
zero `partial` / `unsafe` / `sorry` / `native_decide`, and imports zero Mathlib.
-/

namespace Search.LratSolver

open UALBF.Certificate.LRATBridge

/-! ### Part 1: Unit Propagation with Ordered LRAT Hint Recording -/

/-- Find the next unit or conflicting clause in `db` under partial assignment `pa`.
    Returns `some (cid, [])` on conflict, `some (cid, [u])` on unit propagation,
    or `none` if no clause is currently unit or falsified. -/
def findUnitOrConflict (pa : List Lit) : CNF → Option (Nat × Clause)
  | [] => none
  | (cid, c) :: rest =>
    match reduceClause pa c with
    | some [] => some (cid, [])
    | some [u] => some (cid, [u])
    | _ => findUnitOrConflict pa rest

/-- Result of bounded-fuel unit propagation. -/
inductive PropResult where
  /-- Conflict reached with ordered LRAT hint IDs `hints`. -/
  | conflict (hints : List Nat)
  /-- Fixed point reached with extended partial assignment `pa`. -/
  | saturated (pa : List Lit)
  deriving Repr, BEq

/-- Total bounded-fuel unit propagation tracking exact ordered LRAT hint IDs. -/
def propagateAux (db : CNF) : Nat → List Lit → List Nat → PropResult
  | 0, pa, _ => .saturated pa
  | fuel + 1, pa, revHints =>
    match findUnitOrConflict pa db with
    | none => .saturated pa
    | some (cid, []) => .conflict (cid :: revHints).reverse
    | some (cid, [u]) => propagateAux db fuel (u :: pa) (cid :: revHints)
    | some _ => .saturated pa

/-- Run unit propagation on `db` starting from `pa`. -/
def propagate (db : CNF) (pa : List Lit) (fuel : Nat := 512) : PropResult :=
  propagateAux db fuel pa []

/-! ### Part 2: Variable Selection & Clause Helpers -/

/-- Check whether variable `v` is already assigned (positively or negatively) in `pa`. -/
def varAssigned (v : Nat) : List Lit → Bool
  | [] => false
  | l :: ls => cond (Nat.beq l.var v) true (varAssigned v ls)

/-- Pick the first unassigned variable occurring in an unsatisfied clause of `db`. -/
def pickUnassignedVar (pa : List Lit) : CNF → Option Nat
  | [] => none
  | (_, c) :: rest =>
    match reduceClause pa c with
    | none => pickUnassignedVar pa rest
    | some [] => none
    | some (l :: _) =>
      if varAssigned l.var pa then pickUnassignedVar pa rest else some l.var

/-- Maximum clause ID present in `db` (returns `0` for empty CNF). -/
def maxClauseId : CNF → Nat
  | [] => 0
  | (cid, _) :: rest => Nat.max cid (maxClauseId rest)

/-- Check if `l` already appears in `c`. -/
def clauseContains (l : Lit) : Clause → Bool
  | [] => false
  | x :: xs => cond (x == l) true (clauseContains l xs)

/-- Insert literal `l` into `c` without duplicates. -/
def insertLit (l : Lit) (c : Clause) : Clause :=
  if clauseContains l c then c else l :: c

/-! ### Part 3: Total Bounded-Fuel DPLL-to-LRAT Synthesizer -/

/-- State threaded through recursive RUP/LRAT derivation. -/
structure DerivState where
  db : CNF
  revSteps : List LRATStep
  nextId : Nat
  deriving Repr

/-- Derive clause `target` from `st.db` using bounded-fuel DPLL with RUP hint recording.
    Returns `some st'` where `target` has been added to `st'.db` via valid `.addRUP` steps,
    or `none` if `st.db ∧ ¬target` is satisfiable or fuel is exhausted. -/
def deriveClause : Nat → Nat → DerivState → Clause → Option DerivState
  | 0, _, _, _ => none
  | fuel + 1, propFuel, st, target =>
    let assums := target.map Lit.neg
    match propagate st.db assums propFuel with
    | .conflict hints =>
      if checkRUP st.db target hints then
        let step := LRATStep.addRUP st.nextId target hints
        some {
          db := (st.nextId, target) :: st.db
          revSteps := step :: st.revSteps
          nextId := st.nextId + 1
        }
      else
        none
    | .saturated pa =>
      match pickUnassignedVar pa st.db with
      | none => none
      | some v =>
        let branchClause := insertLit ⟨v, false⟩ target
        match deriveClause fuel propFuel st branchClause with
        | none => none
        | some st1 => deriveClause fuel propFuel st1 target

/-- Dynamically synthesize an LRAT refutation proof for `db` and self-verify it
    against `UALBF.Certificate.LRATBridge.checkLRAT`. -/
def solveLRAT (db : CNF) (searchFuel : Nat := 128) (propFuel : Nat := 512) :
    Option LRATProof :=
  let initState : DerivState := {
    db := db
    revSteps := []
    nextId := maxClauseId db + 1
  }
  match deriveClause searchFuel propFuel initState [] with
  | none => none
  | some finalState =>
    let proof := finalState.revSteps.reverse
    if checkLRAT db proof then some proof else none

/-! ### Part 4: Parameterized QPN Coupled Modular + LTE + Mod-8 CNF Generator -/

/-- Specification of a parameterized QPN modular/LTE/mod-8/cyclotomic conflict instance. -/
structure QpnSatInstance where
  label : String
  atoms : List QPNAtom
  cnf : CNF
  deriving Repr

/-- Dynamically build a QPN coupled modular + LTE + mod-8 + cyclotomic CNF instance
    for a branch assuming `3 ∣ N`, `11 ∣ N`, `13 ∣ N`, and a finite disjunction of
    exact-valuation hypotheses over `branchPrimes` (each refuted by mod-8, mod-3 LTE,
    or cyclotomic `p ∣ σ(3^(2e))` rules). -/
def buildCoupledQpnInstance (label : String) (include13 : Bool := true)
    (extraMod8Primes : List Nat := [5, 13])
    (extraMod3Primes : List Nat := [7, 19]) : QpnSatInstance := Id.run do
  let mut atoms : List QPNAtom := [.primeDiv 3, .primeDiv 11]
  let mut clauses : List Clause := [[⟨0, true⟩], [⟨1, true⟩]]
  let v13 : Option Nat :=
    if include13 then some 2 else none
  if include13 then
    atoms := atoms ++ [.primeDiv 13]
    clauses := clauses ++ [[⟨2, true⟩]]
  let mut disjLits : List Lit := []
  -- Cyclotomic atom: 3^4 || N (excluded by 11 | σ(3^4) = 121)
  let v34 := atoms.length
  atoms := atoms ++ [.exactVal 3 2]
  disjLits := disjLits ++ [⟨v34, true⟩]
  clauses := clauses ++ [[⟨v34, false⟩, ⟨1, false⟩]]
  -- Optional cyclotomic atom: 3^2 || N (excluded by 13 | σ(3^2) = 13)
  if let some idx13 := v13 then
    let v32 := atoms.length
    atoms := atoms ++ [.exactVal 3 1]
    disjLits := disjLits ++ [⟨v32, true⟩]
    clauses := clauses ++ [[⟨v32, false⟩, ⟨idx13, false⟩]]
  -- Mod-8 p ≡ 5 (mod 8) => ¬(p^2 || N)
  for p in extraMod8Primes do
    let vp := atoms.length
    atoms := atoms ++ [.exactVal p 1]
    disjLits := disjLits ++ [⟨vp, true⟩]
    clauses := clauses ++ [[⟨vp, false⟩]]
  -- Mod-3 LTE: 3 | N ∧ p ≡ 1 (mod 3) => ¬(p^2 || N)
  for p in extraMod3Primes do
    let vp := atoms.length
    atoms := atoms ++ [.exactVal p 1]
    disjLits := disjLits ++ [⟨vp, true⟩]
    clauses := clauses ++ [[⟨0, false⟩, ⟨vp, false⟩]]
  let allClauses := disjLits :: clauses
  let indexed := (List.range allClauses.length).zipWith
    (fun idx c => (idx + 1, c)) allClauses
  return { label := label, atoms := atoms, cnf := indexed }

/-- Non-unit branching SAT instance (pigeonhole / coupled case-split demo requiring
    DPLL branching rather than pure unit propagation) to test full LRAT synthesis. -/
def branchingCoupledCNF : CNF :=
  [ (1, [⟨0, true⟩, ⟨1, true⟩]),
    (2, [⟨0, true⟩, ⟨1, false⟩]),
    (3, [⟨0, false⟩, ⟨2, true⟩]),
    (4, [⟨0, false⟩, ⟨2, false⟩]) ]

/-! ### Part 5: Pure-Kernel Sanity Theorems for Dynamically Synthesized LRAT Proofs -/

theorem solveLRAT_coupledDemo_valid :
    (solveLRAT coupledDemoCNF).isSome = true := by
  decide

theorem solveLRAT_branching_valid :
    (solveLRAT branchingCoupledCNF).isSome = true := by
  decide

end Search.LratSolver
