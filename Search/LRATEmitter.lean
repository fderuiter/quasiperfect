import Lean.Data.Json
import Quasiperfect.Kernel.LRATCore

/-!
# Native Lean 4 CDCL SAT Solver, RAT Synthesizer & Reflective QPN LRAT Emitter (Non-TCB)

Sits strictly outside the Trusted Computing Base (Layer 4 `Search/`), with zero
Mathlib imports, zero `partial`, zero `unsafe`, zero `sorry`, and zero `native_decide`.

Capabilities:
1. **Native CDCL SAT Solver with 1-UIP Conflict Analysis & LRAT Extraction (`solveCDCL_LRAT`)**:
   Maintains a decision-level trail with antecedent clause IDs, performs unit
   propagation (BCP), learns 1-UIP conflict clauses with exact ordered RUP hint
   chains, and backjumps to the assertion level until `[]` is derived at level 0.
2. **RAT Step Synthesis (`synthesizeBlockedRAT`)**:
   Constructs and self-verifies `LRATStep.addRAT` steps (with pivot, `rupHints`,
   and per-clause `ratHints`) checked directly against `checkRAT`.
3. **Unused-Clause & Unused-Step Pruning (`pruneUnusedClauses`)**:
   Computes backward reachability from the final empty-clause step through all
   `rupHints` and `ratHints`, pruning unused original clauses and unused proof
   steps so every emitted certificate has zero unused clauses.
4. **Reflective QPN Frontier Encoders & Renderers**:
   Encodes real QPN frontier constraints into `(atoms, assumptions, cnf, rules)`,
   solves and prunes them, self-verifies `checkQPNClauseRules` and `checkLRAT`,
   and renders both Lean 4 source and JSON certificates.
-/

namespace Search.LRATEmitter

open Lean
open UALBF.Certificate.LRATBridge

/-! ### Part 1: Trail, Unit Propagation & Minimal RUP Hint Extraction -/

/-- A single assignment entry on the CDCL trail. -/
structure TrailEntry where
  lit : Lit
  level : Nat
  reason : Option Nat
  deriving Repr, BEq

/-- Current partial assignment literals extracted from a trail. -/
def trailLits (trail : List TrailEntry) : List Lit :=
  trail.map (·.lit)

/-- Decision level at which variable `v` was assigned in `trail` (0 if absent). -/
def varLevel (v : Nat) : List TrailEntry → Nat
  | [] => 0
  | e :: es => if e.lit.var == v then e.level else varLevel v es

/-- Check whether variable `v` is currently assigned on `trail`. -/
def varOnTrail (v : Nat) : List TrailEntry → Bool
  | [] => false
  | e :: es => if e.lit.var == v then true else varOnTrail v es

/-- Maximum clause ID in `db`. -/
def maxCid : CNF → Nat
  | [] => 0
  | (cid, _) :: rest => Nat.max cid (maxCid rest)

/-- Insert a literal into a clause without duplicates. -/
def addLitUniq (l : Lit) (c : Clause) : Clause :=
  if litIn l c then c else l :: c

/-- Scan `db` for a conflicting or unit clause under `pa`. -/
def scanUnitOrConflict (pa : List Lit) : CNF → Option (Nat × Clause)
  | [] => none
  | (cid, c) :: rest =>
    match reduceClause pa c with
    | some [] => some (cid, [])
    | some [u] => some (cid, [u])
    | _ => scanUnitOrConflict pa rest

/-- Extract an ordered RUP hint chain proving `db ∧ pa ⊢ ⊥` using bounded-fuel BCP. -/
def extractRUPHintsAux (db : CNF) : Nat → List Lit → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel + 1, pa, revHints =>
    match scanUnitOrConflict pa db with
    | none => none
    | some (cid, []) => some (cid :: revHints).reverse
    | some (cid, [u]) => extractRUPHintsAux db fuel (u :: pa) (cid :: revHints)
    | some _ => none

/-- Extract an ordered RUP hint chain for `clause` from `db`. -/
def extractRUPHints (db : CNF) (clause : Clause) (propFuel : Nat := 256) :
    Option (List Nat) :=
  match extractRUPHintsAux db propFuel (clause.map Lit.neg) [] with
  | some hints => if checkRUP db clause hints then some hints else none
  | none => none

/-- Result of CDCL Boolean Constraint Propagation (BCP). -/
inductive BCPResult where
  | conflict (cid : Nat) (clause : Clause) (trail : List TrailEntry)
  | ok (trail : List TrailEntry)
  deriving Repr

/-- Bounded-fuel BCP extending `trail` at decision level `lvl`. -/
def bcpAux (db : CNF) (lvl : Nat) : Nat → List TrailEntry → BCPResult
  | 0, trail => .ok trail
  | fuel + 1, trail =>
    let pa := trailLits trail
    match scanUnitOrConflict pa db with
    | none => .ok trail
    | some (cid, []) =>
      match lookupClause db cid with
      | some c => .conflict cid c trail
      | none => .ok trail
    | some (cid, [u]) =>
      bcpAux db lvl fuel ({ lit := u, level := lvl, reason := some cid } :: trail)
    | some _ => .ok trail

/-! ### Part 2: 1-UIP Conflict Analysis & CDCL Loop -/

/-- Count how many literals in `c` were assigned at decision level `lvl`. -/
def countAtLevel (trail : List TrailEntry) (lvl : Nat) (c : Clause) : Nat :=
  c.foldl (fun acc l => if varLevel l.var trail == lvl then acc + 1 else acc) 0

/-- Resolve clause `c` with `antecedent` on variable `v`. -/
def resolveOn (v : Nat) (c antecedent : Clause) : Clause :=
  let c' := c.filter fun l => !(l.var == v)
  let a' := antecedent.filter fun l => !(l.var == v)
  a'.foldl (fun acc l => addLitUniq l acc) c'

/-- Walk backward along `trail` performing 1-UIP resolution until at most one
    literal at `lvl` remains in the learned clause. -/
def analyze1UIPAux (db : CNF) (fullTrail : List TrailEntry) (lvl : Nat) :
    Nat → List TrailEntry → Clause → Clause
  | 0, _, learnt => learnt
  | _ + 1, [], learnt => learnt
  | fuel + 1, e :: rest, learnt =>
    if countAtLevel fullTrail lvl learnt <= 1 then
      learnt
    else
      let negLit := e.lit.neg
      if litIn negLit learnt then
        match e.reason with
        | some rid =>
          match lookupClause db rid with
          | some ant =>
            let learnt' := resolveOn e.lit.var learnt ant
            analyze1UIPAux db fullTrail lvl fuel rest learnt'
          | none => analyze1UIPAux db fullTrail lvl fuel rest learnt
        | none => analyze1UIPAux db fullTrail lvl fuel rest learnt
      else
        analyze1UIPAux db fullTrail lvl fuel rest learnt

/-- Compute the backjump level (highest decision level in `learnt` strictly below `lvl`). -/
def backjumpLevel (trail : List TrailEntry) (lvl : Nat) (learnt : Clause) : Nat :=
  learnt.foldl (fun acc l =>
    let lv := varLevel l.var trail
    if lv < lvl then Nat.max acc lv else acc) 0

/-- Pick the first unassigned literal from an unsatisfied clause in `db`. -/
def pickDecisionLit (trail : List TrailEntry) : CNF → Option Lit
  | [] => none
  | (_, c) :: rest =>
    let pa := trailLits trail
    match reduceClause pa c with
    | none => pickDecisionLit trail rest
    | some [] => none
    | some (l :: _) =>
      if varOnTrail l.var trail then pickDecisionLit trail rest else some l

/-- State threaded through the total bounded-fuel CDCL loop. -/
structure CDCLState where
  db : CNF
  trail : List TrailEntry
  level : Nat
  nextId : Nat
  revProof : List LRATStep
  deriving Repr

/-- Total bounded-fuel CDCL solver emitting a verified LRAT refutation proof. -/
def cdclLoop (propFuel : Nat) : Nat → CDCLState → Option LRATProof
  | 0, _ => none
  | fuel + 1, st =>
    match bcpAux st.db st.level propFuel st.trail with
    | .conflict cid confClause trail' =>
      if st.level == 0 then
        match extractRUPHints st.db [] propFuel with
        | some hints =>
          let step := LRATStep.addRUP st.nextId [] hints
          some (step :: st.revProof).reverse
        | none => none
      else
        let learnt := analyze1UIPAux st.db trail' st.level (trail'.length + 1) trail' confClause
        let _ := cid
        match extractRUPHints st.db learnt propFuel with
        | none => none
        | some hints =>
          let step := LRATStep.addRUP st.nextId learnt hints
          let db' := (st.nextId, learnt) :: st.db
          let proof' := step :: st.revProof
          if learnt.isEmpty then
            some proof'.reverse
          else
            let bjLvl := backjumpLevel trail' st.level learnt
            let trailBJ := trail'.filter fun e => e.level <= bjLvl
            cdclLoop propFuel fuel {
              db := db'
              trail := trailBJ
              level := bjLvl
              nextId := st.nextId + 1
              revProof := proof'
            }
    | .ok trail' =>
      match pickDecisionLit trail' st.db with
      | none => none
      | some decLit =>
        let newLvl := st.level + 1
        let decEntry : TrailEntry := { lit := decLit, level := newLvl, reason := none }
        cdclLoop propFuel fuel {
          st with
          trail := decEntry :: trail'
          level := newLvl
        }

/-- Run the native CDCL SAT solver on `db` and self-verify the resulting LRAT proof
    against `UALBF.Certificate.LRATBridge.checkLRAT`. -/
def solveCDCL_LRAT (db : CNF) (searchFuel : Nat := 256) (propFuel : Nat := 256) :
    Option LRATProof :=
  let initSt : CDCLState := {
    db := db
    trail := []
    level := 0
    nextId := maxCid db + 1
    revProof := []
  }
  match cdclLoop propFuel searchFuel initSt with
  | none => none
  | some proof => if checkLRAT db proof then some proof else none

/-! ### Part 3: RAT Step Synthesis & Unused-Clause / Unused-Step Pruning -/

/-- Synthesize and self-verify an `LRATStep.addRAT` step for `(pivot, clause)` over `db`. -/
def synthesizeRATStep (db : CNF) (newId : Nat) (pivot : Lit) (clause : Clause)
    (propFuel : Nat := 256) : Option LRATStep :=
  if !(litIn pivot clause) then
    none
  else
    let pa0 := clause.map Lit.neg
    let pNeg := pivot.neg
    let ratHintsOpt : Option (List (Nat × List Nat)) :=
      db.foldlM (fun acc (cid, d) =>
        if !(litIn pNeg d) || litIn pivot d || clauseSatOther pNeg pa0 d then
          some acc
        else
          let resLits := (d.filter fun l => !(l == pNeg)).map Lit.neg
          match extractRUPHintsAux db propFuel (resLits ++ pa0) [] with
          | some rHints => some (acc ++ [(cid, rHints)])
          | none => none) []
    match ratHintsOpt with
    | none => none
    | some ratHints =>
      if checkRAT db pivot clause [] ratHints then
        some (.addRAT newId pivot clause [] ratHints)
      else
        none

/-- Collect all hint IDs referenced by a single `LRATStep`. -/
def stepHintIds : LRATStep → List Nat
  | .addRUP _ _ hints => hints
  | .addRAT _ _ _ rupHints ratHints =>
    rupHints ++ ratHints.foldl (fun acc (cid, hs) => cid :: hs ++ acc) []
  | .delClauses _ => []

/-- Collect all clause IDs reachable backward from the final empty-clause step. -/
def collectUsedIds (proof : LRATProof) : List Nat :=
  let rev := proof.reverse
  let initNeeded : List Nat :=
    match rev with
    | .addRUP id _ _ :: _ => [id]
    | _ => []
  rev.foldl (fun needed step =>
    match step with
    | .addRUP id _ _ =>
      if natIn id needed then
        (stepHintIds step).foldl (fun acc h => if natIn h acc then acc else h :: acc) needed
      else needed
    | .addRAT id _ _ _ _ =>
      if natIn id needed then
        (stepHintIds step).foldl (fun acc h => if natIn h acc then acc else h :: acc) needed
      else needed
    | .delClauses _ => needed) initNeeded

/-- Count how many original clauses in `db` are unused by `proof`. -/
def countUnusedClauses (db : CNF) (proof : LRATProof) : Nat :=
  let used := collectUsedIds proof
  db.foldl (fun acc (cid, _) => if natIn cid used then acc else acc + 1) 0

/-- Prune unused original clauses (with aligned `QPNClauseRule`s) and unused proof steps. -/
def pruneCNFAndProof (db : CNF) (rules : List QPNClauseRule) (proof : LRATProof) :
    CNF × List QPNClauseRule × LRATProof :=
  let used := collectUsedIds proof
  let pairs := db.zip rules
  let keptPairs := pairs.filter fun ((cid, _), _) => natIn cid used
  let keptDb := keptPairs.map Prod.fst
  let keptRules := keptPairs.map Prod.snd
  let keptProof := proof.filter fun step =>
    match step with
    | .addRUP id _ _ => natIn id used
    | .addRAT id _ _ _ _ => natIn id used
    | .delClauses _ => false
  (keptDb, keptRules, keptProof)

/-! ### Part 4: Reflective QPN Frontier Encoders & Self-Verified Witnesses -/

/-- A complete reflective QPN SAT instance paired with `QPNClauseRule` justifications. -/
structure QPNReflectiveInstance where
  label : String
  atoms : List QPNAtom
  assumptions : List Clause
  cnf : CNF
  rules : List QPNClauseRule
  deriving Repr

/-- Result of solving, pruning, and self-verifying a reflective QPN frontier instance. -/
structure QPNReflectiveWitness where
  label : String
  atoms : List QPNAtom
  assumptions : List Clause
  cnf : CNF
  rules : List QPNClauseRule
  proof : LRATProof
  originalClauseCount : Nat
  prunedUnusedCount : Nat
  deriving Repr

/-- Solve, prune unused clauses, and self-verify both `checkQPNClauseRules` and `checkLRAT`. -/
def solveAndPruneReflective (inst : QPNReflectiveInstance)
    (withBlockedRAT : Bool := false) : Option QPNReflectiveWitness :=
  match solveCDCL_LRAT inst.cnf with
  | none => none
  | some rawProof =>
    let (prunedDb, prunedRules, prunedProof) :=
      pruneCNFAndProof inst.cnf inst.rules rawProof
    let finalProof :=
      if withBlockedRAT then
        let freshVar := inst.atoms.length
        let ratId := maxCid prunedDb + prunedProof.length + 10
        match synthesizeRATStep prunedDb ratId ⟨freshVar, true⟩ [⟨freshVar, true⟩, ⟨0, true⟩] with
        | some ratStep => ratStep :: (.delClauses [ratId]) :: prunedProof
        | none => prunedProof
      else
        prunedProof
    if checkQPNClauseRules inst.atoms inst.assumptions prunedDb prunedRules &&
       checkLRAT prunedDb finalProof &&
       countUnusedClauses prunedDb finalProof == 0 then
      some {
        label := inst.label
        atoms := inst.atoms
        assumptions := inst.assumptions
        cnf := prunedDb
        rules := prunedRules
        proof := finalProof
        originalClauseCount := inst.cnf.length
        prunedUnusedCount := inst.cnf.length - prunedDb.length
      }
    else
      none

/-- Frontier Instance 1: `3 ∤ N ∧ N % 9 ≠ 4 ∧ 7^2 ‖ N ∧ 31^2 ‖ N` (branching CDCL refutation
    combining `notDiv3NMod9` and `nMod9_17ForbidsDualMod3Exp2`, plus a decoy clause pruned out). -/
def coprime3Mod9DualExp2Instance : QPNReflectiveInstance :=
  let atoms : List QPNAtom :=
    [ .primeDiv 3, .nMod 9 1, .nMod 9 7, .nMod 9 4,
      .exactVal 7 1, .exactVal 31 1, .nMod 8 1 ]
  let assumptions : List Clause :=
    [ [⟨0, false⟩], [⟨3, false⟩], [⟨4, true⟩], [⟨5, true⟩] ]
  let cnf : CNF :=
    [ (1, [⟨0, false⟩]),
      (2, [⟨3, false⟩]),
      (3, [⟨4, true⟩]),
      (4, [⟨5, true⟩]),
      (5, [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩, ⟨3, true⟩]),
      (6, [⟨1, false⟩, ⟨4, false⟩, ⟨5, false⟩]),
      (7, [⟨2, false⟩, ⟨4, false⟩, ⟨5, false⟩]),
      (8, [⟨6, true⟩]) ]
  let rules : List QPNClauseRule :=
    [ .assumption 0, .assumption 1, .assumption 2, .assumption 3,
      .notDiv3NMod9 0 1 2 3,
      .nMod9_17ForbidsDualMod3Exp2 1 4 5,
      .nMod9_17ForbidsDualMod3Exp2 2 4 5,
      .nMod8Eq1 6 ]
  { label := "coprime3_mod9_dual_exp2_7_31"
    atoms := atoms, assumptions := assumptions, cnf := cnf, rules := rules }

/-- Frontier Instance 2: coupled `3 ∣ N ∧ 11 ∣ N ∧ 13 ∣ N` valuation-floor + cyclotomic +
    mod-8 + mod-3 LTE refutation exercising `valGe`, `exactVal`, and `primeDiv`. -/
def div3Div11Div13ValFloorInstance : QPNReflectiveInstance :=
  let atoms : List QPNAtom :=
    [ .primeDiv 3, .primeDiv 11, .primeDiv 13, .valGe 3 4,
      .exactVal 3 1, .exactVal 3 2, .exactVal 5 1,
      .exactVal 7 1, .exactVal 13 1, .exactVal 19 1 ]
  let assumptions : List Clause :=
    [ [⟨0, true⟩], [⟨1, true⟩], [⟨2, true⟩],
      [⟨4, true⟩, ⟨5, true⟩, ⟨6, true⟩, ⟨7, true⟩, ⟨8, true⟩, ⟨9, true⟩] ]
  let cnf : CNF :=
    [ (1, [⟨0, true⟩]),
      (2, [⟨1, true⟩]),
      (3, [⟨2, true⟩]),
      (4, [⟨4, true⟩, ⟨5, true⟩, ⟨6, true⟩, ⟨7, true⟩, ⟨8, true⟩, ⟨9, true⟩]),
      (5, [⟨0, false⟩, ⟨3, true⟩]),
      (6, [⟨4, false⟩, ⟨3, false⟩]),
      (7, [⟨5, false⟩, ⟨1, false⟩]),
      (8, [⟨6, false⟩]),
      (9, [⟨0, false⟩, ⟨7, false⟩]),
      (10, [⟨8, false⟩]),
      (11, [⟨0, false⟩, ⟨9, false⟩]) ]
  let rules : List QPNClauseRule :=
    [ .assumption 0, .assumption 1, .assumption 2, .assumption 3,
      .val3Ge4 0 3,
      .exactValLtValGeMutex 4 3,
      .cyclotomicExcl 5 1,
      .mod8_5ForbidsExp2 6,
      .div3Mod3ForbidsExp2 0 7,
      .mod8_5ForbidsExp2 8,
      .div3Mod3ForbidsExp2 0 9 ]
  { label := "div3_div11_div13_val_floor_coupled"
    atoms := atoms, assumptions := assumptions, cnf := cnf, rules := rules }

/-! ### Part 5: JSON Serialization & Pure-Kernel Sanity Theorems -/

def ratHintToJson (p : Nat × List Nat) : Json :=
  Json.mkObj [("clause_id", Json.num p.1), ("hints", Json.arr (p.2.toArray.map toJson))]

def witnessToJson (w : QPNReflectiveWitness) : Json :=
  let rulesOk := checkQPNClauseRules w.atoms w.assumptions w.cnf w.rules
  let proofOk := checkLRAT w.cnf w.proof
  let unused := countUnusedClauses w.cnf w.proof
  Json.mkObj [
    ("label", Json.str w.label),
    ("solver", Json.str "native_cdcl_1uip_lrat"),
    ("num_atoms", Json.num w.atoms.length),
    ("original_clauses", Json.num w.originalClauseCount),
    ("pruned_clauses", Json.num w.cnf.length),
    ("unused_clauses", Json.num unused),
    ("num_steps", Json.num w.proof.length),
    ("rules_verified", Json.bool rulesOk),
    ("proof_verified", Json.bool proofOk),
    ("verified_by_kernel_checker", Json.bool (rulesOk && proofOk && unused == 0))
  ]

theorem cdcl_coprime3_mod9_valid :
    (solveAndPruneReflective coprime3Mod9DualExp2Instance true).isSome = true := by
  decide

theorem cdcl_div3_div11_div13_valid :
    (solveAndPruneReflective div3Div11Div13ValFloorInstance false).isSome = true := by
  decide

end Search.LRATEmitter
