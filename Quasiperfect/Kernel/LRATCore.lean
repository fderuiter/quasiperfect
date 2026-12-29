/-!
# Zero-Mathlib LRAT (RUP + RAT) & Reflective QPN Clause-Rule Core

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`/`Option`) inductive types
and total executable checkers shared between:
- `Quasiperfect/Kernel/LRATBridge/` (soundness proofs for RUP, RAT, and QPN rules)
- `Quasiperfect/LRATFrontier.lean` (kernel-verified QPN frontier subcases)
- `Search/LRATEmitter.lean` and `Search/CertEmitter.lean` (native CDCL/LRAT emitter)

Keeping this core strictly zero-Mathlib and zero-`Lean.Data.Json` guarantees fast
kernel `decide` reduction and instant native executable linking.
-/

namespace UALBF.Certificate.LRATBridge

/-! ### Part 1: Pure-Kernel CNF & LRAT (RUP + RAT) Data Types -/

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

/-- An LRAT proof step: RUP clause addition, RAT clause addition with pivot and
    per-clause resolvent hint chains, or clause deletion. -/
inductive LRATStep where
  | addRUP (id : Nat) (clause : Clause) (hints : List Nat)
  | addRAT (id : Nat) (pivot : Lit) (clause : Clause)
      (rupHints : List Nat) (ratHints : List (Nat × List Nat))
  | delClauses (ids : List Nat)
  deriving Repr, BEq, Inhabited

/-- A complete LRAT refutation proof. -/
abbrev LRATProof := List LRATStep

/-! ### Part 2: Pure-Kernel RUP & RAT Checkers -/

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

/-- Result of propagating the RUP prefix hints of a RAT step. -/
inductive PropagateRes where
  | conflict
  | ok (pa : List Lit)
  | fail
  deriving Repr, BEq

/-- Propagate RUP prefix hints starting from `pa`, returning `.conflict` if a
    contradiction is already reached, `.ok pa'` with the extended assignment,
    or `.fail` if any hint is invalid or non-unit. -/
def propagateRUPHints (db : CNF) (pa : List Lit) : List Nat → PropagateRes
  | [] => .ok pa
  | hid :: rest =>
    match lookupClause db hid with
    | none => .fail
    | some c =>
      match reduceClause pa c with
      | none => .fail
      | some [] => .conflict
      | some [u] => propagateRUPHints db (u :: pa) rest
      | some _ => .fail

/-- Look up the resolvent RUP hint chain for clause ID `cid` in `ratHints`. -/
def lookupRatHints (cid : Nat) : List (Nat × List Nat) → Option (List Nat)
  | [] => none
  | (hid, hints) :: rest => cond (Nat.beq hid cid) (some hints) (lookupRatHints cid rest)

/-- Check if a clause `d` already contains a literal `l ≠ pivotNeg` assumed true in `pa`. -/
def clauseSatOther (pivotNeg : Lit) (pa : List Lit) : Clause → Bool
  | [] => false
  | l :: ls =>
    cond (!(l == pivotNeg) && litIn l pa) true (clauseSatOther pivotNeg pa ls)

/-- Verify the RAT condition for every clause `(cid, d)` in `entries` containing `pivot.neg`. -/
def checkRATClauses (db : CNF) (pivot : Lit) (pa : List Lit)
    (ratHints : List (Nat × List Nat)) : CNF → Bool
  | [] => true
  | (cid, d) :: rest =>
    let pNeg := pivot.neg
    let okEntry : Bool :=
      if !(litIn pNeg d) then
        true
      else if litIn pivot d || clauseSatOther pNeg pa d then
        true
      else
        match lookupRatHints cid ratHints with
        | none => false
        | some rHints =>
          let resLits := (d.filter fun l => !(l == pNeg)).map Lit.neg
          checkRUPAux db (resLits ++ pa) rHints
    okEntry && checkRATClauses db pivot pa ratHints rest

/-- Pure-kernel Resolution Asymmetric Tautology (RAT) checker.
    Requires `pivot ∈ clause` and verifies either that `rupHints` already derives a
    conflict (RUP) or that every clause `d ∈ db` containing `pivot.neg` has a
    tautological or RUP-blocked resolvent under `ratHints`. -/
def checkRAT (db : CNF) (pivot : Lit) (clause : Clause)
    (rupHints : List Nat) (ratHints : List (Nat × List Nat)) : Bool :=
  if !(litIn pivot clause) then
    false
  else
    match propagateRUPHints db (clause.map Lit.neg) rupHints with
    | .fail => false
    | .conflict => true
    | .ok pa1 => checkRATClauses db pivot pa1 ratHints db

/-- Pure-kernel LRAT refutation checker supporting `addRUP`, `addRAT`, and `delClauses`. -/
def checkLRAT (db : CNF) : LRATProof → Bool
  | [] => false
  | .addRUP id clause hints :: rest =>
    cond (checkRUP db clause hints)
      (cond clause.isEmpty true (checkLRAT ((id, clause) :: db) rest))
      false
  | .addRAT id pivot clause rupHints ratHints :: rest =>
    cond (checkRAT db pivot clause rupHints ratHints)
      (checkLRAT ((id, clause) :: db) rest)
      false
  | .delClauses ids :: rest =>
    checkLRAT (deleteClauses db ids) rest

/-! ### Part 3: Pure-Kernel QPN Atoms, Arithmetic Helpers & Reflective Clause Rules -/

/-- Atomic QPN predicates encoded as SAT variables in coupled modular + LTE + mod-8 instances. -/
inductive QPNAtom where
  | primeDiv (p : Nat)
  | exactVal (p e : Nat)
  | valGe (p k : Nat)
  | sigmaMod (m r : Nat)
  | nMod (m r : Nat)
  deriving Repr, BEq, Inhabited

/-- Total bounded-fuel trial division helper checking if `p` has a divisor `d` with `d*d ≤ p`. -/
def hasDivisorFrom (p d : Nat) : Nat → Bool
  | 0 => false
  | f + 1 =>
    if d * d > p then false
    else if p % d == 0 then true
    else hasDivisorFrom p (d + 1) f

/-- Pure-kernel deterministic primality test for small primes `p`. -/
def isPrimeBool (p : Nat) : Bool :=
  if p < 2 then false
  else !(hasDivisorFrom p 2 p)

/-- Modular geometric sum `(1 + p + p^2 + ... + p^n) % m` computed without large powers. -/
def geomSumMod (p : Nat) : Nat → Nat → Nat
  | 0, m => 1 % m
  | n + 1, m => (geomSumMod p n m * p + 1) % m

/-- Reflective justification AST for CNF clauses over `QPNAtom`s. -/
inductive QPNClauseRule where
  /-- Branch assumption matching `assumptions[idx]?`. -/
  | assumption (idx : Nat)
  /-- Mod-8 rule: prime `p ≡ 5 (mod 8)` forbids `p^2 ‖ N`. -/
  | mod8_5ForbidsExp2 (vEx : Nat)
  /-- Mod-8 rule: prime `p ≡ 3 (mod 8)` forbids `p^2 ‖ N`. -/
  | mod8_3ForbidsExp2 (vEx : Nat)
  /-- Mod-8 floor: prime `p ≡ 5 (mod 8)` and `p ∣ N` implies `k ≤ v_p(N)` (`k ≤ 6`). -/
  | mod8_5ValGe6 (vDiv vGe : Nat)
  /-- Mod-8 floor: prime `p ≡ 3 (mod 8)` and `p ∣ N` implies `k ≤ v_p(N)` (`k ≤ 4`). -/
  | mod8_3ValGe4 (vDiv vGe : Nat)
  /-- Mod-3 LTE rule: `3 ∣ N` and prime `p ≡ 1 (mod 3)` forbid `p^2 ‖ N`. -/
  | div3Mod3ForbidsExp2 (v3 vEx : Nat)
  /-- Mod-3 LTE floor: `3 ∣ N`, prime `p ≡ 1 (mod 3)`, and `p ∣ N` imply `k ≤ v_p(N)` (`k ≤ 4`). -/
  | div3Mod3ValGe4 (v3 vDiv vGe : Nat)
  /-- Valuation floor: `3 ∣ N` implies `k ≤ v_3(N)` (`k ≤ 4`, `val_3_ge_4`). -/
  | val3Ge4 (v3 vGe : Nat)
  /-- Valuation floor: `5 ∣ N` implies `k ≤ v_5(N)` (`k ≤ 6`, `val_5_ge_6`). -/
  | val5Ge6 (v5 vGe : Nat)
  /-- Odd-square valuation floor: prime `p ∣ N` implies `k ≤ v_p(N)` (`k ≤ 2`). -/
  | primeDivValGe2 (vDiv vGe : Nat)
  /-- `p^(2e) ‖ N` (`e ≥ 1`) implies `p ∣ N`. -/
  | exactValImpliesPrimeDiv (vEx vDiv : Nat)
  /-- `p^(2e) ‖ N` and `k ≤ v_p(N)` are mutually exclusive when `2e < k`. -/
  | exactValLtValGeMutex (vEx vGe : Nat)
  /-- Monotonicity of valuation lower bounds: `k1 ≤ v_p(N)` implies `k2 ≤ v_p(N)` for `k2 ≤ k1`. -/
  | valGeMonotone (vHi vLo : Nat)
  /-- Cyclotomic exclusion: `q ∣ σ(p^(2e))` forbids `p^(2e) ‖ N ∧ q ∣ N`. -/
  | cyclotomicExcl (vEx vDivQ : Nat)
  /-- `3 ∣ N` implies `σ(N) % 1296 = 163`. -/
  | div3SigmaMod1296 (v3 vSig : Nat)
  /-- `5 ∣ N` implies `σ(N) % 250000 = 31251`. -/
  | div5SigmaMod250000 (v5 vSig : Nat)
  /-- Unconditional `σ(N) % 16 = 3`. -/
  | sigmaMod16Eq3 (vSig : Nat)
  /-- `σ(N) % m1 = r1` implies `σ(N) % m2 = r2` when `m2 ∣ m1` and `r1 % m2 = r2`. -/
  | sigmaModCompat (v1 v2 : Nat)
  /-- `σ(N) % m1 = r1` and `σ(N) % m2 = r2` are incompatible modulo `gcd(m1, m2)`. -/
  | sigmaModMutex (v1 v2 : Nat)
  /-- Unconditional odd-square congruence `N % 8 = 1`. -/
  | nMod8Eq1 (vN : Nat)
  /-- `p ∣ N` implies `N % p = 0`. -/
  | primeDivImpliesNMod0 (vDiv vN : Nat)
  /-- `k ≤ v_p(N)` implies `N % p^k = 0`. -/
  | valGeImpliesNMod0 (vGe vN : Nat)
  /-- `N % m = r1` implies `σ(N) % m = (2*r1 + 1) % m`. -/
  | nModImpliesSigmaMod (vN vSig : Nat)
  /-- `N % m1 = r1` and `N % m2 = r2` are incompatible modulo `gcd(m1, m2)`. -/
  | nModMutex (v1 v2 : Nat)
  /-- Unconditional mod-9 split: `3 ∣ N ∨ N % 9 = 1 ∨ N % 9 = 7 ∨ N % 9 = 4`. -/
  | notDiv3NMod9 (v3 vN1 vN7 vN4 : Nat)
  /-- LTE 3-adic uniqueness: `N % 9 ∈ {1, 7}` forbids distinct `p1, p2 ≡ 1 (mod 3)` with `p_i^2 ‖ N`. -/
  | nMod9_17ForbidsDualMod3Exp2 (vN vEx1 vEx2 : Nat)
  deriving Repr, BEq, Inhabited

/-- Pure-kernel reflective checker verifying that `clause` is justified by `rule`
    over `atoms` and `assumptions`. -/
def checkQPNClauseRule (atoms : List QPNAtom) (assumptions : List Clause)
    (clause : Clause) : QPNClauseRule → Bool
  | .assumption idx =>
    assumptions[idx]? == some clause
  | .mod8_5ForbidsExp2 vEx =>
    clause == [⟨vEx, false⟩] &&
    match atoms[vEx]? with
    | some (.exactVal p 1) => isPrimeBool p && p % 8 == 5
    | _ => false
  | .mod8_3ForbidsExp2 vEx =>
    clause == [⟨vEx, false⟩] &&
    match atoms[vEx]? with
    | some (.exactVal p 1) => isPrimeBool p && p % 8 == 3
    | _ => false
  | .mod8_5ValGe6 vDiv vGe =>
    clause == [⟨vDiv, false⟩, ⟨vGe, true⟩] &&
    match atoms[vDiv]?, atoms[vGe]? with
    | some (.primeDiv p), some (.valGe p' k) =>
      p == p' && isPrimeBool p && p % 8 == 5 && Nat.ble k 6
    | _, _ => false
  | .mod8_3ValGe4 vDiv vGe =>
    clause == [⟨vDiv, false⟩, ⟨vGe, true⟩] &&
    match atoms[vDiv]?, atoms[vGe]? with
    | some (.primeDiv p), some (.valGe p' k) =>
      p == p' && isPrimeBool p && p % 8 == 3 && Nat.ble k 4
    | _, _ => false
  | .div3Mod3ForbidsExp2 v3 vEx =>
    clause == [⟨v3, false⟩, ⟨vEx, false⟩] &&
    match atoms[v3]?, atoms[vEx]? with
    | some (.primeDiv 3), some (.exactVal p 1) => isPrimeBool p && p % 3 == 1
    | _, _ => false
  | .div3Mod3ValGe4 v3 vDiv vGe =>
    clause == [⟨v3, false⟩, ⟨vDiv, false⟩, ⟨vGe, true⟩] &&
    match atoms[v3]?, atoms[vDiv]?, atoms[vGe]? with
    | some (.primeDiv 3), some (.primeDiv p), some (.valGe p' k) =>
      p == p' && isPrimeBool p && p % 3 == 1 && Nat.ble k 4
    | _, _, _ => false
  | .val3Ge4 v3 vGe =>
    clause == [⟨v3, false⟩, ⟨vGe, true⟩] &&
    match atoms[v3]?, atoms[vGe]? with
    | some (.primeDiv 3), some (.valGe 3 k) => Nat.ble k 4
    | _, _ => false
  | .val5Ge6 v5 vGe =>
    clause == [⟨v5, false⟩, ⟨vGe, true⟩] &&
    match atoms[v5]?, atoms[vGe]? with
    | some (.primeDiv 5), some (.valGe 5 k) => Nat.ble k 6
    | _, _ => false
  | .primeDivValGe2 vDiv vGe =>
    clause == [⟨vDiv, false⟩, ⟨vGe, true⟩] &&
    match atoms[vDiv]?, atoms[vGe]? with
    | some (.primeDiv p), some (.valGe p' k) =>
      p == p' && isPrimeBool p && Nat.ble k 2
    | _, _ => false
  | .exactValImpliesPrimeDiv vEx vDiv =>
    clause == [⟨vEx, false⟩, ⟨vDiv, true⟩] &&
    match atoms[vEx]?, atoms[vDiv]? with
    | some (.exactVal p e), some (.primeDiv p') => p == p' && Nat.ble 1 e
    | _, _ => false
  | .exactValLtValGeMutex vEx vGe =>
    clause == [⟨vEx, false⟩, ⟨vGe, false⟩] &&
    match atoms[vEx]?, atoms[vGe]? with
    | some (.exactVal p e), some (.valGe p' k) =>
      p == p' && isPrimeBool p && Nat.blt (2 * e) k
    | _, _ => false
  | .valGeMonotone vHi vLo =>
    clause == [⟨vHi, false⟩, ⟨vLo, true⟩] &&
    match atoms[vHi]?, atoms[vLo]? with
    | some (.valGe p k1), some (.valGe p' k2) => p == p' && Nat.ble k2 k1
    | _, _ => false
  | .cyclotomicExcl vEx vDivQ =>
    clause == [⟨vEx, false⟩, ⟨vDivQ, false⟩] &&
    match atoms[vEx]?, atoms[vDivQ]? with
    | some (.exactVal p e), some (.primeDiv q) =>
      isPrimeBool p && isPrimeBool q && geomSumMod p (2 * e) q == 0
    | _, _ => false
  | .div3SigmaMod1296 v3 vSig =>
    clause == [⟨v3, false⟩, ⟨vSig, true⟩] &&
    match atoms[v3]?, atoms[vSig]? with
    | some (.primeDiv p), some (.sigmaMod m r) => p == 3 && m == 1296 && r == 163
    | _, _ => false
  | .div5SigmaMod250000 v5 vSig =>
    clause == [⟨v5, false⟩, ⟨vSig, true⟩] &&
    match atoms[v5]?, atoms[vSig]? with
    | some (.primeDiv p), some (.sigmaMod m r) => p == 5 && m == 250000 && r == 31251
    | _, _ => false
  | .sigmaMod16Eq3 vSig =>
    clause == [⟨vSig, true⟩] &&
    match atoms[vSig]? with
    | some (.sigmaMod m r) => m == 16 && r == 3
    | _ => false
  | .sigmaModCompat v1 v2 =>
    clause == [⟨v1, false⟩, ⟨v2, true⟩] &&
    match atoms[v1]?, atoms[v2]? with
    | some (.sigmaMod m1 r1), some (.sigmaMod m2 r2) =>
      Nat.blt 0 m2 && m1 % m2 == 0 && r1 % m2 == r2
    | _, _ => false
  | .sigmaModMutex v1 v2 =>
    clause == [⟨v1, false⟩, ⟨v2, false⟩] &&
    match atoms[v1]?, atoms[v2]? with
    | some (.sigmaMod m1 r1), some (.sigmaMod m2 r2) =>
      let g := Nat.gcd m1 m2
      Nat.blt 0 g && !(r1 % g == r2 % g)
    | _, _ => false
  | .nMod8Eq1 vN =>
    clause == [⟨vN, true⟩] &&
    match atoms[vN]? with
    | some (.nMod m r) => m == 8 && r == 1
    | _ => false
  | .primeDivImpliesNMod0 vDiv vN =>
    clause == [⟨vDiv, false⟩, ⟨vN, true⟩] &&
    match atoms[vDiv]?, atoms[vN]? with
    | some (.primeDiv p), some (.nMod m r) => p == m && r == 0 && Nat.blt 0 m
    | _, _ => false
  | .valGeImpliesNMod0 vGe vN =>
    clause == [⟨vGe, false⟩, ⟨vN, true⟩] &&
    match atoms[vGe]?, atoms[vN]? with
    | some (.valGe p k), some (.nMod m r) =>
      isPrimeBool p && r == 0 && Nat.blt 0 m && m == p ^ k
    | _, _ => false
  | .nModImpliesSigmaMod vN vSig =>
    clause == [⟨vN, false⟩, ⟨vSig, true⟩] &&
    match atoms[vN]?, atoms[vSig]? with
    | some (.nMod m1 r1), some (.sigmaMod m2 r2) =>
      m1 == m2 && Nat.blt 0 m1 && (2 * r1 + 1) % m1 == r2
    | _, _ => false
  | .nModMutex v1 v2 =>
    clause == [⟨v1, false⟩, ⟨v2, false⟩] &&
    match atoms[v1]?, atoms[v2]? with
    | some (.nMod m1 r1), some (.nMod m2 r2) =>
      let g := Nat.gcd m1 m2
      Nat.blt 0 g && !(r1 % g == r2 % g)
    | _, _ => false
  | .notDiv3NMod9 v3 vN1 vN7 vN4 =>
    clause == [⟨v3, true⟩, ⟨vN1, true⟩, ⟨vN7, true⟩, ⟨vN4, true⟩] &&
    match atoms[v3]?, atoms[vN1]?, atoms[vN7]?, atoms[vN4]? with
    | some (.primeDiv p), some (.nMod m1 r1), some (.nMod m2 r2), some (.nMod m3 r3) =>
      p == 3 && m1 == 9 && r1 == 1 && m2 == 9 && r2 == 7 && m3 == 9 && r3 == 4
    | _, _, _, _ => false
  | .nMod9_17ForbidsDualMod3Exp2 vN vEx1 vEx2 =>
    clause == [⟨vN, false⟩, ⟨vEx1, false⟩, ⟨vEx2, false⟩] &&
    match atoms[vN]?, atoms[vEx1]?, atoms[vEx2]? with
    | some (.nMod m r), some (.exactVal p1 e1), some (.exactVal p2 e2) =>
      m == 9 && e1 == 1 && e2 == 1 && (r == 1 || r == 7) && isPrimeBool p1 &&
        isPrimeBool p2 && !(p1 == p2) && p1 % 3 == 1 && p2 % 3 == 1
    | _, _, _ => false

/-- Check a 1-to-1 list of `QPNClauseRule`s justifying every clause in `db`. -/
def checkQPNClauseRules (atoms : List QPNAtom) (assumptions : List Clause) :
    CNF → List QPNClauseRule → Bool
  | [], [] => true
  | (_, c) :: restDb, r :: restRules =>
    checkQPNClauseRule atoms assumptions c r &&
    checkQPNClauseRules atoms assumptions restDb restRules
  | _, _ => false

/-! ### Part 4: Coupled Modular + LTE + Mod-8 Demo (Zero Unused Clauses) -/

/-- Atom table for the coupled modular + LTE + mod-8 + cyclotomic SAT instance. -/
def coupledDemoAtoms : List QPNAtom :=
  [ .primeDiv 3,
    .primeDiv 11,
    .exactVal 3 2,
    .exactVal 5 1,
    .exactVal 7 1 ]

/-- Branch assumption clauses for `coupledDemoCNF`. -/
def coupledDemoAssumptions : List Clause :=
  [ [⟨0, true⟩],
    [⟨1, true⟩],
    [⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩] ]

/-- Coupled CNF database encoding modular + LTE + mod-8 + cyclotomic constraints
    (6 clauses, zero unused clauses). -/
def coupledDemoCNF : CNF :=
  [ (1, [⟨0, true⟩]),
    (2, [⟨1, true⟩]),
    (3, [⟨2, true⟩, ⟨3, true⟩, ⟨4, true⟩]),
    (4, [⟨2, false⟩, ⟨1, false⟩]),
    (5, [⟨3, false⟩]),
    (6, [⟨0, false⟩, ⟨4, false⟩]) ]

/-- Reflective QPN clause rules justifying every clause of `coupledDemoCNF`. -/
def coupledDemoRules : List QPNClauseRule :=
  [ .assumption 0,
    .assumption 1,
    .assumption 2,
    .cyclotomicExcl 2 1,
    .mod8_5ForbidsExp2 3,
    .div3Mod3ForbidsExp2 0 4 ]

/-- 3-step pure-kernel LRAT proof refuting `coupledDemoCNF`. -/
def coupledDemoProof : LRATProof :=
  [ .addRUP 8 [⟨2, false⟩] [2, 4],
    .addRUP 9 [⟨4, false⟩] [1, 6],
    .addRUP 10 [] [8, 5, 9, 3] ]

end UALBF.Certificate.LRATBridge
