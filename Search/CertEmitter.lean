import Lean.Data.Json
import Quasiperfect.Kernel.CompressionCore
import Quasiperfect.Kernel.RefutationTree.Core
import Search.SimplexSolver
import Search.LratSolver
import Search.LRATEmitter
import Search.CertEmitterCli

/-!
# `cert-emitter`: Native Farkas-Dual LP & Verified LRAT Witness Emitter

Standalone Lean 4 executable (`lake exe cert-emitter`) outside the Trusted
Computing Base (TCB), sharing the exact `Quasiperfect/Kernel/` inductive types
(`FarkasCert`, `LinearConstraint`, `QNum`, `Lit`, `Clause`, `CNF`, `LRATStep`,
`LRATProof`, `QPNAtom`) to emit and self-verify:

1. **Farkas-dual LP discharging witnesses** combining rational cubic upper bounds
   on `log(p/(p-1))`, cardinality bounds `ω(N) ≤ k`, residue exclusions, and
   cyclotomic graph exclusion rows (`x_a + x_b ≤ 1`).
2. **Coupled modular + LTE + mod-8 SAT/LRAT refutation witnesses** verified
   against `UALBF.Certificate.LRATBridge.checkLRAT`.

Demonstrates dramatic proof compression on `ω(N) ≥ 8` and `ω(N) ≥ 9` regimes
(single O(10)-row certificates vs. dozens of sharded DFS files).
-/

namespace Search.CertEmitter

open Lean
open UALBF.Certificate.FarkasLP
open UALBF.Certificate.LRATBridge
open UALBF.Kernel
open Search.SimplexSolver

/-! ### Part 1: JSON Serialization for Kernel Certificate Types -/

def qnumToJson (q : QNum) : Json :=
  Json.mkObj [("num", Json.num q.num), ("den", Json.num q.den)]

def constraintToJson (c : LinearConstraint) : Json :=
  Json.mkObj [
    ("coeffs", Json.arr (c.coeffs.toArray.map qnumToJson)),
    ("rhs", qnumToJson c.rhs)
  ]

def farkasCertToJson (label : String) (cert : FarkasCert) : Json :=
  let tree : RefutationTree FarkasCert := RefutationTree.leaf cert
  let verified := match tree with
    | .leaf c => checkFarkasCert c
    | _ => false
  Json.mkObj [
    ("label", Json.str label),
    ("ast", Json.str "RefutationTree.leaf.farkas"),
    ("num_vars", Json.num cert.numVars),
    ("num_constraints", Json.num cert.constraints.length),
    ("verified_by_kernel_checker", Json.bool verified),
    ("dual_rhs", qnumToJson (dualRhs cert.constraints cert.multipliers)),
    ("multipliers", Json.arr (cert.multipliers.toArray.map qnumToJson)),
    ("constraints", Json.arr (cert.constraints.toArray.map constraintToJson))
  ]

def litToJson (l : Lit) : Json :=
  Json.mkObj [("var", Json.num l.var), ("pos", Json.bool l.pos)]

def clauseToJson (c : Clause) : Json :=
  Json.arr (c.toArray.map litToJson)

def lratStepToJson : LRATStep → Json
  | .addRUP id clause hints =>
    Json.mkObj [
      ("kind", Json.str "add_rup"),
      ("id", Json.num id),
      ("clause", clauseToJson clause),
      ("hints", Json.arr (hints.toArray.map toJson))
    ]
  | .addRAT id pivot clause rupHints ratHints =>
    Json.mkObj [
      ("kind", Json.str "add_rat"),
      ("id", Json.num id),
      ("pivot", litToJson pivot),
      ("clause", clauseToJson clause),
      ("rup_hints", Json.arr (rupHints.toArray.map toJson)),
      ("rat_hints", Json.arr (ratHints.toArray.map Search.LRATEmitter.ratHintToJson))
    ]
  | .delClauses ids =>
    Json.mkObj [
      ("kind", Json.str "del_clauses"),
      ("ids", Json.arr (ids.toArray.map toJson))
    ]

def lratCertToJson (label : String) (db : CNF) (proof : LRATProof) : Json :=
  let tree : RefutationTree (CNF × LRATProof) := RefutationTree.leaf (db, proof)
  let verified := match tree with
    | .leaf (d, p) => checkLRAT d p
    | _ => false
  Json.mkObj [
    ("label", Json.str label),
    ("ast", Json.str "RefutationTree.leaf.lrat"),
    ("num_clauses", Json.num db.length),
    ("num_steps", Json.num proof.length),
    ("verified_by_kernel_checker", Json.bool verified),
    ("proof", Json.arr (proof.toArray.map lratStepToJson))
  ]

/-! ### Part 2: Farkas-Dual LP Witness Emitters (with Cyclotomic Exclusion Rows) -/

/-- Build a unit-pair cyclotomic exclusion row `x_a + x_b ≤ 1` over `numVars` variables. -/
def buildPairExclusionRow (numVars a b : Nat) : LinearConstraint :=
  let coeffs := (List.range numVars).map fun j =>
    if j == a || j == b then QNum.one else QNum.zero
  ⟨coeffs, QNum.one⟩

/-- Emit a Farkas-dual LP certificate combining abundancy (`log(p/(p-1))`),
    cardinality `ω(N) ≤ k`, and a pairwise cyclotomic exclusion edge `(a, b)`
    (`x_a + x_b ≤ 1`, where `basis[a] < basis[b]` so `w_a ≥ w_b > w_tail`).
    The dual puts weight `w_b - w_tail` on `x_a + x_b ≤ 1` and `w_a - w_b` on `x_a ≤ 1`,
    reducing the dual RHS by `w_b - w_tail` relative to the unconstrained LP. -/
def emitFarkasWithPairExclusion (basis : List Nat) (tailPrime k a b : Nat) : FarkasCert :=
  lowerQPNFarkasCert basis (buildPairExclQPNRows basis tailPrime k a b)
    (buildPairExclMultipliers basis tailPrime a b)

/-- Coprime-to-3 `ω(N) ≥ 9` Farkas certificate with cyclotomic exclusion `x_5 + x_7 ≤ 1`:
    even without fixing `5 ∤ N` or `7 ∤ N` separately, a single 11-row Farkas LP
    witness refutes `ω(N) ≤ 8` whenever `{5, 7}` cannot both divide `N`. -/
def coprime3PairExclOmega9Cert : FarkasCert :=
  emitFarkasWithPairExclusion coprime3PairExclBasis 31 8 0 1

/-- Coprime-to-15 `ω(N) ≥ 15` Farkas certificate (16 rows vs. sharded DFS trees),
    verified in the Lean kernel by `coprime15Omega15Cert_valid` and self-checked
    at runtime by `checkFarkasCert` in `lake exe cert-emitter`. -/
def coprime15Omega15Cert : FarkasCert :=
  buildOmegaFarkasCert [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59] 61 14

/-- Multi-row QPN LP system combining abundancy, cardinality `ω(N) ≤ 8`, unit bounds,
    and two cyclotomic pair exclusions `x_5 + x_7 ≤ 1` and `x_11 + x_13 ≤ 1`. -/
def coprime3TwoPairExclRows : List QPNLinearRow :=
  buildPairExclQPNRows coprime3PairExclBasis 31 8 0 1 ++ [.pairExclusion 2 3]

/-- Dynamically solve a typed `QPNLinearRow` system with the exact-rational Bland simplex
    solver, self-check with `checkQPNFarkasCert`, and serialize to JSON. -/
def solveQPNToJson (label namePrefix : String) (basis : List Nat)
    (rows : List QPNLinearRow) : Json :=
  match solveQPNFarkasDual basis rows with
  | some (mults, pivots) =>
    let cert := lowerQPNFarkasCert basis rows mults
    let ok := checkQPNFarkasCert basis rows mults
    Json.mkObj [
      ("label", Json.str label),
      ("solver", Json.str "exact_rational_bland_simplex"),
      ("simplex_pivots", Json.num pivots),
      ("num_vars", Json.num cert.numVars),
      ("num_rows", Json.num rows.length),
      ("verified_by_qpn_checker", Json.bool ok),
      ("dual_rhs", qnumToJson (dualRhs cert.constraints mults)),
      ("multipliers", Json.arr (mults.toArray.map qnumToJson)),
      ("constraints", Json.arr (cert.constraints.toArray.map constraintToJson)),
      ("lean_definition", Json.str (renderLeanQPNFarkasDef namePrefix basis rows mults))
    ]
  | none =>
    Json.mkObj [
      ("label", Json.str label),
      ("solver", Json.str "exact_rational_bland_simplex"),
      ("verified_by_qpn_checker", Json.bool false),
      ("error", Json.str "LP system is primal feasible or pivot budget exhausted")
    ]

/-! ### Part 3: Coupled Modular + LTE + Mod-8 SAT/LRAT Witness Emitter -/

/-- Extended coupled modular + LTE + mod-8 + cyclotomic CNF instance (8 clauses, 7 vars):
    combines `3 ∣ N`, `11 ∣ N`, `13 ∣ N`, cyclotomic exclusions `11 ∣ σ(3^4)` and
    `13 ∣ σ(3^2)`, mod-8 exclusions `5^2 ‖ N` and `13^2 ‖ N`, and mod-3 LTE rule `7^2 ‖ N`. -/
def extendedCoupledCNF : CNF :=
  [ (1, [⟨0, true⟩]),
    (2, [⟨1, true⟩]),
    (3, [⟨2, true⟩]),
    (4, [⟨3, true⟩, ⟨4, true⟩, ⟨5, true⟩, ⟨6, true⟩]),
    (5, [⟨3, false⟩, ⟨1, false⟩]),
    (6, [⟨4, false⟩]),
    (7, [⟨0, false⟩, ⟨5, false⟩]),
    (8, [⟨6, false⟩]) ]

/-- 3-step LRAT refutation proof for `extendedCoupledCNF`. -/
def extendedCoupledProof : LRATProof :=
  [ .addRUP 9 [⟨3, false⟩] [2, 5],
    .addRUP 10 [⟨5, false⟩] [1, 7],
    .addRUP 11 [] [9, 6, 10, 8, 4] ]

/-! ### Part 4: Pure-Kernel Sanity Theorems for Emitted Witnesses -/

theorem coprime3PairExclOmega9Cert_valid :
    checkFarkasCert coprime3PairExclOmega9Cert = true := by
  decide

theorem coprime15Omega15Cert_valid :
    checkFarkasCert coprime15Omega15Cert = true := by
  decide

theorem extendedCoupledProof_valid :
    checkLRAT extendedCoupledCNF extendedCoupledProof = true := by
  decide

/-! ### Part 5: CLI Entry Point (`lake exe cert-emitter`) -/

def buildSummaryJson : Json :=
  let dynDiv3Ok := (solveQPNFarkasDual div3TailBasis div3TailOmega9Rows).isSome
  let dynTwoPairOk := (solveQPNFarkasDual coprime3PairExclBasis coprime3TwoPairExclRows).isSome
  let cdclMod9 := Search.LRATEmitter.solveAndPruneReflective
    Search.LRATEmitter.coprime3Mod9DualExp2Instance true
  let cdclDiv3 := Search.LRATEmitter.solveAndPruneReflective
    Search.LRATEmitter.div3Div11Div13ValFloorInstance false
  let cdclJson : Array Json :=
    (match cdclMod9 with | some w => #[Search.LRATEmitter.witnessToJson w] | none => #[]) ++
    (match cdclDiv3 with | some w => #[Search.LRATEmitter.witnessToJson w] | none => #[])
  Json.mkObj [
    ("tool", Json.str "cert-emitter"),
    ("farkas_witnesses", Json.arr #[
      farkasCertToJson "div3_tail_omega_ge_8" div3Omega8Cert,
      farkasCertToJson "coprime15_omega_ge_9" coprime15Omega9Cert,
      farkasCertToJson "coprime3_not7_omega_ge_9" coprime21Omega9Cert,
      farkasCertToJson "coprime3_pair_excl_omega_ge_9" coprime3PairExclOmega9Cert,
      farkasCertToJson "coprime15_omega_ge_15" coprime15Omega15Cert
    ]),
    ("solved_qpn_witnesses", Json.arr #[
      solveQPNToJson "div3_tail_omega_ge_9_simplex" "div3TailOmega9Simplex"
        div3TailBasis div3TailOmega9Rows,
      solveQPNToJson "coprime3_two_pair_excl_omega_ge_9_simplex" "coprime3TwoPairSimplex"
        coprime3PairExclBasis coprime3TwoPairExclRows
    ]),
    ("lrat_witnesses", Json.arr #[
      lratCertToJson "coupled_modular_lte_mod8_demo" coupledDemoCNF coupledDemoProof,
      lratCertToJson "extended_coupled_modular_lte_mod8" extendedCoupledCNF extendedCoupledProof
    ]),
    ("cdcl_reflective_lrat_witnesses", Json.arr cdclJson),
    ("all_verified", Json.bool (
      checkFarkasCert div3Omega8Cert &&
      checkFarkasCert coprime15Omega9Cert &&
      checkFarkasCert coprime21Omega9Cert &&
      checkFarkasCert coprime3PairExclOmega9Cert &&
      checkFarkasCert coprime15Omega15Cert &&
      checkQPNFarkasCert div3TailBasis div3TailOmega9Rows div3TailOmega9Mults &&
      checkQPNFarkasCert coprime3PairExclBasis coprime3PairExclOmega9Rows coprime3PairExclOmega9Mults &&
      dynDiv3Ok &&
      dynTwoPairOk &&
      cdclMod9.isSome &&
      cdclDiv3.isSome &&
      checkLRAT coupledDemoCNF coupledDemoProof &&
      checkLRAT extendedCoupledCNF extendedCoupledProof
    ))
  ]

private inductive CliAction where
  | showHelp
  | emitMode (mode : String)
  | emitShards (opts : Search.CertEmitterCli.EmitOptions)
  | solveLrat (opts : Search.CertEmitterCli.EmitOptions)
  deriving Repr

def validModes : List String :=
  [ "summary", "farkas-omega8", "farkas-omega9", "farkas-div3-omega9",
    "farkas-coprime15", "solve-qpn", "emit-lean", "lrat-demo" ]

def usageText : String :=
  "Usage: lake exe cert-emitter [mode | subcommand] [options] [--help]\n" ++
  "Legacy / JSON summary modes:\n" ++
  "  summary             Emit all Farkas-dual LP and LRAT witnesses (default)\n" ++
  "  farkas-omega8       Emit div3 tail omega(N) >= 8 Farkas LP witness\n" ++
  "  farkas-omega9       Emit coprime-to-3 pair-exclusion omega(N) >= 9 Farkas LP witness\n" ++
  "  farkas-div3-omega9  Solve and emit tight div3 tail omega(N) >= 9 Farkas LP witness\n" ++
  "  farkas-coprime15    Emit coprime-to-15 omega(N) >= 15 Farkas LP witness\n" ++
  "  solve-qpn           Dynamically solve multi-pair QPN LP system via exact-rational simplex\n" ++
  "  emit-lean           Emit Lean 4 certificate definitions from exact-rational simplex\n" ++
  "  lrat-demo           Emit coupled modular + LTE + mod-8 LRAT refutation witness\n" ++
  "Native Lean 4 solver & .lean shard generator subcommands:\n" ++
  "  solve-lrat [opts]   Dynamically synthesize and verify SAT/LRAT refutation proofs\n" ++
  "  emit [opts]         Synthesize, self-verify, and emit zero-Mathlib .lean shards + assembly\n" ++
  "    --family <f>          farkas|lrat|bound|sigma-smoothness|smoothness|second-largest|\n" ++
  "                          div3-omega8|div15-omega20|all (default: all)\n" ++
  "    --out-dir <dir>       Output directory for generated .lean shard/assembly files\n" ++
  "    --format <fmt>        lean|json (default: lean for emit, json for solve-lrat)\n" ++
  "    --module-prefix <p>   Lean module prefix for generated imports (default: GeneratedCerts)\n" ++
  "    --bound <N>           Target bound for bound/smoothness/second-largest families\n" ++
  "    --split-depth <D>     Shard-partitioning depth (alias: --shard-budget)\n" ++
  "    --shard-depth <D>     Per-shard tree depth for sigma-smoothness\n" ++
  "    --max-heartbeats <H>  Emitted set_option maxHeartbeats (default: 4000000)\n" ++
  "    --max-rec-depth <R>   Emitted set_option maxRecDepth (default: 4096)\n" ++
  "    --basis <p1,p2,...>   Custom prime basis for farkas LP synthesis\n" ++
  "    --tail-prime <p>      Custom tail lower-bound prime for farkas LP synthesis\n" ++
  "    --omega-cap <k>       Custom omega(N) <= k cap for farkas LP synthesis\n" ++
  "    --pair-excl <a:b>     Add cyclotomic pair exclusion row x_a + x_b <= 1 (repeatable)\n" ++
  "  -h, --help          Show this help message\n"

private def parseArgs : List String → Except String CliAction
  | [] => .ok (.emitMode "summary")
  | "--help" :: _ | "-h" :: _ => .ok .showHelp
  | "emit" :: rest =>
    if rest.contains "--help" || rest.contains "-h" then
      .ok .showHelp
    else
      match Search.CertEmitterCli.parseEmitFlags {} rest with
      | .ok opts => .ok (.emitShards opts)
      | .error e => .error e
  | "solve-lrat" :: rest =>
    if rest.contains "--help" || rest.contains "-h" then
      .ok .showHelp
    else
      match Search.CertEmitterCli.parseEmitFlags { format := "json" } rest with
      | .ok opts => .ok (.solveLrat opts)
      | .error e => .error e
  | [mode] =>
    if validModes.contains mode then
      .ok (.emitMode mode)
    else
      .error s!"Unknown argument: {mode}"
  | mode :: extra :: _ =>
    if validModes.contains mode then
      .error s!"Unexpected argument: {extra}"
    else
      .error s!"Unknown argument: {mode}"

def run (args : List String) : IO UInt32 := do
  let action ← match parseArgs args with
    | .ok a => pure a
    | .error msg =>
      IO.eprintln msg
      IO.eprintln usageText
      return 2
  match action with
  | .showHelp =>
    IO.println usageText
    return 0
  | .emitShards opts =>
    Search.CertEmitterCli.runEmit opts
  | .solveLrat opts =>
    Search.CertEmitterCli.runSolveLrat opts
  | .emitMode mode =>
    if mode == "emit-lean" then
      match solveQPNFarkasDual div3TailBasis div3TailOmega9Rows with
      | some (mults, _) =>
        IO.println (renderLeanQPNFarkasDef "div3TailOmega9Solved"
          div3TailBasis div3TailOmega9Rows mults)
        return 0
      | none =>
        IO.eprintln "ERROR: exact-rational simplex solver failed to find Farkas dual witness"
        return 1
    let out : Lean.Json :=
      match mode with
      | "farkas-omega8" =>
        farkasCertToJson "div3_tail_omega_ge_8"
          UALBF.Certificate.FarkasLP.div3Omega8Cert
      | "farkas-omega9" =>
        farkasCertToJson "coprime3_pair_excl_omega_ge_9"
          coprime3PairExclOmega9Cert
      | "farkas-div3-omega9" =>
        solveQPNToJson "div3_tail_omega_ge_9_simplex" "div3TailOmega9Simplex"
          div3TailBasis div3TailOmega9Rows
      | "farkas-coprime15" =>
        farkasCertToJson "coprime15_omega_ge_15"
          coprime15Omega15Cert
      | "solve-qpn" =>
        solveQPNToJson "coprime3_two_pair_excl_omega_ge_9_simplex" "coprime3TwoPairSimplex"
          coprime3PairExclBasis coprime3TwoPairExclRows
      | "lrat-demo" =>
        lratCertToJson "coupled_modular_lte_mod8_demo"
          UALBF.Certificate.LRATBridge.coupledDemoCNF
          UALBF.Certificate.LRATBridge.coupledDemoProof
      | _ =>
        buildSummaryJson
    IO.println out.pretty
    return 0

end Search.CertEmitter
