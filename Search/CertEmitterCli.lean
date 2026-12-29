import Lean.Data.Json
import Quasiperfect.Kernel.CompressionCore
import Search.SimplexSolver
import Search.LratSolver
import Search.LRATEmitter
import Search.CertSearch
import Search.SmoothnessSearch
import Search.LeanEmitter

/-!
# CLI Subcommand Parser & Multi-Family Dispatch for `cert-emitter` (Non-TCB)

Implements structured subcommand parsing and execution for:
- `emit --family <family> [--out-dir <dir>] [--format lean|json] ...`
- `solve-lrat [--format json|lean] [--out-dir <dir>]`

Every family synthesizes its certificate dynamically in Lean 4, self-verifies
against the exact `Quasiperfect/Kernel/` boolean checker in memory, and only
writes `.lean` shard + assembly modules if every check returns `true` (exiting
non-zero on any synthesis or verification failure, and exit code `2` on invalid
CLI flags).
-/

namespace Search.CertEmitterCli

open Lean
open UALBF.Certificate.FarkasLP
open UALBF.Certificate.LRATBridge
open Search.SimplexSolver
open Search.LratSolver
open Search.CertSearch
open Search.SmoothnessSearch
open Search.LeanEmitter

/-- Parsed options for `cert-emitter emit` and `cert-emitter solve-lrat`. -/
structure EmitOptions where
  family : String := "all"
  outDir : Option System.FilePath := none
  format : String := "lean"
  modulePrefix : String := "GeneratedCerts"
  bound : Option Nat := none
  splitDepth : Option Nat := none
  shardDepth : Option Nat := none
  maxHeartbeats : Nat := 4000000
  maxRecDepth : Nat := 4096
  basis : Option (List Nat) := none
  tailPrime : Option Nat := none
  omegaCap : Option Nat := none
  pairExcls : List (Nat × Nat) := []
  deriving Repr

def validFamilies : List String :=
  [ "farkas", "lrat", "bound", "sigma-smoothness", "smoothness",
    "second-largest", "div3-omega8", "div15-omega20", "all" ]

/-- Parse a comma-separated list of natural numbers (e.g. `3,17,19,23,29,31,37`). -/
def parseNatList (s : String) : Except String (List Nat) :=
  let parts := s.splitOn ","
  parts.foldlM (fun acc tok =>
    match tok.trimAscii.toString.toNat? with
    | some n => .ok (acc ++ [n])
    | none => .error s!"Invalid natural number in list: {tok}") []

/-- Parse a colon-separated pair `a:b` for `--pair-excl`. -/
def parseNatPair (s : String) : Except String (Nat × Nat) :=
  match s.splitOn ":" with
  | [aStr, bStr] =>
    match aStr.trimAscii.toString.toNat?, bStr.trimAscii.toString.toNat? with
    | some a, some b => .ok (a, b)
    | _, _ => .error s!"Invalid pair exclusion indices (expected a:b): {s}"
  | _ => .error s!"Invalid pair exclusion format (expected a:b): {s}"

/-- Total bounded-fuel option parser for `emit` and `solve-lrat` subcommands. -/
def parseEmitFlagsAux : Nat → EmitOptions → List String → Except String EmitOptions
  | 0, _, _ => .error "Too many CLI arguments"
  | _, opts, [] => .ok opts
  | fuel + 1, opts, "--family" :: val :: rest =>
    if validFamilies.contains val then
      parseEmitFlagsAux fuel { opts with family := val } rest
    else
      .error s!"Unknown family '{val}'. Valid families: {", ".intercalate validFamilies}"
  | fuel + 1, opts, "--out-dir" :: val :: rest =>
    parseEmitFlagsAux fuel { opts with outDir := some val } rest
  | fuel + 1, opts, "--format" :: val :: rest =>
    if val == "lean" || val == "json" then
      parseEmitFlagsAux fuel { opts with format := val } rest
    else
      .error s!"Invalid --format '{val}' (expected 'lean' or 'json')"
  | fuel + 1, opts, "--module-prefix" :: val :: rest =>
    if val.isEmpty then .error "--module-prefix cannot be empty"
    else parseEmitFlagsAux fuel { opts with modulePrefix := val } rest
  | fuel + 1, opts, "--bound" :: val :: rest =>
    match val.toNat? with
    | some n => parseEmitFlagsAux fuel { opts with bound := some n } rest
    | none => .error s!"Invalid --bound value: {val}"
  | fuel + 1, opts, "--split-depth" :: val :: rest =>
    match val.toNat? with
    | some n => parseEmitFlagsAux fuel { opts with splitDepth := some n } rest
    | none => .error s!"Invalid --split-depth value: {val}"
  | fuel + 1, opts, "--shard-budget" :: val :: rest =>
    match val.toNat? with
    | some n => parseEmitFlagsAux fuel { opts with splitDepth := some n } rest
    | none => .error s!"Invalid --shard-budget value: {val}"
  | fuel + 1, opts, "--shard-depth" :: val :: rest =>
    match val.toNat? with
    | some n => parseEmitFlagsAux fuel { opts with shardDepth := some n } rest
    | none => .error s!"Invalid --shard-depth value: {val}"
  | fuel + 1, opts, "--max-heartbeats" :: val :: rest =>
    match val.toNat? with
    | some n => parseEmitFlagsAux fuel { opts with maxHeartbeats := n } rest
    | none => .error s!"Invalid --max-heartbeats value: {val}"
  | fuel + 1, opts, "--max-rec-depth" :: val :: rest =>
    match val.toNat? with
    | some n => parseEmitFlagsAux fuel { opts with maxRecDepth := n } rest
    | none => .error s!"Invalid --max-rec-depth value: {val}"
  | fuel + 1, opts, "--basis" :: val :: rest =>
    match parseNatList val with
    | .ok ns => parseEmitFlagsAux fuel { opts with basis := some ns } rest
    | .error e => .error e
  | fuel + 1, opts, "--tail-prime" :: val :: rest =>
    match val.toNat? with
    | some n => parseEmitFlagsAux fuel { opts with tailPrime := some n } rest
    | none => .error s!"Invalid --tail-prime value: {val}"
  | fuel + 1, opts, "--omega-cap" :: val :: rest =>
    match val.toNat? with
    | some n => parseEmitFlagsAux fuel { opts with omegaCap := some n } rest
    | none => .error s!"Invalid --omega-cap value: {val}"
  | fuel + 1, opts, "--pair-excl" :: val :: rest =>
    match parseNatPair val with
    | .ok pair => parseEmitFlagsAux fuel { opts with pairExcls := opts.pairExcls ++ [pair] } rest
    | .error e => .error e
  | _, _, flag :: _ =>
    .error s!"Unknown or incomplete option: {flag}"

def parseEmitFlags (initOpts : EmitOptions) (args : List String) : Except String EmitOptions :=
  parseEmitFlagsAux 64 initOpts args

/-- Synthesize and format a single family into self-verified `EmittedFile`s. -/
def synthesizeFamily (cfg : EmitConfig) (opts : EmitOptions) (fam : String) :
    Except String (List EmittedFile) :=
  match fam with
  | "farkas" =>
    let basis := opts.basis.getD div3TailBasis
    let tailP := opts.tailPrime.getD 41
    let k := opts.omegaCap.getD 8
    let baseRows := buildOmegaQPNRows basis tailP k
    let rows := baseRows ++ opts.pairExcls.map (fun (a, b) => QPNLinearRow.pairExclusion a b)
    match solveQPNFarkasDual basis rows with
    | none => .error "Farkas LP simplex solver failed or certificate failed checkQPNFarkasCert"
    | some (mults, _) =>
      if checkQPNFarkasCert basis rows mults then
        .ok [emitFarkasModule cfg "FarkasGenCert" "farkasGen" basis rows mults]
      else
        .error "Farkas LP self-verification failed"
  | "lrat" =>
    match Search.LRATEmitter.solveAndPruneReflective
        Search.LRATEmitter.coprime3Mod9DualExp2Instance true with
    | none => .error "CDCL LRAT solver failed to synthesize a checkLRAT-verified proof"
    | some w =>
      if checkQPNClauseRules w.atoms w.assumptions w.cnf w.rules && checkLRAT w.cnf w.proof then
        .ok [emitLratModule cfg "LratGenCert" "lratGen" w.cnf w.proof]
      else
        .error "LRAT self-verification failed"
  | "bound" =>
    let bnd := opts.bound.getD (10 ^ 4)
    let depth := opts.splitDepth.getD 2
    match synthesizeBoundBundle bnd depth with
    | none => .error s!"Bound search failed or failed checkShardTree/checkSkeletonNode for B={bnd}"
    | some bundle => .ok (emitBoundBundle cfg "BoundGenCert" bundle)
  | "sigma-smoothness" =>
    let totalD := opts.splitDepth.getD 4
    let shD := opts.shardDepth.getD 2
    match synthesizeSigmaSmoothnessBundle UALBF.QPN.SigmaSmoothness281.R281 17 totalD shD [3, 5, 7, 11, 13] with
    | none => .error "SigmaSmoothness shard synthesis failed checkOddTree"
    | some bundle => .ok (emitSigmaSmoothnessBundle cfg "SigmaSmoothnessGenCert" bundle)
  | "smoothness" =>
    let bndB := opts.bound.getD 23
    let depth := opts.splitDepth.getD 2
    match synthesizeSmoothnessBundle bndB depth 10 with
    | none => .error s!"SmoothnessStraddle synthesis failed for B={bndB}"
    | some bundle => .ok (emitSmoothnessBundle cfg "SmoothnessGenCert" bundle)
  | "second-largest" =>
    let bndB := opts.bound.getD 23
    let depth := opts.splitDepth.getD 2
    match synthesizeSecondLargestBundle bndB 97 192 97 depth 10 with
    | none => .error s!"SecondLargest synthesis failed for B={bndB}"
    | some bundle => .ok (emitSecondLargestBundle cfg "SecondLargestGenCert" bundle)
  | "div3-omega8" =>
    let depth := opts.splitDepth.getD 1
    match synthesizeDiv3Omega8Bundle defaultDiv3RootState true depth 8 with
    | none => .error "Div3Omega8 synthesis failed checkConditionalShardTree/checkConditionalSkeletonNode"
    | some bundle => .ok (emitDiv3Omega8Bundle cfg "Div3Omega8GenCert" bundle)
  | "div15-omega20" =>
    match synthesizeDiv15Omega20Bundle [473, 479, 497, 503] with
    | none => .error "Div15Omega20 synthesis failed checkDiv15Omega20"
    | some bundle => .ok (emitDiv15Omega20Bundle cfg "Div15Omega20GenCert" bundle)
  | other => .error s!"Unknown family: {other}"

/-- Execute the `emit` subcommand. -/
def runEmit (opts : EmitOptions) : IO UInt32 := do
  let cfg : EmitConfig := {
    modulePrefix := opts.modulePrefix
    maxRecDepth := opts.maxRecDepth
    maxHeartbeats := opts.maxHeartbeats
  }
  let families : List String :=
    if opts.family == "all" then
      [ "farkas", "lrat", "bound", "sigma-smoothness",
        "smoothness", "second-largest", "div3-omega8", "div15-omega20" ]
    else
      [ opts.family ]
  let mut allFiles : List EmittedFile := []
  for fam in families do
    match synthesizeFamily cfg opts fam with
    | .error msg =>
      IO.eprintln s!"ERROR [{fam}]: {msg}"
      return 1
    | .ok fs =>
      allFiles := allFiles ++ fs
  match opts.outDir with
  | some dir =>
    writeEmittedFiles dir allFiles
    let summary := Json.mkObj [
      ("tool", Json.str "cert-emitter"),
      ("command", Json.str "emit"),
      ("family", Json.str opts.family),
      ("out_dir", Json.str dir.toString),
      ("module_prefix", Json.str opts.modulePrefix),
      ("verified_in_memory", Json.bool true),
      ("file_count", Json.num allFiles.length),
      ("files", Json.arr (allFiles.toArray.map EmittedFile.toJson))
    ]
    IO.println summary.pretty
    return 0
  | none =>
    if opts.format == "json" then
      let summary := Json.mkObj [
        ("tool", Json.str "cert-emitter"),
        ("command", Json.str "emit"),
        ("family", Json.str opts.family),
        ("verified_in_memory", Json.bool true),
        ("file_count", Json.num allFiles.length),
        ("files", Json.arr (allFiles.toArray.map EmittedFile.toJson))
      ]
      IO.println summary.pretty
      return 0
    else
      for f in allFiles do
        IO.println s!"-- === {f.fileName} ==="
        IO.print f.content
      return 0

/-- Execute the `solve-lrat` subcommand. -/
def runSolveLrat (opts : EmitOptions) : IO UInt32 := do
  let inst := buildCoupledQpnInstance "coupled_qpn_dynamic" true [5, 13] [7, 19]
  match solveLRAT inst.cnf, solveLRAT branchingCoupledCNF,
      Search.LRATEmitter.solveAndPruneReflective
        Search.LRATEmitter.coprime3Mod9DualExp2Instance true,
      Search.LRATEmitter.solveAndPruneReflective
        Search.LRATEmitter.div3Div11Div13ValFloorInstance false with
  | some p1, some p2, some w1, some w2 =>
    if !(checkLRAT inst.cnf p1 && checkLRAT branchingCoupledCNF p2 &&
        checkLRAT w1.cnf w1.proof && checkLRAT w2.cnf w2.proof) then
      IO.eprintln "ERROR: synthesized LRAT proof failed checkLRAT"
      return 1
    if opts.format == "lean" || opts.outDir.isSome then
      let cfg : EmitConfig := {
        modulePrefix := opts.modulePrefix
        maxRecDepth := opts.maxRecDepth
        maxHeartbeats := opts.maxHeartbeats
      }
      let f1 := emitLratModule cfg "LratCoupledCert" "lratCoupled" w1.cnf w1.proof
      let f2 := emitLratModule cfg "LratBranchingCert" "lratBranching" branchingCoupledCNF p2
      match opts.outDir with
      | some dir =>
        writeEmittedFiles dir [f1, f2]
        let out := Json.mkObj [
          ("tool", Json.str "cert-emitter"),
          ("command", Json.str "solve-lrat"),
          ("out_dir", Json.str dir.toString),
          ("verified_by_kernel_checker", Json.bool true),
          ("files", Json.arr #[f1.toJson, f2.toJson])
        ]
        IO.println out.pretty
        return 0
      | none =>
        IO.print f1.content
        return 0
    else
      let out := Json.mkObj [
        ("tool", Json.str "cert-emitter"),
        ("command", Json.str "solve-lrat"),
        ("solver", Json.str "native_cdcl_1uip_rat_lrat"),
        ("coupled_qpn_steps", Json.num p1.length),
        ("branching_sat_steps", Json.num p2.length),
        ("reflective_frontiers", Json.arr #[
          Search.LRATEmitter.witnessToJson w1,
          Search.LRATEmitter.witnessToJson w2
        ]),
        ("verified_by_kernel_checker", Json.bool true)
      ]
      IO.println out.pretty
      return 0
  | _, _, _, _ =>
    IO.eprintln "ERROR: native SAT/LRAT synthesizer failed to refute instance"
    return 1

end Search.CertEmitterCli
