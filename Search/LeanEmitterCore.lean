import Lean.Data.Json
import Quasiperfect.Kernel.CompressionCore
import Quasiperfect.Kernel.Core
import Quasiperfect.Kernel.SmoothnessStraddleCore
import Quasiperfect.Kernel.SecondLargestCore
import Quasiperfect.Kernel.Div3Omega8Core

/-!
# Deterministic `.lean` Term Renderers & Disk Writer (Non-TCB)

Shared configuration, emitted-file metadata, pure-`Init` term renderers, and
file writer used by `Search.LeanEmitter`.
-/

namespace Search.LeanEmitter

open Lean
open UALBF.Certificate
open UALBF.Certificate.LRATBridge
open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest
open UALBF.QPN.Div3Omega8

/-- Configuration for `.lean` shard and assembly emission. -/
structure EmitConfig where
  modulePrefix : String := "GeneratedCerts"
  maxRecDepth : Nat := 4096
  maxHeartbeats : Nat := 4000000
  deriving Repr

/-- A single deterministic `.lean` file ready to be written to disk. -/
structure EmittedFile where
  fileName : String
  moduleName : String
  theorems : List String
  content : String
  deriving Repr

def EmittedFile.toJson (f : EmittedFile) : Json :=
  Json.mkObj [
    ("file_name", Json.str f.fileName),
    ("module_name", Json.str f.moduleName),
    ("theorems", Json.arr (f.theorems.toArray.map Json.str)),
    ("bytes", Json.num f.content.utf8ByteSize)
  ]

/-! ### Primitive Term Renderers -/

def renderNatList (xs : List Nat) : String :=
  "[" ++ ", ".intercalate (xs.map toString) ++ "]"

def renderBool (b : Bool) : String :=
  if b then "true" else "false"

def renderNatPairList (xs : List (Nat × Nat)) : String :=
  "[" ++ ", ".intercalate (xs.map fun (a, b) => s!"({a}, {b})") ++ "]"

def renderOptionNat : Option Nat → String
  | none => "none"
  | some n => s!"some {n}"

def renderLit (l : Lit) : String :=
  s!"⟨{l.var}, {renderBool l.pos}⟩"

def renderClause (c : Clause) : String :=
  "[" ++ ", ".intercalate (c.map renderLit) ++ "]"

def renderCNF (db : CNF) : String :=
  let rows := db.map fun (cid, c) => s!"({cid}, {renderClause c})"
  "[\n    " ++ ",\n    ".intercalate rows ++ "\n  ]"

def renderRatHints (rs : List (Nat × List Nat)) : String :=
  "[" ++ ", ".intercalate (rs.map fun (cid, hs) => s!"({cid}, {renderNatList hs})") ++ "]"

def renderLRATStep : LRATStep → String
  | .addRUP id c hints => s!".addRUP {id} {renderClause c} {renderNatList hints}"
  | .addRAT id piv c rupHs ratHs =>
    s!".addRAT {id} {renderLit piv} {renderClause c} {renderNatList rupHs} {renderRatHints ratHs}"
  | .delClauses ids => s!".delClauses {renderNatList ids}"

def renderLRATProof (proof : LRATProof) : String :=
  let rows := proof.map renderLRATStep
  "[\n    " ++ ",\n    ".intercalate rows ++ "\n  ]"

def renderLeafReason : UALBF.Certificate.LeafReason → String
  | .targetBound => ".targetBound"
  | .sieveMod8 p e q _ => s!"(.sieveMod8 {p} {e} {q})"
  | .sieveMod3 p e => s!"(.sieveMod3 {p} {e})"
  | .sieveMod5 p e => s!"(.sieveMod5 {p} {e})"
  | .touchardMod24 _ => ".touchardMod24"
  | .touchardMod72 _ => ".touchardMod72"
  | .mod5Reachability _ => ".mod5Reachability"
  | .specialFactorParity _ => ".specialFactorParity"
  | .mod16Conservation _ => ".mod16Conservation"
  | .prasadSunitha lim cs => s!"(.prasadSunitha {lim} {renderNatList cs})"
  | .eulerCeiling => ".eulerCeiling"
  | .coprime3Omega8 lim cs => s!"(.coprime3Omega8 {lim} {renderNatList cs})"
  | .div3Omega7 lim cs => s!"(.div3Omega7 {lim} {renderNatList cs})"
  | .mod8ExpBound p e => s!"(.mod8ExpBound {p} {e})"
  | .suffixCongruence => ".suffixCongruence"
  | .directCheck _ => ".directCheck"
  | .abundancyOverflow => ".abundancyOverflow"
  | .abundancyStarvation k => s!"(.abundancyStarvation {k})"
  | .abundancyTailBound k => s!"(.abundancyTailBound {k})"
  | .prefixSigmaCoprime d => s!"(.prefixSigmaCoprime {d})"
  | .lastPrimeDiscriminant => ".lastPrimeDiscriminant"
  | .singlePrimeQuadratic => ".singlePrimeQuadratic"
  | .twoPrimeTerminal pMax => s!"(.twoPrimeTerminal {pMax})"
  | .omegaCeiling lim cs => s!"(.omegaCeiling {lim} {renderNatList cs})"
  | .cofactorPowDvd p e _ => s!"(.cofactorPowDvd {p} {e})"
  | .compression _ => "(.compression (.farkas { basis := [], rows := [], multipliers := [] }))"
  | .unsound s => s!"(.unsound \"{s}\")"

def renderBranchCtx (ctx : BranchCtx) : String :=
  "  { exactVals := " ++ renderNatPairList ctx.exactVals ++ "\n" ++
  s!"    prefixProd := {ctx.prefixProd}\n" ++
  s!"    sigmaPrefix := {ctx.sigmaPrefix}\n" ++
  "    excluded := " ++ renderNatList ctx.excluded ++ "\n" ++
  "    higherDivs := " ++ renderNatPairList ctx.higherDivs ++ "\n" ++
  s!"    minPrime := {ctx.minPrime}\n" ++
  "    fixedSuffix := " ++ renderOptionNat ctx.fixedSuffix ++ " }"

def renderCertTreeAux : Nat → CertTree → String
  | 0, _ => "(.leaf .targetBound)"
  | fuel + 1, t =>
    match t with
    | UALBF.Kernel.RefutationTree.leaf r =>
      s!"(CertTree.leaf {renderLeafReason r})"
    | UALBF.Kernel.RefutationTree.shardRef sid =>
      s!"(CertTree.shardRef \"{sid}\")"
    | UALBF.Kernel.RefutationTree.splitPrimePower p e nd eq hi _ =>
      s!"(CertTree.splitPrimePower {p} {e} {renderCertTreeAux fuel nd} {renderCertTreeAux fuel eq} {renderCertTreeAux fuel hi})"
    | UALBF.Kernel.RefutationTree.splitMinPrime pMax noMore ch tail =>
      let chStr := "[" ++ ", ".intercalate (ch.map fun (p, c) =>
        s!"({p}, {renderCertTreeAux fuel c})") ++ "]"
      s!"(CertTree.splitMinPrime {pMax} {renderCertTreeAux fuel noMore} {chStr} {renderCertTreeAux fuel tail})"
    | _ => "(CertTree.leaf .targetBound)"

def renderExpWitness : UALBF.QPN.ReflectiveCertCore.ExpWitness → String
  | .mod8 => "ExpWitness.mod8"
  | .mod3 => "ExpWitness.mod3"
  | .cattaneo r => s!"(ExpWitness.cattaneo {r})"
  | .coprime q => s!"(ExpWitness.coprime {q})"
  | .cyclotomic a b => s!"(ExpWitness.cyclotomic {a} {b})"
  | .certifiedPrime _ _ => "ExpWitness.mod8"

def renderSmoothnessExpWitness : UALBF.QPN.ReflectiveCertCore.ExpWitness → String
  | .mod8 => "ExpWitness.mod8"
  | .mod3 => "ExpWitness.mod3"
  | .cattaneo r => s!"(ExpWitness.primeMod8 {r})"
  | .coprime q => s!"(ExpWitness.coprime {q})"
  | .cyclotomic a b => s!"(UALBF.QPN.ReflectiveCertCore.ExpWitness.cyclotomic {a} {b})"
  | .certifiedPrime _ _ => "ExpWitness.mod8"

def renderExpWitList (ws : List UALBF.QPN.ReflectiveCertCore.ExpWitness) : String :=
  "[" ++ ", ".intercalate (ws.map renderSmoothnessExpWitness) ++ "]"

def renderInitExps (xs : List (Nat × List UALBF.QPN.ReflectiveCertCore.ExpWitness)) : String :=
  "[" ++ ", ".intercalate (xs.map fun (e, ws) => s!"({e}, {renderExpWitList ws})") ++ "]"

def renderStraddleTreeAux : Nat → StraddleTree → String
  | 0, _ => "StraddleTree.starve"
  | fuel + 1, t =>
    match t with
    | .leaf .straddleStarve => "StraddleTree.starve"
    | .leaf .straddleOverflow => "StraddleTree.overflow"
    | .leaf .omegaCeiling => "StraddleTree.omegaCeiling"
    | .leaf (.cofactorPowDvd idx) => s!"(StraddleTree.cofactorPowDvd {idx})"
    | .splitExpGap idx nextE wits lo hi =>
      s!"(StraddleTree.split {idx} {nextE} {renderExpWitList wits} {renderStraddleTreeAux fuel lo} {renderStraddleTreeAux fuel hi})"
    | _ => "StraddleTree.starve"

def renderSecondLargestTreeAux : Nat → SecondLargestTree → String
  | 0, _ => "SecondLargestTree.starve"
  | fuel + 1, t =>
    match t with
    | .leaf .secondLargestStarve => "SecondLargestTree.starve"
    | .leaf .secondLargestOverflow => "SecondLargestTree.overflow"
    | .leaf .omegaCeiling => "SecondLargestTree.omegaCeiling"
    | .leaf (.cofactorPowDvd idx) => s!"(SecondLargestTree.cofactorPowDvd {idx})"
    | .splitExpGap idx nextE wits lo hi =>
      s!"(SecondLargestTree.split {idx} {nextE} {renderExpWitList wits} {renderSecondLargestTreeAux fuel lo} {renderSecondLargestTreeAux fuel hi})"
    | _ => "SecondLargestTree.starve"

def renderBTreeAux {α : Type} (emptyName : String) (renderVal : α → String) :
    Nat → NumberTheory.ReflectivePrimitives.BTree α → String
  | 0, _ => emptyName
  | _, .empty => emptyName
  | fuel + 1, .node k v l r =>
    s!"(BTree.node {k} ({renderVal v}) {renderBTreeAux emptyName renderVal fuel l} {renderBTreeAux emptyName renderVal fuel r})"

def renderShardState (st : ShardState) : String :=
  "  { restPrimes := " ++ renderNatList st.restPrimes ++ ",\n" ++
  "    chosen := " ++ renderNatList st.chosen ++ ",\n" ++
  s!"    has3 := {renderBool st.has3},\n" ++
  s!"    has5 := {renderBool st.has5},\n" ++
  s!"    v3Fixed4 := {renderBool st.v3Fixed4},\n" ++
  s!"    v7Fixed2 := {renderBool st.v7Fixed2},\n" ++
  s!"    count := {st.count},\n" ++
  s!"    eNum := {st.eNum},\n" ++
  s!"    eDen := {st.eDen},\n" ++
  s!"    uNum := {st.uNum},\n" ++
  s!"    uDen := {st.uDen},\n" ++
  s!"    lNum := {st.lNum},\n" ++
  s!"    lDen := {st.lDen},\n" ++
  s!"    mask := {st.mask},\n" ++
  s!"    bit := {st.bit} }"

def renderEntry (e : UALBF.QPN.ReflectiveCertCore.Entry) : String :=
  s!"\{ p := {e.p}, e := {e.e}, fixed := {renderBool e.fixed} }"

def renderPartitionState (st : PartitionState) : String :=
  let es := "[" ++ ", ".intercalate (st.entries.map renderEntry) ++ "]"
  s!"  \{ entries := {es}, lastP := {st.lastP}, rem := {st.rem} }"

def renderDiv3LeafReason : UALBF.QPN.Div3Omega8.OmegaLeafReason → String
  | .abundant => "LeafReason.abundant"
  | .abundancyStarvation qs T => s!"(LeafReason.abundancyStarvation {renderNatList qs} {T})"
  | .tailStarvation => "LeafReason.tailStarvation"
  | .mod8Exp idx => s!"(LeafReason.mod8Exp {idx})"
  | .mod3Exp idx => s!"(LeafReason.mod3Exp {idx})"
  | .minExpMod idx => s!"(LeafReason.minExpMod {idx})"
  | .cattaneoPrime idx q => s!"(LeafReason.cattaneoPrime {idx} {q})"
  | .coprime idx q => s!"(LeafReason.coprime {idx} {q})"
  | .touchardMod24 => "LeafReason.touchardMod24"
  | .oddSpecialFactors => "LeafReason.oddSpecialFactors"
  | .eulerCeiling => "LeafReason.eulerCeiling"
  | .omegaCeiling => "LeafReason.omegaCeiling"
  | .cofactorPowDvd idx => s!"(LeafReason.cofactorPowDvd {idx})"

def renderDiv3CertAux : Nat → Div3Cert → String
  | 0, _ => "(Div3Cert.leaf LeafReason.abundant)"
  | fuel + 1, t =>
    match t with
    | UALBF.Kernel.RefutationTree.leaf (.div3Leaf r) =>
      s!"(Div3Cert.leaf {renderDiv3LeafReason r})"
    | UALBF.Kernel.RefutationTree.leaf .assumeNotFermatHighExp =>
      "Div3Cert.assumeNotFermatHighExp"
    | UALBF.Kernel.RefutationTree.shardRef sid =>
      s!"(Div3Cert.shardRef \"{sid}\")"
    | UALBF.Kernel.RefutationTree.branchNext ps T cTail =>
      let psStr := "[" ++ ", ".intercalate (ps.map fun (p, eInit, wits, child) =>
        let wStr := "[" ++ ", ".intercalate (wits.map fun (k, w) =>
          s!"({k}, {renderExpWitness w})") ++ "]"
        s!"({p}, {eInit}, {wStr}, {renderDiv3CertAux fuel child})") ++ "]"
      s!"(Div3Cert.branchNext {psStr} {T} {renderDiv3CertAux fuel cTail})"
    | _ => "(Div3Cert.leaf LeafReason.abundant)"

/-- Write a list of `EmittedFile`s into `outDir`, creating parent directories as needed. -/
def writeEmittedFiles (outDir : System.FilePath) (files : List EmittedFile) : IO Unit := do
  IO.FS.createDirAll outDir
  for f in files do
    let path := outDir / f.fileName
    IO.FS.writeFile path f.content

end Search.LeanEmitter
