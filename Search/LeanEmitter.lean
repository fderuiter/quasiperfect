import Search.SimplexSolver
import Search.LratSolver
import Search.CertSearch
import Search.SmoothnessSearch
import Search.LeanEmitterCore

/-!
# Deterministic Zero-Mathlib `.lean` Shard & Assembly Emitter (Non-TCB)

Formats self-verified certificates across all active `QuasiperfectCerts/` families
into deterministic, Mathlib-free `.lean` shard and assembly modules that compile
cleanly under `-DwarningAsError=true` using pure-kernel `rfl` or `by decide`.

Supported families:
- `farkas`: `Quasiperfect.Kernel.CompressionCore` (`checkQPNFarkasCert`)
- `lrat`: `Quasiperfect.Kernel.CompressionCore` (`checkLRAT`)
- `bound`: `Quasiperfect.Kernel.Core` (`checkShardTree`, `checkSkeletonNode`)
- `sigma-smoothness`: `Quasiperfect.Kernel.SigmaSmoothnessCore` (`checkOddTree`)
- `smoothness`: `Quasiperfect.Kernel.SmoothnessStraddleCore` (`checkSmoothnessShard`)
- `second-largest`: `Quasiperfect.Kernel.SecondLargestCore` (`checkSecondLargestShard`)
- `div3-omega8`: `Quasiperfect.Kernel.Div3Omega8Core` (`checkConditionalShardTree`)
- `div15-omega20`: `Quasiperfect.Kernel.Div15Omega20Core` (`checkDiv15Omega20`)

All formatters are strictly total (zero `partial`, zero `unsafe`, zero `sorry`).
-/

namespace Search.LeanEmitter

open UALBF.Certificate
open UALBF.Certificate.FarkasLP
open UALBF.Certificate.LRATBridge
open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest
open UALBF.QPN.Div3Omega8
open UALBF.QPN.Div15Omega20
open Search.SimplexSolver
open Search.CertSearch
open Search.SmoothnessSearch

/-! ### Per-Family `.lean` Module Emitters -/

/-- Emit a standalone zero-Mathlib Farkas LP `.lean` certificate module. -/
def emitFarkasModule (cfg : EmitConfig) (stem namePrefix : String)
    (basis : List Nat) (rows : List QPNLinearRow) (mults : List QNum) : EmittedFile :=
  let modName := s!"{cfg.modulePrefix}.{stem}"
  let ns := s!"UALBF.Generated.{stem}"
  let body :=
    "import Quasiperfect.Kernel.CompressionCore\n" ++
    "/-! Auto-generated zero-Mathlib Farkas-dual LP certificate.\n" ++
    "    Verified strictly by Lean 4 kernel `decide` (zero `sorry`, zero `native_decide`). -/\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open UALBF.Certificate.FarkasLP\n\n" ++
    s!"set_option maxRecDepth {cfg.maxRecDepth}\n" ++
    s!"set_option maxHeartbeats {cfg.maxHeartbeats}\n\n" ++
    renderLeanQPNFarkasDef namePrefix basis rows mults ++ "\n" ++
    s!"end {ns}\n"
  { fileName := s!"{stem}.lean"
    moduleName := modName
    theorems := [s!"{ns}.{namePrefix}_cert_valid"]
    content := body }

/-- Emit a standalone zero-Mathlib LRAT refutation `.lean` certificate module. -/
def emitLratModule (cfg : EmitConfig) (stem namePrefix : String)
    (db : CNF) (proof : LRATProof) : EmittedFile :=
  let modName := s!"{cfg.modulePrefix}.{stem}"
  let ns := s!"UALBF.Generated.{stem}"
  let body :=
    "import Quasiperfect.Kernel.CompressionCore\n" ++
    "/-! Auto-generated zero-Mathlib SAT/LRAT refutation certificate.\n" ++
    "    Verified strictly by Lean 4 kernel `decide` (zero `sorry`, zero `native_decide`). -/\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open UALBF.Certificate.LRATBridge\n\n" ++
    s!"set_option maxRecDepth {cfg.maxRecDepth}\n" ++
    s!"set_option maxHeartbeats {cfg.maxHeartbeats}\n\n" ++
    s!"def {namePrefix}CNF : CNF :=\n  {renderCNF db}\n\n" ++
    s!"def {namePrefix}Proof : LRATProof :=\n  {renderLRATProof proof}\n\n" ++
    s!"theorem {namePrefix}_lrat_valid :\n" ++
    s!"    checkLRAT {namePrefix}CNF {namePrefix}Proof = true := by\n" ++
    "  decide\n\n" ++
    s!"end {ns}\n"
  { fileName := s!"{stem}.lean"
    moduleName := modName
    theorems := [s!"{ns}.{namePrefix}_lrat_valid"]
    content := body }

/-- Emit zero-Mathlib shard `.lean` files and assembly `.lean` file for `BoundBundle`. -/
def emitBoundBundle (cfg : EmitConfig) (stem : String) (b : BoundBundle) : List EmittedFile :=
  let shardFiles : List EmittedFile := (List.range b.shards.length).zipWith (fun i sh =>
    let shStem := s!"{stem}Shard{i}"
    let ns := s!"UALBF.Generated.{shStem}"
    let content :=
      "import Quasiperfect.Kernel.Core\n" ++
      s!"/-! Auto-generated pure-kernel certificate shard `{sh.shardId}` for `N ≤ {b.bound}`.\n" ++
      "    Zero Mathlib imports; verified strictly by Lean 4 kernel `decide`. -/\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open UALBF.Certificate\n\n" ++
      s!"set_option maxRecDepth {cfg.maxRecDepth}\n" ++
      s!"set_option maxHeartbeats {cfg.maxHeartbeats}\n\n" ++
      "def shardCtx : BranchCtx :=\n" ++ renderBranchCtx sh.ctx ++ "\n\n" ++
      "def shardTree : CertTree :=\n  " ++ renderCertTreeAux 64 sh.tree ++ "\n\n" ++
      s!"theorem shard_ok : checkShardTree shardTree shardCtx {b.bound} = true := by\n" ++
      "  decide\n\n" ++
      s!"end {ns}\n"
    { fileName := s!"{shStem}.lean"
      moduleName := s!"{cfg.modulePrefix}.{shStem}"
      theorems := [s!"{ns}.shard_ok"]
      content := content }) b.shards
  let asmNs := s!"UALBF.Generated.{stem}"
  let imports := "import Quasiperfect.Kernel.Core\n" ++
    String.intercalate "\n" ((List.range b.shards.length).map fun i =>
      s!"import {cfg.modulePrefix}.{stem}Shard{i}") ++ "\n"
  let specEntries := (List.range b.shards.length).zipWith (fun i sh =>
    let shNs := s!"UALBF.Generated.{stem}Shard{i}"
    "    { shardId := \"" ++ sh.shardId ++ "\"\n" ++
    s!"      file := \"{stem}Shard{i}.lean\"\n" ++
    "      sha256 := \"\"\n" ++
    s!"      expectedCtx := {shNs}.shardCtx }") b.shards
  let mapArms := (List.range b.shards.length).zipWith (fun i sh =>
    let shNs := s!"UALBF.Generated.{stem}Shard{i}"
    s!"  | \"{sh.shardId}\" => some {shNs}.shardTree") b.shards
  let asmContent :=
    imports ++
    s!"/-! Auto-generated pure-kernel sharded certificate assembly for `N ≤ {b.bound}`.\n" ++
    "    Zero Mathlib imports; verified strictly by Lean 4 kernel `decide`. -/\n\n" ++
    s!"namespace {asmNs}\n\n" ++
    "open UALBF.Certificate\n\n" ++
    s!"set_option maxRecDepth {cfg.maxRecDepth}\n" ++
    s!"set_option maxHeartbeats {cfg.maxHeartbeats}\n\n" ++
    "def skeleton : CertTree :=\n  " ++ renderCertTreeAux 64 b.skeleton ++ "\n\n" ++
    "def shardSpecs : List ShardSpec :=\n  [\n" ++
    ",\n".intercalate specEntries ++ "\n  ]\n\n" ++
    "def shardMap : String → Option CertTree\n" ++
    "\n".intercalate mapArms ++ "\n" ++
    "  | _ => none\n\n" ++
    "theorem skeleton_ok :\n" ++
    s!"    checkSkeletonNode skeleton BranchCtx.root {b.bound} shardSpecs = true := by\n" ++
    "  decide\n\n" ++
    s!"end {asmNs}\n"
  let asmFile : EmittedFile := {
    fileName := s!"{stem}Assembly.lean"
    moduleName := s!"{cfg.modulePrefix}.{stem}Assembly"
    theorems := [s!"{asmNs}.skeleton_ok"]
    content := asmContent
  }
  shardFiles ++ [asmFile]

/-- Emit zero-Mathlib shard `.lean` files and assembly `.lean` file for `SigmaSmoothnessBundle`. -/
def emitSigmaSmoothnessBundle (cfg : EmitConfig) (stem : String)
    (b : SigmaSmoothnessBundle) : List EmittedFile :=
  let rsStr := renderNatList b.rs
  let ns := s!"UALBF.Generated.{stem}"
  let shardFiles : List EmittedFile := b.shards.map fun sh =>
    let shStem := s!"{stem}Shard{sh.index}"
    let smallThm :=
      if sh.index == 0 && !b.smallPrefix.isEmpty then
        let checks := " &&\n     ".intercalate (b.smallPrefix.map fun p =>
          s!"checkOddCandidate {rsStr} {p}")
        s!"theorem shard0_small_ok :\n    ({checks}) = true := rfl\n\n"
      else ""
    let thms :=
      if sh.index == 0 && !b.smallPrefix.isEmpty then
        [s!"{ns}.shard0_small_ok", s!"{ns}.shard{sh.index}_ok"]
      else
        [s!"{ns}.shard{sh.index}_ok"]
    let content :=
      "import Quasiperfect.Kernel.SigmaSmoothnessCore\n" ++
      s!"/-! Auto-generated pure-kernel SigmaSmoothness shard `{sh.index}` (`lo = {sh.lo}`, `depth = {sh.depth}`).\n" ++
      "    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open UALBF.QPN.SigmaSmoothness281\n\n" ++
      s!"set_option maxRecDepth {cfg.maxRecDepth}\n" ++
      s!"set_option maxHeartbeats {cfg.maxHeartbeats}\n\n" ++
      smallThm ++
      s!"theorem shard{sh.index}_ok : checkOddTree {rsStr} {sh.lo} {sh.depth} = true := rfl\n\n" ++
      s!"end {ns}\n"
    { fileName := s!"{shStem}.lean"
      moduleName := s!"{cfg.modulePrefix}.{shStem}"
      theorems := thms
      content := content }
  let imports := "import Quasiperfect.Kernel.SigmaSmoothnessCore\n" ++
    String.intercalate "\n" (b.shards.map fun sh =>
      s!"import {cfg.modulePrefix}.{stem}Shard{sh.index}") ++ "\n"
  let asmBody :=
    imports ++
    s!"/-! Auto-generated pure-kernel assembly of `{b.shards.length}` SigmaSmoothness shards.\n" ++
    "    Zero Mathlib imports; verified strictly by Lean 4 kernel reduction. -/\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open UALBF.QPN.SigmaSmoothness281\n\n" ++
    "theorem all_shards_ok :\n    (" ++
    " &&\n     ".intercalate (b.shards.map fun sh =>
      s!"checkOddTree {rsStr} {sh.lo} {sh.depth}") ++
    ") = true := by\n" ++
    "  rw [" ++ ", ".intercalate (b.shards.map fun sh => s!"shard{sh.index}_ok") ++ "]\n" ++
    "  rfl\n\n" ++
    s!"end {ns}\n"
  shardFiles ++ [{
    fileName := s!"{stem}Assembly.lean"
    moduleName := s!"{cfg.modulePrefix}.{stem}Assembly"
    theorems := [s!"{ns}.all_shards_ok"]
    content := asmBody
  }]

/-- Emit zero-Mathlib shard `.lean` files and assembly `.lean` file for `SmoothnessBundle`. -/
def emitSmoothnessBundle (cfg : EmitConfig) (stem : String)
    (b : SmoothnessBundle) : List EmittedFile :=
  let ns := s!"UALBF.Generated.{stem}"
  let renderLeaf (sc : SubsetStraddleCert) : String :=
    "SubsetStraddleCert.mk " ++ renderInitExps sc.initExps ++ " " ++ renderStraddleTreeAux 32 sc.tree
  let shardFiles : List EmittedFile := b.shards.map fun sh =>
    let shStem := s!"{stem}Shard{sh.shardId}"
    let certsExpr := renderBTreeAux "(@BTree.empty SubsetStraddleCert)" renderLeaf 64 sh.certs
    let content :=
      "import Quasiperfect.Kernel.SmoothnessStraddleCore\n" ++
      s!"/-! Auto-generated pure-kernel smoothness-straddle shard `{sh.shardId}` (`B = {b.boundB}`, `{sh.leafCount}` leaves).\n" ++
      "    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open UALBF.QPN.SmoothnessStraddle\n\n" ++
      s!"set_option maxRecDepth {cfg.maxRecDepth}\n" ++
      s!"set_option maxHeartbeats {cfg.maxHeartbeats}\n\n" ++
      s!"def shard{sh.shardId}State : ShardState :=\n" ++ renderShardState sh.state ++ "\n\n" ++
      s!"noncomputable def shard{sh.shardId}Certs : BTree SubsetStraddleCert :=\n  {certsExpr}\n\n" ++
      s!"theorem shard{sh.shardId}_ok : checkSmoothnessShard {b.fuel} shard{sh.shardId}State shard{sh.shardId}Certs = true :=\n" ++
      "  rfl\n\n" ++
      s!"end {ns}\n"
    { fileName := s!"{shStem}.lean"
      moduleName := s!"{cfg.modulePrefix}.{shStem}"
      theorems := [s!"{ns}.shard{sh.shardId}_ok"]
      content := content }
  let imports := "import Quasiperfect.Kernel.SmoothnessStraddleCore\n" ++
    String.intercalate "\n" (b.shards.map fun sh =>
      s!"import {cfg.modulePrefix}.{stem}Shard{sh.shardId}") ++ "\n"
  let specLines := ",\n".intercalate (b.shards.map fun sh =>
    s!"  ⟨{sh.shardId}, shard{sh.shardId}State⟩")
  let mapArms := "\n".intercalate (b.shards.map fun sh =>
    s!"  | {sh.shardId} => shard{sh.shardId}Certs")
  let asmContent :=
    imports ++
    s!"/-! Auto-generated pure-kernel assembly for smoothness-straddle bound `P^+(N) ≥ {b.boundB}`.\n" ++
    "    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open UALBF.QPN.SmoothnessStraddle\n\n" ++
    s!"def targetPrimes : List Nat :=\n  {renderNatList b.primes}\n\n" ++
    "def shardSpecs : List SmoothnessShardSpec := [\n" ++ specLines ++ "\n]\n\n" ++
    "noncomputable def shardCerts : Nat → BTree SubsetStraddleCert\n" ++
    (if mapArms.isEmpty then "" else mapArms ++ "\n") ++
    "  | _ => BTree.empty\n\n" ++
    s!"theorem pool_ok : checkOddPrimePool {b.boundB} targetPrimes = true := rfl\n\n" ++
    s!"theorem skel_ok : checkSmoothnessSkeleton targetPrimes {b.splitDepth} shardSpecs = true := rfl\n\n" ++
    s!"end {ns}\n"
  shardFiles ++ [{
    fileName := s!"{stem}Assembly.lean"
    moduleName := s!"{cfg.modulePrefix}.{stem}Assembly"
    theorems := [s!"{ns}.pool_ok", s!"{ns}.skel_ok"]
    content := asmContent
  }]

/-- Emit zero-Mathlib shard `.lean` files and assembly `.lean` file for `SecondLargestBundle`. -/
def emitSecondLargestBundle (cfg : EmitConfig) (stem : String)
    (b : SecondLargestBundle) : List EmittedFile :=
  let ns := s!"UALBF.Generated.{stem}"
  let renderLeaf (sc : SecondLargestSubsetCert) : String :=
    "SecondLargestSubsetCert.mk " ++ renderInitExps sc.initExps ++ " " ++ renderSecondLargestTreeAux 32 sc.tree
  let shardFiles : List EmittedFile := b.shards.map fun sh =>
    let shStem := s!"{stem}Shard{sh.shardId}"
    let certsExpr := renderBTreeAux "(@BTree.empty SecondLargestSubsetCert)" renderLeaf 64 sh.certs
    let content :=
      "import Quasiperfect.Kernel.SecondLargestCore\n" ++
      s!"/-! Auto-generated pure-kernel second-largest shard `{sh.shardId}` (`B = {b.boundB}`, `{sh.leafCount}` leaves).\n" ++
      "    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open UALBF.QPN.SmoothnessStraddle\n" ++
      "open UALBF.QPN.SecondLargest\n\n" ++
      s!"set_option maxRecDepth {cfg.maxRecDepth}\n" ++
      s!"set_option maxHeartbeats {cfg.maxHeartbeats}\n\n" ++
      s!"def shard{sh.shardId}State : ShardState :=\n" ++ renderShardState sh.state ++ "\n\n" ++
      s!"noncomputable def shard{sh.shardId}Certs : BTree SecondLargestSubsetCert :=\n  {certsExpr}\n\n" ++
      s!"theorem shard{sh.shardId}_ok :\n" ++
      s!"    checkSecondLargestShard {b.p1Min} {b.starveNum} {b.starveDen} {b.fuel} shard{sh.shardId}State shard{sh.shardId}Certs = true :=\n" ++
      "  rfl\n\n" ++
      s!"end {ns}\n"
    { fileName := s!"{shStem}.lean"
      moduleName := s!"{cfg.modulePrefix}.{shStem}"
      theorems := [s!"{ns}.shard{sh.shardId}_ok"]
      content := content }
  let imports := "import Quasiperfect.Kernel.SecondLargestCore\n" ++
    String.intercalate "\n" (b.shards.map fun sh =>
      s!"import {cfg.modulePrefix}.{stem}Shard{sh.shardId}") ++ "\n"
  let specLines := ",\n".intercalate (b.shards.map fun sh =>
    s!"  ⟨{sh.shardId}, shard{sh.shardId}State⟩")
  let asmContent :=
    imports ++
    s!"/-! Auto-generated pure-kernel assembly for second-largest prime bound `P_2^+(N) ≥ {b.boundB}`.\n" ++
    "    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open UALBF.QPN.SmoothnessStraddle\n" ++
    "open UALBF.QPN.SecondLargest\n\n" ++
    s!"def targetPrimes : List Nat :=\n  {renderNatList b.primes}\n\n" ++
    "def shardSpecs : List SmoothnessShardSpec := [\n" ++ specLines ++ "\n]\n\n" ++
    s!"theorem pool_ok : checkOddPrimePool {b.boundB} targetPrimes = true := rfl\n\n" ++
    s!"theorem skel_ok :\n    checkSecondLargestSkeleton {b.p1Min} {b.starveNum} {b.starveDen} targetPrimes {b.splitDepth} shardSpecs = true := rfl\n\n" ++
    s!"end {ns}\n"
  shardFiles ++ [{
    fileName := s!"{stem}Assembly.lean"
    moduleName := s!"{cfg.modulePrefix}.{stem}Assembly"
    theorems := [s!"{ns}.pool_ok", s!"{ns}.skel_ok"]
    content := asmContent
  }]

/-- Emit zero-Mathlib shard `.lean` files and assembly `.lean` file for `Div3Omega8Bundle`. -/
def emitDiv3Omega8Bundle (cfg : EmitConfig) (stem : String)
    (b : Div3Omega8Bundle) : List EmittedFile :=
  let ns := s!"UALBF.Generated.{stem}"
  let shardFn := if b.allowFermat then "checkConditionalShardTree" else "checkShardTree"
  let skelFn := if b.allowFermat then "checkConditionalSkeletonNode" else "checkSkeletonNode"
  let shardFiles : List EmittedFile := (List.range b.shards.length).zipWith (fun i sh =>
    let shStem := s!"{stem}Shard{i}"
    let content :=
      "import Quasiperfect.Kernel.Div3Omega8Core\n" ++
      s!"/-! Auto-generated pure-kernel Div3Omega8 shard `{sh.shardId}`.\n" ++
      "    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open UALBF.QPN.Div3Omega8\n\n" ++
      s!"set_option maxRecDepth {cfg.maxRecDepth}\n" ++
      s!"set_option maxHeartbeats {cfg.maxHeartbeats}\n\n" ++
      s!"def shard{i}State : PartitionState :=\n" ++ renderPartitionState sh.state ++ "\n\n" ++
      s!"noncomputable def shard{i}Tree : Div3Cert :=\n  " ++ renderDiv3CertAux 32 sh.tree ++ "\n\n" ++
      s!"theorem shard{i}_ok : {shardFn} shard{i}Tree shard{i}State = true :=\n  rfl\n\n" ++
      s!"end {ns}\n"
    { fileName := s!"{shStem}.lean"
      moduleName := s!"{cfg.modulePrefix}.{shStem}"
      theorems := [s!"{ns}.shard{i}_ok"]
      content := content }) b.shards
  let imports := "import Quasiperfect.Kernel.Div3Omega8Core\n" ++
    String.intercalate "\n" ((List.range b.shards.length).map fun i =>
      s!"import {cfg.modulePrefix}.{stem}Shard{i}") ++ "\n"
  let specLines := ",\n".intercalate ((List.range b.shards.length).zipWith (fun i sh =>
    "  { shardId := \"" ++ sh.shardId ++ s!"\", expectedState := shard{i}State }") b.shards)
  let asmContent :=
    imports ++
    "/-! Auto-generated pure-kernel Div3Omega8 sharded assembly.\n" ++
    "    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open UALBF.QPN.Div3Omega8\n\n" ++
    "def rootState : PartitionState :=\n" ++ renderPartitionState b.rootState ++ "\n\n" ++
    "def shardSpecs : List ShardSpec := [\n" ++ specLines ++ "\n]\n\n" ++
    "noncomputable def skeleton : Div3Cert :=\n  " ++ renderDiv3CertAux 32 b.skeleton ++ "\n\n" ++
    s!"theorem skeleton_ok : {skelFn} skeleton rootState shardSpecs = true := rfl\n\n" ++
    s!"end {ns}\n"
  shardFiles ++ [{
    fileName := s!"{stem}Assembly.lean"
    moduleName := s!"{cfg.modulePrefix}.{stem}Assembly"
    theorems := [s!"{ns}.skeleton_ok"]
    content := asmContent
  }]

/-- Emit zero-Mathlib shard `.lean` files and assembly `.lean` file for `Div15Omega20Bundle`. -/
def emitDiv15Omega20Bundle (cfg : EmitConfig) (stem : String)
    (b : Div15Omega20Bundle) : List EmittedFile :=
  let ns := s!"UALBF.Generated.{stem}"
  let renderChk : Div15Omega20Check → String
    | .quadNoRoot n6 s6 => s!".quadNoRoot {n6} {s6}"
    | .p4Chunk m0 => s!".p4Chunk {m0}"
    | _ => ".full"
  let shardFiles : List EmittedFile := b.shards.map fun sh =>
    let shStem := s!"{stem}Shard{sh.index}"
    let content :=
      "import Quasiperfect.Kernel.Div15Omega20Core\n" ++
      s!"/-! Auto-generated pure-kernel Div15Omega20 shard `{sh.name}`.\n" ++
      "    Zero Mathlib imports; verified strictly by Lean 4 kernel `decide`. -/\n\n" ++
      s!"namespace {ns}\n\n" ++
      "open UALBF.QPN.Div15Omega20\n\n" ++
      s!"set_option maxRecDepth {cfg.maxRecDepth}\n" ++
      s!"set_option maxHeartbeats {cfg.maxHeartbeats}\n\n" ++
      s!"theorem shard{sh.index}_ok : checkDiv15Omega20 ({renderChk sh.check}) = true := by\n" ++
      "  decide\n\n" ++
      s!"end {ns}\n"
    { fileName := s!"{shStem}.lean"
      moduleName := s!"{cfg.modulePrefix}.{shStem}"
      theorems := [s!"{ns}.shard{sh.index}_ok"]
      content := content }
  let imports := "import Quasiperfect.Kernel.Div15Omega20Core\n" ++
    String.intercalate "\n" (b.shards.map fun sh =>
      s!"import {cfg.modulePrefix}.{stem}Shard{sh.index}") ++ "\n"
  let asmContent :=
    imports ++
    "/-! Auto-generated pure-kernel Div15Omega20 sharded assembly.\n" ++
    "    Zero Mathlib imports; verified strictly by Lean 4 kernel reduction. -/\n\n" ++
    s!"namespace {ns}\n\n" ++
    "open UALBF.QPN.Div15Omega20\n\n" ++
    "theorem all_shards_ok :\n    (" ++
    " &&\n     ".intercalate (b.shards.map fun sh =>
      s!"checkDiv15Omega20 ({renderChk sh.check})") ++
    ") = true := by\n" ++
    "  rw [" ++ ", ".intercalate (b.shards.map fun sh => s!"shard{sh.index}_ok") ++ "]\n" ++
    "  rfl\n\n" ++
    s!"end {ns}\n"
  shardFiles ++ [{
    fileName := s!"{stem}Assembly.lean"
    moduleName := s!"{cfg.modulePrefix}.{stem}Assembly"
    theorems := [s!"{ns}.all_shards_ok"]
    content := asmContent
  }]

end Search.LeanEmitter
