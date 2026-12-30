import Lean
import Search.ExportManifest.Types

/-!
# Deterministic Lean 4 Module Coverage Role Classification

Classifies every audited Lean 4 module in `manifest.json` (`proof_files`) into a
deterministic `ModuleRole` derived from:
1. The compiled Lean 4 library target (`NumberTheory`, `Quasiperfect`,
   `QuasiperfectCerts`, `Search`).
2. The module hierarchy (`root_aggregator` vs top-level vs nested submodule).
3. The compiled Lean 4 import graph (`env.header.moduleData`), requiring every
   `QuasiperfectCerts` shard or assembly module to be imported by at least one
   non-root `QuasiperfectCerts.*` parent module (failing closed otherwise).
-/

namespace Search.ExportManifest

open Lean

inductive ModuleRole where
  | rootAggregator
  | topLevelModule
  | certificateModule
  | shard
  | assembly
  | internalSubmodule
  | supportModule
  deriving BEq, Repr, Inhabited

def ModuleRole.toString : ModuleRole → String
  | .rootAggregator => "root_aggregator"
  | .topLevelModule => "top_level_module"
  | .certificateModule => "certificate_module"
  | .shard => "shard"
  | .assembly => "assembly"
  | .internalSubmodule => "internal_submodule"
  | .supportModule => "support_module"

def ModuleRole.requiresNarrativeCoverage : ModuleRole → Bool
  | .topLevelModule | .certificateModule => true
  | _ => false

private def isAsciiDigitChar (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def isAsciiAlphaNumChar (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || isAsciiDigitChar c

/-- True iff `leaf` is a sharded certificate leaf name:
    `<Stem>Shard<Alnum>` (numeric or alphanumeric shards such as
    `Bound10CertShard0` or `EllipticTailCertShard19125TwoPrimeA`) or
    `<Stem>Cert<Digits>` (numbered certificate shards such as `HagisCohenCert1`). -/
def isCertShardLeaf (leaf : String) : Bool :=
  let isExplicitShard :=
    match leaf.splitOn "Shard" with
    | [stem, suffix] =>
      !stem.isEmpty && !suffix.isEmpty && suffix.all isAsciiAlphaNumChar
    | _ => false
  let isNumberedCertShard :=
    match leaf.splitOn "Cert" with
    | [stem, suffix] =>
      !stem.isEmpty && !suffix.isEmpty && suffix.all isAsciiDigitChar
    | _ => false
  isExplicitShard || isNumberedCertShard

/-- True iff `leaf` is a sharded certificate assembly leaf name (`<Stem>Assembly`). -/
def isCertAssemblyLeaf (leaf : String) : Bool :=
  leaf.endsWith "Assembly" && leaf.length > "Assembly".length

/-- Build a reverse import index mapping each `QuasiperfectCerts.*` module to the
    non-root `QuasiperfectCerts.*` modules that directly import it in the compiled
    Lean 4 environment. -/
def collectCertParentImporters (modNames : Array Name)
    (modData : Array ModuleData) : Std.HashMap Name (Array Name) := Id.run do
  let mut parents : Std.HashMap Name (Array Name) := {}
  for idx in [:modNames.size] do
    let importer := modNames[idx]!
    -- Only non-root QuasiperfectCerts.* modules count as semantic parents
    -- (excluding the root `QuasiperfectCerts.lean` aggregator).
    if moduleRootTarget importer == some "QuasiperfectCerts" &&
        importer.components.length >= 2 then
      if h : idx < modData.size then
        for imp in modData[idx].imports do
          if moduleRootTarget imp.module == some "QuasiperfectCerts" &&
              imp.module.components.length >= 2 then
            let prev := parents.getD imp.module #[]
            if !prev.contains importer then
              parents := parents.insert imp.module (prev.push importer)
  return parents

/-- Deterministically classify an audited Lean 4 module into its `ModuleRole`.
    Fails closed (`.error`) if the module belongs to an unknown target, has an
    empty name, or looks like a `QuasiperfectCerts` shard/assembly that is not
    imported by any non-root `QuasiperfectCerts.*` parent module. -/
def classifyModuleRole (modName : Name)
    (certParentImporters : Std.HashMap Name (Array Name)) : Except String ModuleRole := do
  let some target := moduleRootTarget modName
    | .error s!"Cannot classify module '{modName}': unknown library target"
  let comps := modName.components
  match comps with
  | [] =>
    .error s!"Cannot classify module '{modName}': empty module path"
  | [_] =>
    .ok .rootAggregator
  | [_, leafName] =>
    let leaf := leafName.toString
    match target with
    | "Quasiperfect" => .ok .topLevelModule
    | "QuasiperfectCerts" =>
      let hasCertParent := !(certParentImporters.getD modName #[]).isEmpty
      if isCertShardLeaf leaf then
        if hasCertParent then
          .ok .shard
        else
          .error s!"Unwired shard module '{modName}' ({moduleToFile modName}): not imported by any non-root QuasiperfectCerts.* parent module"
      else if isCertAssemblyLeaf leaf then
        if hasCertParent then
          .ok .assembly
        else
          .error s!"Unwired assembly module '{modName}' ({moduleToFile modName}): not imported by any non-root QuasiperfectCerts.* parent module"
      else
        .ok .certificateModule
    | "NumberTheory" | "Search" => .ok .supportModule
    | _ => .error s!"Cannot classify module '{modName}': unsupported target '{target}'"
  | _ =>
    match target with
    | "Quasiperfect" | "QuasiperfectCerts" => .ok .internalSubmodule
    | "NumberTheory" | "Search" => .ok .supportModule
    | _ => .error s!"Cannot classify module '{modName}': unsupported target '{target}'"

/-- Construct the deterministically sorted `proof_files` JSON array with
    `file`, `checksum`, and `module_role` for every audited module.
    Fails closed if any audited module lacks a valid role or SHA-256 checksum,
    or if `fileChecksums` contains any unclassified file. -/
def buildProofFilesJson (sortedAuditedMods : Array Name)
    (fileChecksums : Std.HashMap String String)
    (certParentImporters : Std.HashMap Name (Array Name)) :
    Except String (Array Json) := do
  let mut roleByFile : Std.HashMap String ModuleRole := {}
  for modName in sortedAuditedMods do
    let rel := moduleToFile modName
    let role ← classifyModuleRole modName certParentImporters
    if roleByFile.contains rel then
      .error s!"Duplicate audited proof_files entry for '{rel}' ({modName})"
    if !fileChecksums.contains rel then
      .error s!"Audited module '{modName}' ({rel}) is missing a SHA-256 checksum"
    roleByFile := roleByFile.insert rel role
  let sortedPairs := fileChecksums.toArray.qsort (fun a b => a.1 < b.1)
  let mut entries : Array Json := #[]
  for (rel, csum) in sortedPairs do
    let some role := roleByFile.get? rel
      | .error s!"Unclassified proof_files entry '{rel}' has no deterministic module_role"
    entries := entries.push (Json.mkObj [
      ("file", Json.str rel),
      ("checksum", Json.str csum),
      ("module_role", Json.str role.toString)
    ])
  return entries

end Search.ExportManifest
