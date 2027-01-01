import Lean
import Search.ExportManifest.ModuleRole
import Search.ExportManifest.LiteralAudit

/-!
# Unit Tests for Deterministic Lean 4 Module Coverage Role Classification

Exercises `classifyModuleRole`, `isCertShardLeaf`, `isCertAssemblyLeaf`, and
`buildProofFilesJson` on positive and fail-closed negative cases across
`NumberTheory`, `Quasiperfect`, `QuasiperfectCerts`, and `Search`.
-/

namespace Search.ExportManifest.ModuleRoleTests

open Lean
open Search.ExportManifest

private def assertTrue (label : String) (cond : Bool) : MetaM Unit := do
  if !cond then
    throwError "TEST FAILED [{label}]: expected true, got false"

private def assertRole (label : String) (modName : Name)
    (parents : Std.HashMap Name (Array Name)) (expected : ModuleRole) : MetaM Unit := do
  match classifyModuleRole modName parents with
  | .ok actual =>
    if actual != expected then
      throwError "TEST FAILED [{label}]: expected role {repr expected}, got {repr actual}"
  | .error err =>
    throwError "TEST FAILED [{label}]: unexpected classification error: {err}"

private def assertRoleFails (label : String) (modName : Name)
    (parents : Std.HashMap Name (Array Name)) : MetaM Unit := do
  match classifyModuleRole modName parents with
  | .error _ => pure ()
  | .ok actual =>
    throwError "TEST FAILED [{label}]: expected classification failure, got {repr actual}"

def runModuleRoleTests : MetaM Unit := do
  let mut parents : Std.HashMap Name (Array Name) := {}
  parents := parents.insert `QuasiperfectCerts.Bound10CertShard0 #[`QuasiperfectCerts.Bound10Cert]
  parents := parents.insert `QuasiperfectCerts.EllipticTailCertShard19125TwoPrimeA #[`QuasiperfectCerts.EllipticTailCert]
  parents := parents.insert `QuasiperfectCerts.HagisCohenCert1 #[`QuasiperfectCerts.HagisCohenCert]
  parents := parents.insert `QuasiperfectCerts.Div3Omega8CertAssembly #[`QuasiperfectCerts.Div3Omega8Cert]
  parents := parents.insert `QuasiperfectCerts.Div3Omega22CertAssembly #[`QuasiperfectCerts.Div3Omega22Cert]

  -- Root aggregators
  assertRole "Quasiperfect root" `Quasiperfect parents .rootAggregator
  assertRole "QuasiperfectCerts root" `QuasiperfectCerts parents .rootAggregator
  assertRole "NumberTheory root" `NumberTheory parents .rootAggregator
  assertRole "Search root" `Search parents .rootAggregator

  -- Top-level Quasiperfect modules (coverage-required)
  assertRole "Quasiperfect.Spoofs" `Quasiperfect.Spoofs parents .topLevelModule
  assertRole "Quasiperfect.Constants" `Quasiperfect.Constants parents .topLevelModule
  assertTrue "topLevelModule requires coverage" ModuleRole.topLevelModule.requiresNarrativeCoverage

  -- Top-level QuasiperfectCerts headline certificate modules (coverage-required)
  assertRole "Bound10Cert" `QuasiperfectCerts.Bound10Cert parents .certificateModule
  assertRole "Div3Omega8Cert" `QuasiperfectCerts.Div3Omega8Cert parents .certificateModule
  assertRole "FarkasFrontierCert" `QuasiperfectCerts.FarkasFrontierCert parents .certificateModule
  assertRole "SmallestPrimeBoundCert" `QuasiperfectCerts.SmallestPrimeBoundCert parents .certificateModule
  assertTrue "certificateModule requires coverage" ModuleRole.certificateModule.requiresNarrativeCoverage

  -- Shards (numeric, alphanumeric EllipticTailCertShard*, numbered HagisCohenCert*)
  assertRole "numeric shard" `QuasiperfectCerts.Bound10CertShard0 parents .shard
  assertRole "alphanumeric shard" `QuasiperfectCerts.EllipticTailCertShard19125TwoPrimeA parents .shard
  assertRole "numbered cert shard" `QuasiperfectCerts.HagisCohenCert1 parents .shard
  assertTrue "shard does not require coverage" (!ModuleRole.shard.requiresNarrativeCoverage)

  -- Assemblies
  assertRole "Div3Omega8CertAssembly" `QuasiperfectCerts.Div3Omega8CertAssembly parents .assembly
  assertRole "Div3Omega22CertAssembly" `QuasiperfectCerts.Div3Omega22CertAssembly parents .assembly
  assertTrue "assembly does not require coverage" (!ModuleRole.assembly.requiresNarrativeCoverage)

  -- Internal submodules
  assertRole "Quasiperfect.Kernel.Soundness" `Quasiperfect.Kernel.Soundness parents .internalSubmodule
  assertRole "Quasiperfect.UpperBoundByOmega.Defs" `Quasiperfect.UpperBoundByOmega.Defs parents .internalSubmodule
  assertRole "QuasiperfectCerts.Sub.Helper" `QuasiperfectCerts.Sub.Helper parents .internalSubmodule
  assertTrue "internalSubmodule does not require coverage" (!ModuleRole.internalSubmodule.requiresNarrativeCoverage)

  -- Support modules in NumberTheory and Search
  assertRole "NumberTheory.Arithmetic" `NumberTheory.Arithmetic parents .supportModule
  assertRole "Search.ExportManifest" `Search.ExportManifest parents .supportModule
  assertRole "Search.ExportManifest.ModuleRole" `Search.ExportManifest.ModuleRole parents .supportModule
  assertTrue "supportModule does not require coverage" (!ModuleRole.supportModule.requiresNarrativeCoverage)

  -- Fail-closed negative cases: unwired shard, unwired assembly, unknown target
  assertRoleFails "unwired numeric shard rejected" `QuasiperfectCerts.OrphanCertShard0 parents
  assertRoleFails "unwired alphanumeric shard rejected" `QuasiperfectCerts.EllipticTailCertShard999A parents
  assertRoleFails "unwired numbered cert shard rejected" `QuasiperfectCerts.HagisCohenCert99 parents
  assertRoleFails "unwired assembly rejected" `QuasiperfectCerts.OrphanCertAssembly parents
  assertRoleFails "unknown root target rejected" `UnknownTarget.Foo parents

  -- buildProofFilesJson emits file, checksum, module_role and fails closed on missing checksum / unclassified file
  let mods : Array Name := #[
    `Quasiperfect.Spoofs,
    `QuasiperfectCerts.Bound10Cert,
    `QuasiperfectCerts.Bound10CertShard0,
    `QuasiperfectCerts.Div3Omega8CertAssembly
  ]
  let mut csums : Std.HashMap String String := {}
  for m in mods do
    csums := csums.insert (moduleToFile m) "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"
  match buildProofFilesJson mods csums parents with
  | .error err => throwError "TEST FAILED [buildProofFilesJson valid]: {err}"
  | .ok arr =>
    assertTrue "buildProofFilesJson emits 4 entries" (arr.size == 4)
    for entry in arr do
      let .ok f := entry.getObjValAs? String "file"
        | throwError "TEST FAILED [buildProofFilesJson]: missing file field"
      let .ok c := entry.getObjValAs? String "checksum"
        | throwError "TEST FAILED [buildProofFilesJson]: missing checksum field"
      let .ok r := entry.getObjValAs? String "module_role"
        | throwError "TEST FAILED [buildProofFilesJson]: missing module_role field"
      assertTrue "checksum preserved" (c.length == 64)
      if f == "Quasiperfect/Spoofs.lean" then
        assertTrue "Spoofs role" (r == "top_level_module")
      else if f == "QuasiperfectCerts/Bound10Cert.lean" then
        assertTrue "Bound10Cert role" (r == "certificate_module")
      else if f == "QuasiperfectCerts/Bound10CertShard0.lean" then
        assertTrue "Bound10CertShard0 role" (r == "shard")
      else if f == "QuasiperfectCerts/Div3Omega8CertAssembly.lean" then
        assertTrue "Div3Omega8CertAssembly role" (r == "assembly")
      else
        throwError "TEST FAILED [buildProofFilesJson]: unexpected file {f}"

  -- Extra unclassified checksum fails closed
  let extraCsums := csums.insert "QuasiperfectCerts/Ghost.lean" "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
  match buildProofFilesJson mods extraCsums parents with
  | .error _ => pure ()
  | .ok _ => throwError "TEST FAILED: buildProofFilesJson accepted unclassified checksum entry"

  -- Missing checksum for audited module fails closed
  let missingCsums := csums.erase "Quasiperfect/Spoofs.lean"
  match buildProofFilesJson mods missingCsums parents with
  | .error _ => pure ()
  | .ok _ => throwError "TEST FAILED: buildProofFilesJson accepted missing checksum entry"

  -- groupTargetModules includes all audited Search modules (including isolated & ExportManifest.*)
  let auditedWithSearch : Array Name := #[
    `NumberTheory,
    `Quasiperfect,
    `QuasiperfectCerts,
    `Search,
    `Search.CertEmitterMain,
    `Search.ExportManifest,
    `Search.ExportManifest.AxiomAudit,
    `Search.ExportManifest.Tests,
    `Search.ZSqrt2HunterMain
  ]
  let grouped := groupTargetModules auditedWithSearch
  let searchMods := grouped.getD "Search" #[]
  assertTrue "groupTargetModules includes all 6 Search modules" (searchMods.size == 6)
  assertTrue "groupTargetModules includes Search.ExportManifest" (searchMods.contains "Search.ExportManifest")
  assertTrue "groupTargetModules includes Search.ExportManifest.AxiomAudit"
    (searchMods.contains "Search.ExportManifest.AxiomAudit")
  assertTrue "groupTargetModules includes Search.ExportManifest.Tests"
    (searchMods.contains "Search.ExportManifest.Tests")
  assertTrue "groupTargetModules includes Search.CertEmitterMain" (searchMods.contains "Search.CertEmitterMain")
  assertTrue "groupTargetModules includes Search.ZSqrt2HunterMain" (searchMods.contains "Search.ZSqrt2HunterMain")

  -- Shared certificate shard/assembly classifier agrees between ModuleRole and LiteralAudit
  let alphaShards : Array Name := #[
    `QuasiperfectCerts.EllipticTailCertShard19125TwoPrimeA,
    `QuasiperfectCerts.EllipticTailCertShard46125A,
    `QuasiperfectCerts.EllipticTailCertShard91125TwoPrime,
    `QuasiperfectCerts.Div15ConfigBCertShard0,
    `QuasiperfectCerts.Div15ConfigBCertAssembly,
    `QuasiperfectCerts.HagisCohenCert1
  ]
  for m in alphaShards do
    assertTrue s!"LiteralAudit exempts shared shard/assembly {m}" (isGeneratedCertModule m)
    let leaf := match m with | .str _ s => s | _ => m.toString
    assertTrue s!"ModuleRole recognizes shard/assembly {m}" (isCertShardLeaf leaf || isCertAssemblyLeaf leaf)
  for summaryMod in #[
    `QuasiperfectCerts.AnalyticalLowerBoundCert,
    `QuasiperfectCerts.LargestPrimeFactorCert,
    `QuasiperfectCerts.MultiplicityBoundsCert,
    `QuasiperfectCerts.SmallestPrimeBoundCert
  ] do
    assertTrue s!"LiteralAudit keeps summary module {summaryMod} strictly audited"
      (!isGeneratedCertModule summaryMod)

  IO.println "Search.ExportManifest.ModuleRoleTests: ALL module role classification tests passed."

end Search.ExportManifest.ModuleRoleTests
