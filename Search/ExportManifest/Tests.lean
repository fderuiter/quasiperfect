import Lean
import Quasiperfect.Basic
import Search.ExportManifest
import Search.ExportManifest.DiscoveryTests
import Search.ExportManifest.ModuleRoleTests

/-!
# MetaM Adversarial Regression Test Suite for `Search.ExportManifest`

Exercises negative and positive cases directly against the live MetaM verifiers
(`verifyBoundCert`, `discoverVerifiedCertBounds`, `verifyLeLowerBound`,
`verifyExistsPrimeFactorGeBound`, `auditSingleModule`, `isCompilerAuxDecl`,
`isPublicManifestDecl`, `collectForbiddenLiterals`,
`isLiteralAuditExemptModule`, and `findMissingOleans`) without introducing any
`sorry` or `native_decide` into the compiled module itself.

Run via: `lake env lean Search/ExportManifest/Tests.lean`
-/

namespace Search.ExportManifest.Tests

open Lean
open Search.ExportManifest

private def assertTrue (label : String) (cond : Bool) : MetaM Unit := do
  if !cond then
    throwError "TEST FAILED [{label}]: expected true, got false"

private def assertFails (label : String) (action : MetaM α) : MetaM Unit := do
  let failed ←
    try
      let _ ← action
      pure false
    catch _ =>
      pure true
  if !failed then
    throwError "TEST FAILED [{label}]: expected MetaM rejection, but action succeeded"

private def addSyntheticThm (name : Name) (typeExpr valueExpr : Expr) : MetaM Unit := do
  let env ← getEnv
  let decl := Declaration.thmDecl {
    name := name
    levelParams := []
    type := typeExpr
    value := valueExpr
  }
  match env.addDeclCore 0 decl none with
  | .ok env' => setEnv env'
  | .error e => throwError "addSyntheticThm failed for {name}: {e.toMessageData {}}"

private def mkSorryValue (ty : Expr) : Expr :=
  mkApp2 (Expr.const ``sorryAx [Level.zero]) ty (Expr.const ``Bool.false [])

/-- Pure-kernel helper certificate `∀ N ≤ 1, ¬ IsQuasiperfect N` used for positive
    and misnamed-milestone tests (zero `sorry`, zero `native_decide`). -/
private theorem valid_cert_le_1 : ∀ N ≤ 1, ¬ UALBF.IsQuasiperfect N := by
  intro N hLe hQpn
  have hPos : 0 < N := hQpn.1
  have hEq : N = 1 := by omega
  have hSig := hQpn.2
  rw [hEq] at hSig
  revert hSig
  unfold UALBF.sigma
  decide

private theorem valid_lb_uncond {N : ℕ} (h : UALBF.IsQuasiperfect N) : 1 ≤ N :=
  h.1

private theorem valid_lb_div3_not5 {N : ℕ} (h : UALBF.IsQuasiperfect N)
    (_ : 3 ∣ N) (_ : ¬(5 ∣ N)) : 1 ≤ N :=
  h.1

private theorem forged_lb_mismatched {N M : ℕ} (_ : UALBF.IsQuasiperfect M) : 0 ≤ N :=
  Nat.zero_le N

private theorem forged_lb_extra_false {N : ℕ} (_ : UALBF.IsQuasiperfect N) (hF : False) :
    999 ≤ N :=
  False.elim hF

private theorem forged_lb_extra_eq_zero {N : ℕ} (_ : UALBF.IsQuasiperfect N) (h0 : 1 = 0) :
    999 ≤ N := by
  omega

private theorem forged_exists_extra_false {N : ℕ} (_ : UALBF.IsQuasiperfect N) (hF : False) :
    ∃ q ∈ (UALBF.sigma N).primeFactors, 999 ≤ q :=
  False.elim hF

/-- Misnamed theorem: name claims 10^45, type only proves N ≤ 1. -/
private theorem no_qpn_le_10_45 : ∀ N ≤ 1, ¬ UALBF.IsQuasiperfect N :=
  valid_cert_le_1

/-- 2. Positive & negative tests on real compiled theorems (zero `sorry`). -/
private def testCompiledBoundVerifiers : MetaM Unit := do
  let emptyRecs : Std.HashMap String TheoremRecord := {}

  -- Valid canonical certificate accepted with exact bound 1
  let (certBound, certLog10) ← verifyBoundCert emptyRecs ``valid_cert_le_1
  assertTrue "valid_cert_le_1 value == 1" (certBound.value == 1)
  assertTrue "valid_cert_le_1 log10 == 0" (certLog10 == 0)

  -- Misnamed `no_qpn_le_10_45` proving only N ≤ 1 must be rejected by discoverVerifiedCertBounds
  let misnamedRec : TheoremRecord := {
    name := (``no_qpn_le_10_45).toString
    module := "QuasiperfectCerts.Misnamed"
    target := "QuasiperfectCerts"
    file := "QuasiperfectCerts/Misnamed.lean"
    status := "proven"
    checksum := ""
    hypothesisDependency := none
    axioms := #[]
    pureKernel := true
    usesSorry := false
    usesOfReduceBool := false
    customAxioms := #[]
  }
  assertFails "discoverVerifiedCertBounds rejects misnamed no_qpn_le_10_45"
    (discoverVerifiedCertBounds emptyRecs #[misnamedRec])

  -- Valid lower bounds accepted
  let lb1 ← verifyLeLowerBound emptyRecs ``valid_lb_uncond none .unconditional
  assertTrue "valid_lb_uncond value == 1" (lb1.value == 1)
  let lb2 ← verifyLeLowerBound emptyRecs ``valid_lb_div3_not5 none .div3NotDiv5
  assertTrue "valid_lb_div3_not5 value == 1" (lb2.value == 1)

  -- Branched theorem rejected when unconditional is requested
  assertFails "verifyLeLowerBound rejects branched theorem as unconditional"
    (verifyLeLowerBound emptyRecs ``valid_lb_div3_not5 none .unconditional)

  -- Mismatched binder, extra False hyp, and extra `1 = 0` hyp all rejected
  assertFails "verifyLeLowerBound rejects mismatched binder M != N"
    (verifyLeLowerBound emptyRecs ``forged_lb_mismatched none .unconditional)
  assertFails "verifyLeLowerBound rejects extra False hyp"
    (verifyLeLowerBound emptyRecs ``forged_lb_extra_false none .unconditional)
  assertFails "verifyLeLowerBound rejects extra 1 = 0 hyp"
    (verifyLeLowerBound emptyRecs ``forged_lb_extra_eq_zero none .unconditional)
  assertFails "verifyExistsPrimeFactorGeBound rejects extra False hyp"
    (verifyExistsPrimeFactorGeBound emptyRecs ``forged_exists_extra_false .unconditional)

/-- 3. Axiom gate: private and public `eq_*` theorems with `sorryAx` /
       `Lean.ofReduceBool` must be audited and rejected; compiler `.eq_1`
       remains auxiliary; `_private.*` stays out of `manifest.json` `theorems`. -/
private def testAxiomGate : MetaM Unit := do
  let env ← getEnv

  -- Predicate unit assertions
  let privName := mkPrivateName env `Test.priv_sorry_thm
  let pubEqName := `UALBF.QPN.eq_custom_user_lemma
  let auxEqName := `UALBF.QPN.foo.eq_1
  let auxProofName := `UALBF.QPN.foo._proof_1
  assertTrue "isCompilerAuxDecl false for private decl" (!isCompilerAuxDecl env privName)
  assertTrue "isCompilerAuxDecl false for public eq_* decl" (!isCompilerAuxDecl env pubEqName)
  assertTrue "isCompilerAuxDecl true for .eq_1" (isCompilerAuxDecl env auxEqName)
  assertTrue "isCompilerAuxDecl true for ._proof_1" (isCompilerAuxDecl env auxProofName)
  assertTrue "isPublicManifestDecl false for private decl" (!isPublicManifestDecl env privName)
  assertTrue "isPublicManifestDecl true for public eq_* decl" (isPublicManifestDecl env pubEqName)
  assertTrue "isCompilerAuxDecl true for ._sparseCasesOn_1.else_eq"
    (isCompilerAuxDecl env `UALBF.QPN.Div3Omega8.beqEntries._sparseCasesOn_1.else_eq)
  assertTrue "isPublicManifestDecl false for ._sparseCasesOn_1.else_eq"
    (!isPublicManifestDecl env `UALBF.QPN.Div3Omega8.beqEntries._sparseCasesOn_1.else_eq)
  assertTrue "isCompilerAuxDecl true for ._simp_1_2"
    (isCompilerAuxDecl env `UALBF.QPN.foo._simp_1_2)
  assertTrue "isPublicManifestDecl false for ._simp_1_2"
    (!isPublicManifestDecl env `UALBF.QPN.foo._simp_1_2)
  assertTrue "isCompilerAuxDecl true for ._sizeOf_2_eq"
    (isCompilerAuxDecl env `UALBF.QPN.foo._sizeOf_2_eq)
  assertTrue "isPublicManifestDecl false for ._sizeOf_2_eq"
    (!isPublicManifestDecl env `UALBF.QPN.foo._sizeOf_2_eq)
  assertTrue "isCompilerAuxDecl true for ._unary"
    (isCompilerAuxDecl env `UALBF.QPN.foo._unary)
  assertTrue "isPublicManifestDecl false for ._unary"
    (!isPublicManifestDecl env `UALBF.QPN.foo._unary)
  assertTrue "isCompilerAuxDecl true for ._redArg"
    (isCompilerAuxDecl env `UALBF.QPN.foo._redArg)
  assertTrue "isCompilerAuxDecl true for ._closed_1"
    (isCompilerAuxDecl env `UALBF.QPN.foo._closed_1)
  assertTrue "isCompilerAuxDecl true for ._lambda_1"
    (isCompilerAuxDecl env `UALBF.QPN.foo._lambda_1)
  assertTrue "isCompilerAuxDecl true for ._splitter"
    (isCompilerAuxDecl env `UALBF.QPN.foo._splitter)

  -- Deduplication prevents duplicate theorem records across modules/passes
  let dupRec : TheoremRecord := {
    name := "UALBF.QPN.eq_custom_user_lemma"
    module := "Quasiperfect.SyntheticTest"
    target := "Quasiperfect"
    file := "Quasiperfect/SyntheticTest.lean"
    status := "proven"
    checksum := ""
    hypothesisDependency := none
    axioms := #[]
    pureKernel := true
    usesSorry := false
    usesOfReduceBool := false
    customAxioms := #[]
  }
  let deduped := dedupTheoremRecords #[dupRec, { dupRec with module := "Quasiperfect.Other" }]
  assertTrue "dedupTheoremRecords collapses duplicate declaration names" (deduped.size == 1)

  -- Synthetic private theorem using sorryAx
  addSyntheticThm privName (Expr.const ``False []) (mkSorryValue (Expr.const ``False []))

  -- Synthetic public eq_* theorem using sorryAx
  addSyntheticThm pubEqName (Expr.const ``False []) (mkSorryValue (Expr.const ``False []))

  -- Synthetic private theorem referencing Lean.ofReduceBool
  let privReduceName := mkPrivateName env `Test.priv_reduce_bool_thm
  let some rbInfo := (← getEnv).find? ``Lean.ofReduceBool
    | throwError "Lean.ofReduceBool not found in environment"
  let privRbVal := Expr.letE `rb rbInfo.type (Expr.const ``Lean.ofReduceBool [])
    (Expr.const ``True.intro []) false
  addSyntheticThm privReduceName (Expr.const ``True []) privRbVal

  -- Synthetic public eq_* theorem referencing Lean.ofReduceBool
  let pubEqRbName := `UALBF.QPN.eq_reduce_bool_lemma
  addSyntheticThm pubEqRbName (Expr.const ``True []) privRbVal
  -- Synthetic unsafe inductive & inductive whose type references sorryAx
  let unsafeIndName := `Test.UnsafeInd
  let sorryIndName := `Test.SorryInd
  let addInd (name : Name) (ty : Expr) (isUnsafe : Bool) : MetaM Unit := do
    match (← getEnv).addDeclCore 0 (.inductDecl [] 0 [{ name := name, type := ty, ctors := [] }] isUnsafe) none with
    | .ok e' => setEnv e'
    | .error err => throwError "addInd failed for {name}: {err.toMessageData {}}"
  addInd unsafeIndName (Expr.sort Level.zero) true
  let sorryProp := mkApp2 (Expr.const ``sorryAx [Level.one]) (Expr.sort Level.zero) (Expr.const ``Bool.false [])
  addInd sorryIndName (Expr.forallE `_ sorryProp (Expr.sort Level.zero) .default) false

  let env' ← getEnv
  let csimpState := Compiler.CSimp.ext.getState env'
  let res ← auditSingleModule `Quasiperfect.SyntheticTest "Quasiperfect"
    #[privName, pubEqName, privReduceName, pubEqRbName, unsafeIndName, sorryIndName] csimpState true
  assertTrue "auditedCount == 6" (res.auditedCount == 6)
  assertTrue "axiomViolations.size == 5" (res.axiomViolations.size == 5)
  assertTrue "private sorry flagged" (res.axiomViolations.any fun v => v.name == privName.toString && v.usesSorry)
  assertTrue "public eq_* sorry flagged" (res.axiomViolations.any fun v => v.name == pubEqName.toString && v.usesSorry)
  assertTrue "private ofReduceBool flagged" (res.axiomViolations.any fun v => v.name == privReduceName.toString && v.usesOfReduceBool)
  assertTrue "public eq_* ofReduceBool flagged" (res.axiomViolations.any fun v => v.name == pubEqRbName.toString && v.usesOfReduceBool)
  assertTrue "unsafe inductive emits TcbViolation"
    (res.tcbViolations.any fun v => v.name == unsafeIndName.toString && v.declKind == "inductive" && v.category == "unsafe")
  assertTrue "sorry inductive emits AxiomViolation"
    (res.axiomViolations.any fun v => v.name == sorryIndName.toString && v.declKind == "inductive" && v.usesSorry)
  -- Private declarations and inductives must NOT leak into manifest `records`
  assertTrue "records contain zero _private.* entries"
    (res.records.all fun r => !containsSubstr r.name "_private.")
  assertTrue "records exclude inductive entries"
    (res.records.all fun r => r.name != unsafeIndName.toString && r.name != sorryIndName.toString)
  assertTrue "records include public eq_* entries"
    (res.records.any fun r => r.name == pubEqName.toString)

/-- 4. Literal gate: `.arr` recursion, `prime_factor_list` exclusion, and
       canonical module exemption rejecting spoofed leaf names. -/
private def testLiteralGate : MetaM Unit := do
  let sampleBounds := Json.mkObj [
    ("static_suffix_bounds", Json.arr #[Json.num 18446744073709551616, Json.num 27670116110564327424]),
    ("static_suffix_bounds_offset", Json.arr #[Json.arr #[Json.num 34587645138205409280]]),
    ("prime_factor_list", Json.arr #[Json.num 727, Json.num 719]),
    ("euler_ceiling", Json.mkObj [("num", Json.num 20067)])
  ]
  let forbidden := collectForbiddenLiterals sampleBounds
  assertTrue "collects static_suffix_bounds[0]" (forbidden.contains 18446744073709551616)
  assertTrue "collects static_suffix_bounds[1]" (forbidden.contains 27670116110564327424)
  assertTrue "collects nested static_suffix_bounds_offset" (forbidden.contains 34587645138205409280)
  assertTrue "collects scalar euler_ceiling.num" (forbidden.contains 20067)
  assertTrue "excludes prime_factor_list entries" (!forbidden.contains 727 && !forbidden.contains 719)

  -- Canonical module exemptions vs spoofed leaf names & structural cert detection
  assertTrue "Quasiperfect.Constants is exempt" (isLiteralAuditExemptModule `Quasiperfect.Constants)
  assertTrue "Search.ExportManifest is exempt" (isLiteralAuditExemptModule `Search.ExportManifest)
  assertTrue "QuasiperfectCerts.Bound10Cert is exempt" (isLiteralAuditExemptModule `QuasiperfectCerts.Bound10Cert)
  assertTrue "QuasiperfectCerts.Bound10CertShard0 is exempt" (isLiteralAuditExemptModule `QuasiperfectCerts.Bound10CertShard0)
  assertTrue "QuasiperfectCerts.Div15Omega20Cert is exempt" (isLiteralAuditExemptModule `QuasiperfectCerts.Div15Omega20Cert)
  assertTrue "QuasiperfectCerts.Div15Omega20CertAssembly is exempt" (isLiteralAuditExemptModule `QuasiperfectCerts.Div15Omega20CertAssembly)
  assertTrue "QuasiperfectCerts.Div15Omega20CertShard0 is exempt" (isLiteralAuditExemptModule `QuasiperfectCerts.Div15Omega20CertShard0)
  assertTrue "QuasiperfectCerts.Div15Omega20CertShard10 is exempt" (isLiteralAuditExemptModule `QuasiperfectCerts.Div15Omega20CertShard10)
  assertTrue "QuasiperfectCerts.FourthLargest23Cert is exempt" (isLiteralAuditExemptModule `QuasiperfectCerts.FourthLargest23Cert)
  assertTrue "QuasiperfectCerts.Div3Omega8CertShard78 is exempt" (isLiteralAuditExemptModule `QuasiperfectCerts.Div3Omega8CertShard78)
  -- Hand-written summary modules under QuasiperfectCerts must remain strictly audited
  assertTrue "AnalyticalLowerBoundCert is NOT exempt" (!isLiteralAuditExemptModule `QuasiperfectCerts.AnalyticalLowerBoundCert)
  assertTrue "LargestPrimeFactorCert is NOT exempt" (!isLiteralAuditExemptModule `QuasiperfectCerts.LargestPrimeFactorCert)
  assertTrue "MultiplicityBoundsCert is NOT exempt" (!isLiteralAuditExemptModule `QuasiperfectCerts.MultiplicityBoundsCert)
  assertTrue "SmallestPrimeBoundCert is NOT exempt" (!isLiteralAuditExemptModule `QuasiperfectCerts.SmallestPrimeBoundCert)
  -- Spoofed / malformed modules must remain strictly audited
  assertTrue "Search.Constants is NOT exempt" (!isLiteralAuditExemptModule `Search.Constants)
  assertTrue "Search.ManifestConstants is NOT exempt" (!isLiteralAuditExemptModule `Search.ManifestConstants)
  assertTrue "Quasiperfect.ManifestConstants is NOT exempt" (!isLiteralAuditExemptModule `Quasiperfect.ManifestConstants)
  assertTrue "Search.Bound10Cert is NOT exempt" (!isLiteralAuditExemptModule `Search.Bound10Cert)
  assertTrue "Search.Div15Omega20Cert is NOT exempt" (!isLiteralAuditExemptModule `Search.Div15Omega20Cert)
  assertTrue "Quasiperfect.FourthLargest23Cert is NOT exempt" (!isLiteralAuditExemptModule `Quasiperfect.FourthLargest23Cert)
  assertTrue "QuasiperfectCerts.Bound10CertShard (no digits) is NOT exempt" (!isLiteralAuditExemptModule `QuasiperfectCerts.Bound10CertShard)
  assertTrue "QuasiperfectCerts.Bound10CertExtra is NOT exempt" (!isLiteralAuditExemptModule `QuasiperfectCerts.Bound10CertExtra)
  assertTrue "Search.CertEmitterMain is NOT exempt" (!isLiteralAuditExemptModule `Search.CertEmitterMain)
  assertTrue "Search.ZSqrt2HunterMain is NOT exempt" (!isLiteralAuditExemptModule `Search.ZSqrt2HunterMain)

/-- 5. Missing executable `.olean` detection returns non-empty error list. -/
private def testMissingOleanDetection : MetaM Unit := do
  let missing ← findMissingOleans #[`Search.NonExistentExecutableMain]
  assertTrue "missing executable .olean detected" (missing == #[`Search.NonExistentExecutableMain])

/-- 6. Orphan-module detection helper rejects synthetic unaudited disk modules
       and accepts complete audited module sets. -/
private def testOrphanModuleGate : MetaM Unit := do
  let completeDisk : Array Name := #[
    `NumberTheory,
    `NumberTheory.Basic,
    `Quasiperfect,
    `QuasiperfectCerts,
    `Search,
    `Search.ExportManifest.Tests
  ]
  let completeAudited : Std.HashSet Name :=
    completeDisk.foldl (fun s m => s.insert m) {}
  let noneOrphans := findUnauditedDiskModules completeDisk completeAudited
  assertTrue "complete audited set has zero orphans" noneOrphans.isEmpty

  let withOrphansDisk : Array Name :=
    completeDisk ++ #[`Search.UnauditedOrphan, `NumberTheory.UnimportedHelper]
  let detected := findUnauditedDiskModules withOrphansDisk completeAudited
  assertTrue "detects both synthetic unaudited disk modules" (detected.size == 2)
  assertTrue "first orphan is NumberTheory.UnimportedHelper with path"
    (detected[0]! == (`NumberTheory.UnimportedHelper, "NumberTheory/UnimportedHelper.lean"))
  assertTrue "second orphan is Search.UnauditedOrphan with path"
    (detected[1]! == (`Search.UnauditedOrphan, "Search/UnauditedOrphan.lean"))

  assertTrue "isolatedSearchModules includes Search.ExportManifest.Tests"
    (isolatedSearchModules.contains `Search.ExportManifest.Tests)
  assertTrue "Search.ExportManifest.Tests is literal-audit exempt"
    (isLiteralAuditExemptModule `Search.ExportManifest.Tests)

/-- 7. Core-only CLI parsing: accepts `--core-only`, rejects `--core-only` combined
       with `--output` or `-o`, and returns exit code 2 from `run`. -/
private def testCoreOnlyCliParsing : MetaM Unit := do
  let isOkMode (res : Except String CliMode) (expected : CliMode) : Bool :=
    match res with
    | .ok mode => mode == expected
    | .error _ => false

  assertTrue "parseCliArgs [] == .ok (.full none)"
    (isOkMode (parseCliArgs []) (.full none))
  assertTrue "parseCliArgs [--output, manifest.json] == .ok (.full (some manifest.json))"
    (isOkMode (parseCliArgs ["--output", "manifest.json"]) (.full (some "manifest.json")))
  assertTrue "parseCliArgs [-o, out.json] == .ok (.full (some out.json))"
    (isOkMode (parseCliArgs ["-o", "out.json"]) (.full (some "out.json")))
  assertTrue "parseCliArgs [--core-only] == .ok (.coreOnly none)"
    (isOkMode (parseCliArgs ["--core-only"]) (.coreOnly none))
  assertTrue "parseCliArgs [--core-only, --core-audit-out, c.json]"
    (isOkMode (parseCliArgs ["--core-only", "--core-audit-out", "c.json"]) (.coreOnly (some "c.json")))
  assertTrue "parseCliArgs [--from-core-audit, c.json, --output, m.json]"
    (isOkMode (parseCliArgs ["--from-core-audit", "c.json", "--output", "m.json"])
      (.fromCoreAudit "c.json" (some "m.json")))

  for badArgs in [
    ["--core-only", "--output", "manifest.json"],
    ["--output", "manifest.json", "--core-only"],
    ["--core-only", "-o", "manifest.json"],
    ["-o", "manifest.json", "--core-only"],
    ["--core-only", "--output"],
    ["--core-audit-out", "core.json"],
    ["--core-only", "--from-core-audit", "core.json"],
    ["--unknown-flag"]
  ] do
    match parseCliArgs badArgs with
    | .error _ => pure ()
    | .ok _ => throwError "TEST FAILED: expected parseCliArgs to reject {badArgs}"

  let rc1 ← Search.ExportManifest.run ["--core-only", "--output", "/tmp/should-never-write.json"]
  assertTrue "run [--core-only, --output, ...] returns exit code 2" (rc1 == 2)
  let rc2 ← Search.ExportManifest.run ["-o", "/tmp/should-never-write.json", "--core-only"]
  assertTrue "run [-o, ..., --core-only] returns exit code 2" (rc2 == 2)

  assertTrue "coreLibraryTargets covers NumberTheory, Quasiperfect, Search only"
    (coreLibraryTargets == #["NumberTheory", "Quasiperfect", "Search"])

/-- 8. Memoized transitive axiom collector matches `Lean.collectAxioms` identically
       on every declaration in the test environment plus synthetic `sorryAx` and
       `Lean.ofReduceBool` declarations. -/
private def testMemoizedAxiomEquivalence : MetaM Unit := do
  -- Add synthetic sorryAx and Lean.ofReduceBool declarations
  let synthSorry := `Test.memo_synth_sorry
  addSyntheticThm synthSorry (Expr.const ``False []) (mkSorryValue (Expr.const ``False []))
  let synthRb := `Test.memo_synth_reduce_bool
  let some rbInfo := (← getEnv).find? ``Lean.ofReduceBool
    | throwError "Lean.ofReduceBool not found"
  let rbVal := Expr.letE `rb rbInfo.type (Expr.const ``Lean.ofReduceBool [])
    (Expr.const ``True.intro []) false
  addSyntheticThm synthRb (Expr.const ``True []) rbVal

  let env ← getEnv
  let cacheRef ← IO.mkRef ({} : AxiomCache)
  -- Check every local declaration in the test module (map₂) plus all project library
  -- declarations loaded in the test environment.
  let mut declsToCheck : Array Name := #[synthSorry, synthRb]
  for (n, _) in env.constants.map₂.toList do
    declsToCheck := declsToCheck.push n
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  for idx in [:modNames.size] do
    let m := modNames[idx]!
    if (moduleRootTarget m).isSome then
      if h : idx < modData.size then
        for n in modData[idx].constNames do
          if !isCompilerAuxDecl env n then
            declsToCheck := declsToCheck.push n
  assertTrue "checked non-empty set of test declarations" (declsToCheck.size > 20)
  for declName in declsToCheck do
    let expected := (← Lean.collectAxioms declName).qsort (fun a b => a.toString < b.toString)
    let (actual, _, _, _) ← collectDeclAxiomsCached cacheRef declName
    if actual != expected then
      throwError "TEST FAILED [memoized axiom mismatch for {declName}]: expected={expected.toList}, actual={actual.toList}"
  let (sorryAxs, usesSorry, _, _) ← collectDeclAxiomsCached cacheRef synthSorry
  assertTrue "memoized collector detects synthetic sorryAx" (usesSorry && sorryAxs.contains ``sorryAx)
  let (rbAxs, _, usesRb, _) ← collectDeclAxiomsCached cacheRef synthRb
  assertTrue "memoized collector detects synthetic Lean.ofReduceBool" (usesRb && rbAxs.contains ``Lean.ofReduceBool)
  -- Exhausted step limit must fail closed with .error instead of reporting pureKernel = true
  match collectAxiomsMemoized env {} ``valid_cert_le_1 1 with
  | .error _ => pure ()
  | .ok _ => throwError "TEST FAILED: collectAxiomsMemoized succeeded despite exhausted maxSteps=1"

/-- 9. Fail-closed verification of `CoreAuditArtifact`: accepts exact checksums,
       rejects tampered checksums, missing core modules, and extra core modules. -/
private def testCoreAuditFailClosed : MetaM Unit := do
  let diskMods : Array Name := #[`NumberTheory, `Quasiperfect, `Search]
  let hNT := sha256Hex "nt".toUTF8
  let hQP := sha256Hex "qp".toUTF8
  let hSR := sha256Hex "sr".toUTF8
  let fakeHash (p : System.FilePath) : IO String :=
    match p.toString with
    | "NumberTheory.lean" => pure hNT
    | "Quasiperfect.lean" => pure hQP
    | "Search.lean" => pure hSR
    | _ => pure ""
  let validArtifact : CoreAuditArtifact := {
    auditedModules := #["NumberTheory", "Quasiperfect", "Search"]
    targetAuditedCounts := #[("NumberTheory", 10), ("Quasiperfect", 20), ("Search", 5)]
    totalAuditedDecls := 35
    fileChecksums := #[("NumberTheory.lean", hNT), ("Quasiperfect.lean", hQP), ("Search.lean", hSR)]
    records := #[]
    opaqueRecords := #[]
  }
  -- JSON round-trip succeeds
  let .ok parsed := CoreAuditArtifact.fromJson? validArtifact.toJson
    | throwError "TEST FAILED: CoreAuditArtifact JSON round-trip failed"
  let .ok (verifiedMods, _) ← verifyCoreAuditArtifact parsed diskMods fakeHash
    | throwError "TEST FAILED: valid CoreAuditArtifact was rejected"
  assertTrue "verifiedMods.size == 3" (verifiedMods.size == 3)

  -- Tampered checksum fails closed
  let tampered : CoreAuditArtifact := {
    validArtifact with
    fileChecksums := #[("NumberTheory.lean", sha256Hex "tampered".toUTF8), ("Quasiperfect.lean", hQP), ("Search.lean", hSR)]
  }
  match ← verifyCoreAuditArtifact tampered diskMods fakeHash with
  | .error _ => pure ()
  | .ok _ => throwError "TEST FAILED: tampered core-audit checksum was accepted"

  -- Missing core module fails closed
  let missingMod : CoreAuditArtifact := {
    validArtifact with
    auditedModules := #["NumberTheory", "Quasiperfect"]
    fileChecksums := #[("NumberTheory.lean", hNT), ("Quasiperfect.lean", hQP)]
  }
  match ← verifyCoreAuditArtifact missingMod diskMods fakeHash with
  | .error _ => pure ()
  | .ok _ => throwError "TEST FAILED: core-audit missing a core module was accepted"

  -- Extra core module fails closed
  let extraMod : CoreAuditArtifact := {
    validArtifact with
    auditedModules := #["NumberTheory", "Quasiperfect", "Search", "Search.Ghost"]
  }
  match ← verifyCoreAuditArtifact extraMod diskMods fakeHash with
  | .error _ => pure ()
  | .ok _ => throwError "TEST FAILED: core-audit with extra core module was accepted"

private def runAllTests : MetaM Unit := do
  let savedEnv ← getEnv
  try
    testCompiledBoundVerifiers
    setEnv savedEnv
    testAxiomGate
    setEnv savedEnv
    testLiteralGate
    testMissingOleanDetection
    testOrphanModuleGate
    testCoreOnlyCliParsing
    testMemoizedAxiomEquivalence
    setEnv savedEnv
    testCoreAuditFailClosed
    Search.ExportManifest.DiscoveryTests.runDiscoveryTests
    Search.ExportManifest.ModuleRoleTests.runModuleRoleTests
  finally
    setEnv savedEnv
  IO.println "Search.ExportManifest.Tests: ALL MetaM adversarial gate tests passed."

#eval runAllTests

end Search.ExportManifest.Tests
