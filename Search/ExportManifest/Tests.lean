import Lean
import Quasiperfect.Basic
import Search.ExportManifest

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

private def mkNatLe (lhs rhs : Expr) : MetaM Expr :=
  Meta.mkAppM ``LE.le #[lhs, rhs]

private def mkIsQpn (n : Expr) : Expr :=
  Expr.app (Expr.const isQuasiperfectName []) n

private def mkSorryValue (ty : Expr) : Expr :=
  mkApp2 (Expr.const ``sorryAx [Level.zero]) ty (Expr.const ``Bool.false [])

/-- 1. Bound certificate verifier: rejects vacuous `True`, extra `False` hyp,
       mismatched binders, and misnamed `no_qpn_le_10_45`; accepts canonical cert. -/
private def testBoundCertVerifier : MetaM Unit := do
  let emptyRecs : Std.HashMap String TheoremRecord := {}
  let bound10 := mkNatLit (10 ^ 10)
  let natTy := Expr.const ``Nat []

  -- Valid canonical certificate: ∀ (N : ℕ), N ≤ 10^10 → ¬ IsQuasiperfect N
  -- Constructed via `False.elim` under a synthetic valid proof? We need a kernel-valid
  -- term without `sorryAx`, so we test `verifyBoundCert` on a synthetic theorem whose
  -- type is `∀ N ≤ B, ¬ IsQuasiperfect N` using `sorry`? Wait: `verifyPureTheorem`
  -- rejects `sorryAx`! Instead, test a real pure-kernel theorem with `N ≤ 1` (since
  -- `IsQuasiperfect N` implies `1 < N`? Even simpler: pass an `auditedRecords` entry
  -- with `pureKernel := true` only for shape tests, OR prove `∀ N ≤ 1, ¬ IsQuasiperfect N`
  -- in Lean!). Let's prove `validCertBound1` cleanly below and test synthetic forged
  -- theorems with kernel-valid proofs!

  -- (a) Forged certificate concluding `True`: ∀ (N : ℕ), N ≤ 10^10 → IsQuasiperfect N → True
  let vacuousTy ← Meta.withLocalDeclD `N natTy fun n => do
    let leTy ← mkNatLe n bound10
    Meta.withLocalDeclD `h_le leTy fun hLe => do
      Meta.withLocalDeclD `h_qpn (mkIsQpn n) fun hQpn => do
        Meta.mkForallFVars #[n, hLe, hQpn] (Expr.const ``True [])
  let vacuousVal ← Meta.withLocalDeclD `N natTy fun n => do
    let leTy ← mkNatLe n bound10
    Meta.withLocalDeclD `h_le leTy fun hLe => do
      Meta.withLocalDeclD `h_qpn (mkIsQpn n) fun hQpn => do
        Meta.mkLambdaFVars #[n, hLe, hQpn] (Expr.const ``True.intro [])
  addSyntheticThm `Test.forged_vacuous_true vacuousTy vacuousVal
  assertFails "verifyBoundCert rejects True conclusion"
    (verifyBoundCert emptyRecs `Test.forged_vacuous_true)

  -- (b) Forged certificate with extra contradictory hypothesis `(h_false : False)`
  let extraFalseTy ← Meta.withLocalDeclD `N natTy fun n => do
    let leTy ← mkNatLe n bound10
    Meta.withLocalDeclD `h_le leTy fun hLe => do
      Meta.withLocalDeclD `h_qpn (mkIsQpn n) fun hQpn => do
        Meta.withLocalDeclD `h_false (Expr.const ``False []) fun hF => do
          Meta.mkForallFVars #[n, hLe, hQpn, hF] (Expr.const ``False [])
  let extraFalseVal ← Meta.withLocalDeclD `N natTy fun n => do
    let leTy ← mkNatLe n bound10
    Meta.withLocalDeclD `h_le leTy fun hLe => do
      Meta.withLocalDeclD `h_qpn (mkIsQpn n) fun hQpn => do
        Meta.withLocalDeclD `h_false (Expr.const ``False []) fun hF => do
          Meta.mkLambdaFVars #[n, hLe, hQpn, hF] hF
  addSyntheticThm `Test.forged_cert_extra_false extraFalseTy extraFalseVal
  assertFails "verifyBoundCert rejects extra False hyp"
    (verifyBoundCert emptyRecs `Test.forged_cert_extra_false)

  -- (c) Misnamed `no_qpn_le_10_45` proving `True`
  addSyntheticThm `QuasiperfectCerts.Forged.no_qpn_le_10_45
    (Expr.const ``True []) (Expr.const ``True.intro [])
  let forgedRec : TheoremRecord := {
    name := "QuasiperfectCerts.Forged.no_qpn_le_10_45"
    module := "QuasiperfectCerts.Forged"
    target := "QuasiperfectCerts"
    file := "QuasiperfectCerts/Forged.lean"
    status := "proven"
    checksum := ""
    hypothesisDependency := none
    axioms := #[]
    pureKernel := true
    usesSorry := false
    usesOfReduceBool := false
    customAxioms := #[]
  }
  assertFails "discoverVerifiedCertBounds rejects no_qpn_le_10_45 : True"
    (discoverVerifiedCertBounds emptyRecs #[forgedRec])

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

  let env' ← getEnv
  let csimpState := Compiler.CSimp.ext.getState env'
  let res ← auditSingleModule `Quasiperfect.SyntheticTest "Quasiperfect"
    #[privName, pubEqName, privReduceName, pubEqRbName] csimpState true
  assertTrue "auditedCount == 4" (res.auditedCount == 4)
  assertTrue "axiomViolations.size == 4" (res.axiomViolations.size == 4)
  assertTrue "private sorry flagged" (res.axiomViolations.any fun v => v.name == privName.toString && v.usesSorry)
  assertTrue "public eq_* sorry flagged" (res.axiomViolations.any fun v => v.name == pubEqName.toString && v.usesSorry)
  assertTrue "private ofReduceBool flagged" (res.axiomViolations.any fun v => v.name == privReduceName.toString && v.usesOfReduceBool)
  assertTrue "public eq_* ofReduceBool flagged" (res.axiomViolations.any fun v => v.name == pubEqRbName.toString && v.usesOfReduceBool)
  -- Private declarations must NOT leak into manifest `records`
  assertTrue "records contain zero _private.* entries"
    (res.records.all fun r => !containsSubstr r.name "_private.")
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

  -- Canonical module exemptions vs spoofed leaf names
  assertTrue "Quasiperfect.Constants is exempt" (isLiteralAuditExemptModule `Quasiperfect.Constants)
  assertTrue "Search.ExportManifest is exempt" (isLiteralAuditExemptModule `Search.ExportManifest)
  assertTrue "QuasiperfectCerts.Bound10Cert is exempt" (isLiteralAuditExemptModule `QuasiperfectCerts.Bound10Cert)
  assertTrue "QuasiperfectCerts.Bound10CertShard0 is exempt" (isLiteralAuditExemptModule `QuasiperfectCerts.Bound10CertShard0)
  assertTrue "Search.Constants is NOT exempt" (!isLiteralAuditExemptModule `Search.Constants)
  assertTrue "Search.ManifestConstants is NOT exempt" (!isLiteralAuditExemptModule `Search.ManifestConstants)
  assertTrue "Quasiperfect.ManifestConstants is NOT exempt" (!isLiteralAuditExemptModule `Quasiperfect.ManifestConstants)
  assertTrue "Search.Bound10Cert is NOT exempt" (!isLiteralAuditExemptModule `Search.Bound10Cert)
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
  assertTrue "parseCliArgs [--core-only] == .ok .coreOnly"
    (isOkMode (parseCliArgs ["--core-only"]) .coreOnly)

  for badArgs in [
    ["--core-only", "--output", "manifest.json"],
    ["--output", "manifest.json", "--core-only"],
    ["--core-only", "-o", "manifest.json"],
    ["-o", "manifest.json", "--core-only"],
    ["--core-only", "--output"],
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

/-- 8. Typed milestone bounds: verify `highest_sharded_cert_log10`,
       `highest_analytical_log10`, backward-compatible `highest_verified_log10`,
       and per-milestone `verification_method` values. -/
private def testTypedMilestoneBounds : MetaM Unit := do
  let dummyNat : VerifiedNatBound :=
    { theoremName := `T, moduleName := `M, pureKernel := true, value := 1 }
  let dummySigma : VerifiedSigmaPrimeBound :=
    { primary := dummyNat, equivalentTheorem := `T }
  let dummyBranched : VerifiedBranchedNatBound :=
    { unconditional := dummyNat, branches := [] }
  let dummyRef : VerifiedTheoremRef :=
    { theoremName := `T, moduleName := `M, pureKernel := true }
  let mkBundle (optCert : Option (VerifiedNatBound × Nat))
      (certs : Array VerifiedCertMilestone) : VerifiedBoundsBundle := {
    omegaPrasadSunitha := dummyNat, omegaDiv5Coprime3 := dummyNat,
    omegaHagis1982 := dummyNat, omegaNotDiv15 := dummyNat,
    omegaCoprime21 := dummyNat, omegaCoprime105 := dummyNat,
    omegaCoprime1155 := dummyNat, omegaCoprime15015 := dummyNat,
    lbUnconditional := { dummyNat with
      theoremName := `UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_unconditional,
      moduleName := `Quasiperfect.AnalyticalLowerBound,
      value := 10 ^ 30 },
    lbDiv3 := dummyNat, lbCoprime3 := dummyNat, lbCoprime15 := dummyNat,
    lbCoprime21 := dummyNat, lbCoprime105 := dummyNat,
    lbCoprime1155 := dummyNat, lbCoprime15015 := dummyNat,
    lpfN := dummyNat, secondLpfN := dummyNat, lpfProduct := dummyNat,
    thirdLpfN := dummyNat, lpfTripleProduct := dummyNat, lpfSigma := dummySigma,
    bigOmegaN := dummyBranched, bigOmegaTwoNPlusOne := dummyBranched,
    tauN := dummyBranched, upperByOmega := dummyRef,
    upperOfOmegaLe := dummyRef, finiteOfOmegaLe := dummyRef,
    omegaUpperK7Digits := 4933, omegaUpperK8Digits := 19729,
    optionalBound10Cert := optCert, discoveredCertMilestones := certs
  }
  let certM : VerifiedCertMilestone := {
    theoremName := `UALBF.Certificate.Bound10Cert.no_qpn_le_10_10,
    moduleName := `QuasiperfectCerts.Bound10Cert,
    file := "QuasiperfectCerts/Bound10Cert.lean",
    boundValue := 10 ^ 10, log10 := 10
  }
  let mods := #[`QuasiperfectCerts.Bound10CertShard0, `QuasiperfectCerts.Bound10CertShard1]
  let hashes : Std.HashMap String String :=
    Std.HashMap.emptyWithCapacity 2
      |>.insert "QuasiperfectCerts/Bound10Cert.lean" "aaa"
      |>.insert "Quasiperfect/AnalyticalLowerBound.lean" "bbb"
  let hasField (j : Json) (k : String) (expected : Json) : Bool :=
    match j.getObjVal? k with
    | .ok v => v == expected
    | .error _ => false
  let jWithCert := deriveVerifiedBoundsJson mods hashes (mkBundle none #[certM])
  assertTrue "highest_verified_log10 == 30" (hasField jWithCert "highest_verified_log10" (Json.num 30))
  assertTrue "highest_sharded_cert_log10 == 10" (hasField jWithCert "highest_sharded_cert_log10" (Json.num 10))
  assertTrue "highest_analytical_log10 == 30" (hasField jWithCert "highest_analytical_log10" (Json.num 30))
  let .ok (Json.arr ms) := jWithCert.getObjVal? "milestones"
    | throwError "milestones array missing"
  assertTrue "4 milestones emitted" (ms.size == 4)
  assertTrue "ms[0] verification_method == sharded_certificate"
    (hasField ms[0]! "verification_method" (Json.str "sharded_certificate"))
  assertTrue "ms[0] shard_count == 2" (hasField ms[0]! "shard_count" (Json.num 2))
  assertTrue "ms[1] verification_method == analytical_proof"
    (hasField ms[1]! "verification_method" (Json.str "analytical_proof"))
  assertTrue "ms[2] verification_method == roadmap_target"
    (hasField ms[2]! "verification_method" (Json.str "roadmap_target"))
  assertTrue "ms[3] verification_method == roadmap_target"
    (hasField ms[3]! "verification_method" (Json.str "roadmap_target"))
  let jNoCert := deriveVerifiedBoundsJson #[] hashes (mkBundle none #[])
  assertTrue "no-cert highest_sharded_cert_log10 == null"
    (hasField jNoCert "highest_sharded_cert_log10" Json.null)
  assertTrue "no-cert highest_analytical_log10 == 30"
    (hasField jNoCert "highest_analytical_log10" (Json.num 30))

private def runAllTests : MetaM Unit := do
  let savedEnv ← getEnv
  try
    testBoundCertVerifier
    setEnv savedEnv
    testCompiledBoundVerifiers
    setEnv savedEnv
    testAxiomGate
    setEnv savedEnv
    testLiteralGate
    testMissingOleanDetection
    testOrphanModuleGate
    testCoreOnlyCliParsing
    testTypedMilestoneBounds
  finally
    setEnv savedEnv
  IO.println "Search.ExportManifest.Tests: ALL MetaM adversarial gate tests passed."

#eval runAllTests

end Search.ExportManifest.Tests
