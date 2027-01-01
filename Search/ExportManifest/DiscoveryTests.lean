import Lean
import Quasiperfect.Basic
import NumberTheory.Attributes
import Search.ExportManifest

/-!
# Adversarial MetaM Tests for Bound Discovery & `@[ualbf_manifest_bound]`

Exercises `discoverStrongestSlot`, `verifyManifestBoundCoverage`,
`verifyLeUpperBound`, and extended `BranchKind` (`modOr`, `omegaEq`,
`div3Div5Div17`) directly against the live `MetaM` environment without
introducing any `sorry` or `native_decide` into the compiled module.
-/

namespace Search.ExportManifest.DiscoveryTests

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

private def mkTestRecord (declName : Name) (target : String := "Quasiperfect")
    (pureKernel : Bool := true) : TheoremRecord := {
  name := declName.toString
  module := "Quasiperfect.SyntheticDiscoveryTest"
  target := target
  file := "Quasiperfect/SyntheticDiscoveryTest.lean"
  status := "proven"
  checksum := ""
  hypothesisDependency := none
  axioms := #[]
  pureKernel := pureKernel
  usesSorry := !pureKernel
  usesOfReduceBool := false
  customAxioms := #[]
}

private def tagAttr (attr : TagAttribute) (declName : Name) : MetaM Unit :=
  attr.setTag declName

private def addSyntheticSorryLb (name : Name) (boundVal : Nat) : MetaM Unit := do
  let natTy := Expr.const ``Nat []
  let boundExpr := mkNatLit boundVal
  let ty ← Meta.withLocalDeclD `N natTy fun n => do
    Meta.withLocalDeclD `h_qpn (Expr.app (Expr.const isQuasiperfectName []) n) fun hQpn => do
      let leTy ← Meta.mkAppM ``LE.le #[boundExpr, n]
      Meta.mkForallFVars #[n, hQpn] leTy
  let val := mkApp2 (Expr.const ``sorryAx [Level.zero]) ty (Expr.const ``Bool.false [])
  let env ← getEnv
  let decl := Declaration.thmDecl {
    name := name
    levelParams := []
    type := ty
    value := val
  }
  match env.addDeclCore 0 decl none with
  | .ok env' => setEnv env'
  | .error e => throwError "addSyntheticSorryLb failed: {e.toMessageData {}}"

@[ualbf_core_theorem]
private theorem disc_lb_weak {N : ℕ} (h : UALBF.IsQuasiperfect N) : 1 ≤ N :=
  h.1

@[ualbf_core_theorem]
private theorem disc_lb_strong {N : ℕ} (h : UALBF.IsQuasiperfect N) : 2 ≤ N := by
  by_contra hlt
  have h1 : N = 1 := by have := h.1; omega
  have hsig := h.2
  rw [h1] at hsig
  revert hsig
  unfold UALBF.sigma
  decide

@[ualbf_core_theorem]
private theorem disc_mod9_ok {N : ℕ} (h : UALBF.IsQuasiperfect N)
    (_ : N.gcd 15 = 1) (_ : N % 9 = 1 ∨ N % 9 = 7) : 1 ≤ N :=
  h.1

@[ualbf_core_theorem]
private theorem disc_mod27_ok {N : ℕ} (h : UALBF.IsQuasiperfect N)
    (_ : N.gcd 15 = 1) (_ : N % 27 = 4 ∨ N % 27 = 22) : 1 ≤ N :=
  h.1

@[ualbf_core_theorem]
private theorem disc_div3517_ok {N : ℕ} (h : UALBF.IsQuasiperfect N)
    (_ : 3 ∣ N) (_ : 5 ∣ N) (_ : 17 ∣ N) : 1 ≤ N :=
  h.1

private def dummyUpperFn (_N : ℕ) : ℕ := 0

@[ualbf_core_theorem]
private theorem disc_upper_weak {N : ℕ} (_ : UALBF.IsQuasiperfect N)
    (_ : N.primeFactors.card = 7) : dummyUpperFn N ≤ 19 :=
  Nat.zero_le 19

@[ualbf_core_theorem]
private theorem disc_upper_strong {N : ℕ} (_ : UALBF.IsQuasiperfect N)
    (_ : N.primeFactors.card = 7) : dummyUpperFn N ≤ 13 :=
  Nat.zero_le 13

@[ualbf_core_theorem, ualbf_manifest_bound]
private theorem disc_manifest_target {N : ℕ} (h : UALBF.IsQuasiperfect N) : 1 ≤ N :=
  h.1

private def dummyFnA (_N : ℕ) : ℕ := 2
private def dummyFnB (_N : ℕ) : ℕ := 3

@[ualbf_core_theorem]
private theorem disc_lb_ge {N : ℕ} (h : UALBF.IsQuasiperfect N) : N ≥ 1 :=
  h.1

@[ualbf_core_theorem]
private theorem disc_upper_ge {N : ℕ} (_ : UALBF.IsQuasiperfect N)
    (_ : N.primeFactors.card = 7) : 11 ≥ dummyUpperFn N :=
  Nat.zero_le 11

@[ualbf_core_theorem]
private theorem disc_mul_exact {N : ℕ} (_ : UALBF.IsQuasiperfect N) :
    6 ≤ dummyFnA N * dummyFnB N :=
  Nat.le_refl 6

@[ualbf_core_theorem]
private theorem disc_mul_comm_ge {N : ℕ} (_ : UALBF.IsQuasiperfect N) :
    dummyFnB N * dummyFnA N ≥ 6 :=
  Nat.le_refl 6

@[ualbf_core_theorem]
private theorem disc_mul_extra_factor {N : ℕ} (_ : UALBF.IsQuasiperfect N) :
    12 ≤ dummyFnA N * dummyFnB N * 2 :=
  Nat.le_refl 12

@[ualbf_core_theorem]
private theorem disc_mul_dup_factor {N : ℕ} (_ : UALBF.IsQuasiperfect N) :
    12 ≤ dummyFnA N * dummyFnB N * dummyFnA N :=
  Nat.le_refl 12

@[ualbf_core_theorem]
private theorem disc_mul_plus_one {N : ℕ} (_ : UALBF.IsQuasiperfect N) :
    8 ≤ dummyFnA N * (dummyFnB N + 1) :=
  Nat.le_refl 8

@[ualbf_core_theorem]
private theorem disc_big_omega_2n1_ok {N : ℕ} (_ : UALBF.IsQuasiperfect N) :
    (2 * N + 1).factorization.sum (fun _ k => k) ≥ 0 :=
  Nat.zero_le _

@[ualbf_core_theorem]
private theorem disc_big_omega_n_plus_1_bad {N : ℕ} (_ : UALBF.IsQuasiperfect N) :
    0 ≤ (N + 1).factorization.sum (fun _ k => k) :=
  Nat.zero_le _

@[ualbf_core_theorem]
private theorem disc_exists_sigma_mem_ge {N : ℕ} (h : UALBF.IsQuasiperfect N) :
    ∃ q ∈ (UALBF.sigma N).primeFactors, q ≥ 2 := by
  have hge : 3 ≤ 2 * N + 1 := by have := h.1; omega
  have hne : UALBF.sigma N ≠ 1 := by rw [h.2]; omega
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
  have hne0 : UALBF.sigma N ≠ 0 := by rw [h.2]; omega
  exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, hqd, hne0⟩, hqp.two_le⟩

@[ualbf_core_theorem]
private theorem disc_exists_2n1_and_ge {N : ℕ} (h : UALBF.IsQuasiperfect N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ 2 * N + 1 ∧ q ≥ 2 := by
  have hge : 3 ≤ 2 * N + 1 := by have := h.1; omega
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : 2 * N + 1 ≠ 1)
  exact ⟨q, hqp, hqd, hqp.two_le⟩

@[ualbf_core_theorem]
private theorem disc_exists_sigma_malformed {N : ℕ} (_ : UALBF.IsQuasiperfect N) :
    ∃ q : ℕ, q = UALBF.sigma N + 999 ∧ 999 ≤ q :=
  ⟨UALBF.sigma N + 999, rfl, Nat.le_add_left 999 (UALBF.sigma N)⟩

@[ualbf_core_theorem]
private theorem disc_exists_2n1_no_prime {N : ℕ} (_ : UALBF.IsQuasiperfect N) :
    ∃ q : ℕ, q ∣ 2 * N + 1 ∧ 1 ≤ q :=
  ⟨1, Nat.one_dvd _, le_refl 1⟩

@[ualbf_core_theorem]
private theorem disc_exists_wrong_subject {N : ℕ} (h : UALBF.IsQuasiperfect N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N + 1 ∧ 2 ≤ q := by
  have hge : 2 ≤ N + 1 := by have := h.1; omega
  obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : N + 1 ≠ 1)
  exact ⟨q, hqp, hqd, hqp.two_le⟩

def runDiscoveryTests : MetaM Unit := do
  let savedEnv ← getEnv
  try
    let emptyRecs : Std.HashMap String TheoremRecord := {}
    let coreAttr := NumberTheory.Attributes.ualbfCoreTheoremAttr
    let manifestAttr := NumberTheory.Attributes.ualbfManifestBoundAttr

    -- Add a synthetic stronger theorem using sorryAx and tag it @[ualbf_core_theorem]
    let sorryName := `Test.disc_sorry_lb_999
    addSyntheticSorryLb sorryName 999
    tagAttr coreAttr sorryName

    let lbRecords : Array TheoremRecord := #[
      mkTestRecord ``disc_lb_weak,
      mkTestRecord ``disc_lb_strong,
      mkTestRecord sorryName
    ]

    -- 1. Lower-bound discovery picks stronger pure-kernel theorem (2 > 1) and ignores sorryAx (999)
    let lbSlot : BoundSlot := {
      slotId := "test.lb.uncond"
      branch := .unconditional
      target := .selfN
      direction := .lower
    }
    let lbRes ← discoverStrongestSlot emptyRecs lbRecords lbSlot
    assertTrue "lower-bound discovery picks disc_lb_strong (2)"
      (lbRes.winner.theoremName == ``disc_lb_strong && lbRes.winner.value == 2)

    -- 2. Stale pin rejected fail-closed when stronger pure-kernel theorem exists
    assertFails "discoverStrongestSlot rejects stale pin (1 < 2)"
      (discoverStrongestSlot emptyRecs lbRecords { lbSlot with pinned? := some ``disc_lb_weak })

    -- 3. Fresh pin accepted when matching strongest discovered value
    let freshPinRes ← discoverStrongestSlot emptyRecs lbRecords
      { lbSlot with pinned? := some ``disc_lb_strong }
    assertTrue "fresh pin accepted" (freshPinRes.winner.value == 2)

    -- 4. Upper-bound discovery on omega(N) = 7 picks smaller (stronger) bound (13 < 19)
    let upRecords : Array TheoremRecord := #[
      mkTestRecord ``disc_upper_weak,
      mkTestRecord ``disc_upper_strong
    ]
    let upSlot : BoundSlot := {
      slotId := "test.upper.omega7"
      branch := .omegaEq7
      target := .unaryFn ``dummyUpperFn
      direction := .upper
    }
    let upRes ← discoverStrongestSlot emptyRecs upRecords upSlot
    assertTrue "upper-bound discovery picks disc_upper_strong (13)"
      (upRes.winner.theoremName == ``disc_upper_strong && upRes.winner.value == 13)
    assertFails "discoverStrongestSlot rejects stale upper pin (19 > 13)"
      (discoverStrongestSlot emptyRecs upRecords { upSlot with pinned? := some ``disc_upper_weak })

    -- 5. Extended BranchKind predicates (mod-9, mod-27, div_3_5_17) accepted & strict
    let mod9 ← verifyLeLowerBound emptyRecs ``disc_mod9_ok none .coprime15Mod9OneOrSeven
    assertTrue "mod-9 branch accepted" (mod9.value == 1)
    let mod27 ← verifyLeLowerBound emptyRecs ``disc_mod27_ok none .coprime15Mod27FourOrTwentyTwo
    assertTrue "mod-27 branch accepted" (mod27.value == 1)
    let div3517 ← verifyLeLowerBound emptyRecs ``disc_div3517_ok none .div3Div5Div17
    assertTrue "div_3_5_17 branch accepted" (div3517.value == 1)
    assertFails "mod-9 theorem rejected under coprime15"
      (verifyLeLowerBound emptyRecs ``disc_mod9_ok none .coprime15)
    assertFails "mod-9 theorem rejected under mod-27"
      (verifyLeLowerBound emptyRecs ``disc_mod9_ok none .coprime15Mod27FourOrTwentyTwo)
    let upDirect ← verifyLeUpperBound emptyRecs ``disc_upper_strong ``dummyUpperFn .omegaEq7
    assertTrue "verifyLeUpperBound accepts omegaEq7 upper bound" (upDirect.value == 13)
    assertFails "verifyLeUpperBound rejects omegaEq7 theorem as unconditional"
      (verifyLeUpperBound emptyRecs ``disc_upper_strong ``dummyUpperFn .unconditional)

    -- 6. Unhandled @[ualbf_manifest_bound] declaration fails closed
    let manifestRecs : Array TheoremRecord := #[mkTestRecord ``disc_manifest_target]
    assertFails "verifyManifestBoundCoverage rejects unhandled @[ualbf_manifest_bound]"
      (verifyManifestBoundCoverage emptyRecs manifestRecs {})
    let handledOk : Std.HashSet Name := ({} : Std.HashSet Name).insert ``disc_manifest_target
    verifyManifestBoundCoverage emptyRecs manifestRecs handledOk

    -- 7. Non-pure @[ualbf_manifest_bound] declaration fails closed even if listed in handledDecls
    tagAttr manifestAttr sorryName
    let handledSorry : Std.HashSet Name := handledOk.insert sorryName
    assertFails "verifyManifestBoundCoverage rejects sorryAx @[ualbf_manifest_bound]"
      (verifyManifestBoundCoverage emptyRecs #[mkTestRecord sorryName] handledSorry)

    -- 8. Typed milestone bounds: verify `highest_sharded_cert_log10`,
    --    `highest_analytical_log10`, backward-compatible `highest_verified_log10`,
    --    and per-milestone `verification_method` values.
    let mkBundle (optCert : Option (VerifiedNatBound × Nat))
        (certs : Array VerifiedCertMilestone) : VerifiedBoundsBundle := {
      (default : VerifiedBoundsBundle) with
      lbUnconditional := {
        theoremName := `UALBF.QPN.AnalyticalLowerBound.qpn_lower_bound_unconditional,
        moduleName := `Quasiperfect.AnalyticalLowerBound,
        pureKernel := true,
        value := 10 ^ 30 },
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

    -- 9. Bound certificate verifier: rejects vacuous True, extra False hyp, and misnamed no_qpn_le_10_45.
    let bound10 := mkNatLit (10 ^ 10)
    let natTy := Expr.const ``Nat []
    let mkIsQpn (n : Expr) : Expr := Expr.app (Expr.const isQuasiperfectName []) n
    let addThm (name : Name) (ty val : Expr) : MetaM Unit := do
      let env ← getEnv
      match env.addDeclCore 0 (.thmDecl { name := name, levelParams := [], type := ty, value := val }) none with
      | .ok env' => setEnv env'
      | .error e => throwError "addThm failed for {name}: {e.toMessageData {}}"
    let vacuousTy ← Meta.withLocalDeclD `N natTy fun n => do
      let leTy ← Meta.mkAppM ``LE.le #[n, bound10]
      Meta.withLocalDeclD `h_le leTy fun hLe =>
        Meta.withLocalDeclD `h_qpn (mkIsQpn n) fun hQpn =>
          Meta.mkForallFVars #[n, hLe, hQpn] (Expr.const ``True [])
    let vacuousVal ← Meta.withLocalDeclD `N natTy fun n => do
      let leTy ← Meta.mkAppM ``LE.le #[n, bound10]
      Meta.withLocalDeclD `h_le leTy fun hLe =>
        Meta.withLocalDeclD `h_qpn (mkIsQpn n) fun hQpn =>
          Meta.mkLambdaFVars #[n, hLe, hQpn] (Expr.const ``True.intro [])
    addThm `Test.forged_vacuous_true vacuousTy vacuousVal
    assertFails "verifyBoundCert rejects True conclusion"
      (verifyBoundCert emptyRecs `Test.forged_vacuous_true)

    let extraFalseTy ← Meta.withLocalDeclD `N natTy fun n => do
      let leTy ← Meta.mkAppM ``LE.le #[n, bound10]
      Meta.withLocalDeclD `h_le leTy fun hLe =>
        Meta.withLocalDeclD `h_qpn (mkIsQpn n) fun hQpn =>
          Meta.withLocalDeclD `h_false (Expr.const ``False []) fun hF =>
            Meta.mkForallFVars #[n, hLe, hQpn, hF] (Expr.const ``False [])
    let extraFalseVal ← Meta.withLocalDeclD `N natTy fun n => do
      let leTy ← Meta.mkAppM ``LE.le #[n, bound10]
      Meta.withLocalDeclD `h_le leTy fun hLe =>
        Meta.withLocalDeclD `h_qpn (mkIsQpn n) fun hQpn =>
          Meta.withLocalDeclD `h_false (Expr.const ``False []) fun hF =>
            Meta.mkLambdaFVars #[n, hLe, hQpn, hF] hF
    addThm `Test.forged_cert_extra_false extraFalseTy extraFalseVal
    assertFails "verifyBoundCert rejects extra False hyp"
      (verifyBoundCert emptyRecs `Test.forged_cert_extra_false)

    addThm `QuasiperfectCerts.Forged.no_qpn_le_10_45 (Expr.const ``True []) (Expr.const ``True.intro [])
    let forgedRec := { mkTestRecord `QuasiperfectCerts.Forged.no_qpn_le_10_45 "QuasiperfectCerts" with
      module := "QuasiperfectCerts.Forged", file := "QuasiperfectCerts/Forged.lean" }
    assertFails "discoverVerifiedCertBounds rejects no_qpn_le_10_45 : True"
      (discoverVerifiedCertBounds emptyRecs #[forgedRec])

    -- 10. Structural BoundDiscovery & GE.ge normalization tests
    let lbGeRes ← tryVerifySlotCandidate emptyRecs ``disc_lb_ge lbSlot
    assertTrue "tryVerifySlotCandidate accepts GE.ge lower bound"
      (lbGeRes.map (·.value) == some 1)
    let upGeRes ← tryVerifySlotCandidate emptyRecs ``disc_upper_ge upSlot
    assertTrue "tryVerifySlotCandidate accepts GE.ge upper bound"
      (upGeRes.map (·.value) == some 11)

    let mulSlot : BoundSlot := {
      slotId := "test.mul.exact"
      branch := .unconditional
      target := .mulConsts #[``dummyFnA, ``dummyFnB] #[]
      direction := .lower
    }
    assertTrue "mulConsts accepts exact product"
      ((← tryVerifySlotCandidate emptyRecs ``disc_mul_exact mulSlot).map (·.value) == some 6)
    assertTrue "mulConsts accepts commuted GE.ge product"
      ((← tryVerifySlotCandidate emptyRecs ``disc_mul_comm_ge mulSlot).map (·.value) == some 6)
    assertTrue "mulConsts rejects extra constant factor"
      ((← tryVerifySlotCandidate emptyRecs ``disc_mul_extra_factor mulSlot).isNone)
    assertTrue "mulConsts rejects duplicate factor"
      ((← tryVerifySlotCandidate emptyRecs ``disc_mul_dup_factor mulSlot).isNone)
    assertTrue "mulConsts rejects non-unary factor"
      ((← tryVerifySlotCandidate emptyRecs ``disc_mul_plus_one mulSlot).isNone)

    let bigOmega2n1Slot : BoundSlot := {
      slotId := "test.big_omega_2n1"
      branch := .unconditional
      target := .bigOmegaTwoNPlusOne
      direction := .lower
    }
    assertTrue "bigOmegaTwoNPlusOne accepts exact (2*N+1).factorization with GE.ge"
      ((← tryVerifySlotCandidate emptyRecs ``disc_big_omega_2n1_ok bigOmega2n1Slot).map (·.value) == some 0)
    assertTrue "bigOmegaTwoNPlusOne rejects (N+1).factorization"
      ((← tryVerifySlotCandidate emptyRecs ``disc_big_omega_n_plus_1_bad bigOmega2n1Slot).isNone)

    let sigmaPrimeSlot : BoundSlot := {
      slotId := "test.exists_sigma"
      branch := .unconditional
      target := .existsSigmaPrime
      direction := .lower
    }
    let twoN1PrimeSlot : BoundSlot := {
      slotId := "test.exists_2n1"
      branch := .unconditional
      target := .existsTwoNPlusOnePrime
      direction := .lower
    }
    assertTrue "existsSigmaPrime accepts primeFactors mem with GE.ge"
      ((← tryVerifySlotCandidate emptyRecs ``disc_exists_sigma_mem_ge sigmaPrimeSlot).map (·.value) == some 2)
    assertTrue "existsTwoNPlusOnePrime accepts Prime ∧ dvd with GE.ge"
      ((← tryVerifySlotCandidate emptyRecs ``disc_exists_2n1_and_ge twoN1PrimeSlot).map (·.value) == some 2)
    assertTrue "existsSigmaPrime rejects malformed equality predicate"
      ((← tryVerifySlotCandidate emptyRecs ``disc_exists_sigma_malformed sigmaPrimeSlot).isNone)
    assertTrue "existsTwoNPlusOnePrime rejects missing Nat.Prime"
      ((← tryVerifySlotCandidate emptyRecs ``disc_exists_2n1_no_prime twoN1PrimeSlot).isNone)
    assertTrue "existsTwoNPlusOnePrime rejects wrong subject N+1"
      ((← tryVerifySlotCandidate emptyRecs ``disc_exists_wrong_subject twoN1PrimeSlot).isNone)
  finally
    setEnv savedEnv

end Search.ExportManifest.DiscoveryTests
