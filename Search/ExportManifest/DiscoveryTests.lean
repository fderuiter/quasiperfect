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
  finally
    setEnv savedEnv

end Search.ExportManifest.DiscoveryTests
