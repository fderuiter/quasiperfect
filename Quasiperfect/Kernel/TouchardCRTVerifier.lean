import Quasiperfect.TouchardBridge
import Quasiperfect.Kernel.TouchardCRTCore
import Quasiperfect.Kernel.RefutationTree.Soundness
import Quasiperfect.Kernel.WitnessSoundness
/-!
# Pure-Kernel Soundness for Lifted Touchard CRT Leaves

Proves pure-kernel soundness for all 10 `TouchardCRTLeaf` constructors in
`Quasiperfect.Kernel.TouchardCRTCore` by invoking the corresponding 10
`reachability_soundness*` theorems in `Quasiperfect.TouchardBridge` (for open
suffixes via `Nat.gcd` divisibility) and `Quasiperfect.TouchardQPN` (for fixed
suffixes), and lifts them into polymorphic `RefutationTree TouchardCRTLeaf`
soundness via `checkRefutationTree_sound` and `checkShardedRefutationTree_sound`.
-/

namespace UALBF.Kernel.TouchardCRT

open UALBF
open UALBF.Certificate
open UALBF.Certificate.Soundness
open UALBF.QPN.TouchardQPN
open UALBF.Engine.TouchardBridge
open NumberTheory.QuadraticObstruction

private lemma nat_gcd_not_dvd_imp_mul_mod_ne {s M target : ℕ}
    (h : isTargetUnreachable s M target = true) (r : ℕ) :
    (s * r) % M ≠ target := by
  unfold isTargetUnreachable at h
  simp only [nat_beq_eq_beq, nat_mod_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  intro heq
  have hg_s : Nat.gcd s M ∣ s := Nat.gcd_dvd_left s M
  have hg_M : Nat.gcd s M ∣ M := Nat.gcd_dvd_right s M
  have hg_sr : Nat.gcd s M ∣ s * r := dvd_mul_of_dvd_left hg_s r
  have hdiv : M * (s * r / M) + (s * r) % M = s * r := Nat.div_add_mod (s * r) M
  rw [heq] at hdiv
  have hg_qM : Nat.gcd s M ∣ M * (s * r / M) := dvd_mul_of_dvd_left hg_M _
  have hg_target : Nat.gcd s M ∣ target := by
    have hsub := (Nat.dvd_add_right hg_qM).mp (hdiv.symm ▸ hg_sr)
    exact hsub
  exact h (Nat.mod_eq_zero_of_dvd hg_target)

private lemma ctx_primeDivides_dvd {ctx : BranchCtx} {N p : ℕ}
    (hctx : CtxHolds ctx N) (hdiv : ctx.primeDivides p = true) : p ∣ N := by
  unfold BranchCtx.primeDivides BranchCtx.hasExactPrime BranchCtx.hasAnyHigherPrime at hdiv
  simp only [nat_beq_eq_beq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hdiv
  rcases hdiv with ⟨⟨p', e'⟩, hm, rfl⟩ | ⟨⟨p', k'⟩, hm, rfl⟩
  · rcases hctx.exact_valid p' e' hm with ⟨_, _, he', hex'⟩
    exact dvd_trans (dvd_pow_self p' (by omega)) hex'.1
  · rcases hctx.higher_valid p' k' hm with ⟨_, hk', hd', _⟩
    exact dvd_trans (dvd_pow_self p' (by omega)) hd'

private lemma ctx_excluded_not_dvd {ctx : BranchCtx} {N p : ℕ}
    (hctx : CtxHolds ctx N) (hexcl : ctx.excluded.any (fun q => Nat.beq q p) = true) :
    ¬ (p ∣ N) := by
  rw [List.any_eq_true] at hexcl
  rcases hexcl with ⟨q, hmem, hq⟩
  simp only [nat_beq_eq_beq, beq_iff_eq] at hq
  subst hq
  exact hctx.excluded_not_dvd q hmem

private lemma ctx_sigma_mul {ctx : BranchCtx} {N : ℕ} (hctx : CtxHolds ctx N) :
    sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
  have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
    (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  rw [hctx.prefix_sigma]
  conv_lhs => rw [hN_eq]
  unfold sigma
  exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime

private lemma sigmaNat_all (k : ℕ) : sigmaNat k = sigma k := by
  cases k with
  | zero => rfl
  | succ k' => exact sigmaNat_eq_sigma (Nat.succ_pos k')

private lemma ctx_fixed_sigma {ctx : BranchCtx} {N z sigZ2 : ℕ}
    {zW : Option FactorCert}
    (hctx : CtxHolds ctx N) (hfs : ctx.fixedSuffix = some z)
    (hsig : sigmaSquareWithWitness z zW = some sigZ2) :
    sigma N = ctx.sigmaPrefix * sigZ2 := by
  have hsigma_mul := ctx_sigma_mul hctx
  have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
  have hdiv_eq : N / ctx.prefixProd = z * z := by
    rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
  rw [hdiv_eq] at hsigma_mul
  have hsig_eq : sigZ2 = sigma (z * z) :=
    WitnessSoundness.sigmaSquareWithWitness_sound z zW sigZ2 hsig sigmaNat_all
  rw [hsig_eq, ← hsigma_mul]

private lemma checkSingleTarget_fixed_ne {ctx : BranchCtx} {N M target : ℕ}
    {zW : Option FactorCert} {z : ℕ}
    (hctx : CtxHolds ctx N) (hfs : ctx.fixedSuffix = some z)
    (hcheck : checkSingleTarget ctx zW M target = true) :
    sigma N % M ≠ target := by
  unfold checkSingleTarget at hcheck
  rw [hfs] at hcheck
  dsimp only at hcheck
  cases hsig : sigmaSquareWithWitness z zW with
  | none => rw [hsig] at hcheck; simp at hcheck
  | some sigZ2 =>
    rw [hsig] at hcheck
    simp only [nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hcheck
    rw [ctx_fixed_sigma hctx hfs hsig]
    exact hcheck

private lemma checkSingleTarget_open_unreach {ctx : BranchCtx} {M target : ℕ}
    {zW : Option FactorCert}
    (hfs : ctx.fixedSuffix = none)
    (hcheck : checkSingleTarget ctx zW M target = true) :
    ∀ r < M, (ctx.sigmaPrefix * r) % M ≠ target := by
  unfold checkSingleTarget at hcheck
  rw [hfs] at hcheck
  intro r _
  exact nat_gcd_not_dvd_imp_mul_mod_ne hcheck r

private lemma checkTwoTargets_fixed_ne {ctx : BranchCtx} {N M t1 t2 : ℕ}
    {zW : Option FactorCert} {z : ℕ}
    (hctx : CtxHolds ctx N) (hfs : ctx.fixedSuffix = some z)
    (hcheck : checkTwoTargets ctx zW M t1 t2 = true) :
    sigma N % M ≠ t1 ∧ sigma N % M ≠ t2 := by
  unfold checkTwoTargets at hcheck
  rw [hfs] at hcheck
  dsimp only at hcheck
  cases hsig : sigmaSquareWithWitness z zW with
  | none => rw [hsig] at hcheck; simp at hcheck
  | some sigZ2 =>
    rw [hsig] at hcheck
    simp only [nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.and_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne] at hcheck
    rw [ctx_fixed_sigma hctx hfs hsig]
    exact hcheck

private lemma checkTwoTargets_open_unreach {ctx : BranchCtx} {M t1 t2 : ℕ}
    {zW : Option FactorCert}
    (hfs : ctx.fixedSuffix = none)
    (hcheck : checkTwoTargets ctx zW M t1 t2 = true) :
    ∀ r < M, (ctx.sigmaPrefix * r) % M ≠ t1 ∧ (ctx.sigmaPrefix * r) % M ≠ t2 := by
  unfold checkTwoTargets at hcheck
  rw [hfs, Bool.and_eq_true] at hcheck
  intro r _
  exact ⟨nat_gcd_not_dvd_imp_mul_mod_ne hcheck.1 r, nat_gcd_not_dvd_imp_mul_mod_ne hcheck.2 r⟩

private lemma mod33_eq : TOUCHARD_MOD_33 = 16 * 3 ^ 12 * 11 ^ 16 := by
  unfold TOUCHARD_MOD_33
  simp only [nat_mul_eq, nat_pow_eq]
  ring

private lemma target33_eq : TOUCHARD_TARGET_33 = 2 * (3 ^ 12 * 11 ^ 16) + 1 := by
  unfold TOUCHARD_TARGET_33
  simp only [nat_add_eq, nat_mul_eq, nat_pow_eq]

/-- Pure-kernel soundness for all 10 `TouchardCRTLeaf` rules, backed directly by
    the 10 `reachability_soundness*` theorems in `Quasiperfect.TouchardBridge`. -/
@[ualbf_core_theorem]
theorem checkTouchardCRTLeaf_sound (leaf : TouchardCRTLeaf) (ctx : BranchCtx) (bound N : ℕ)
    (hleaf : checkTouchardCRTLeaf leaf ctx bound = true)
    (hctx : CtxHolds ctx N) (_hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N) :
    False := by
  have hmul := ctx_sigma_mul hctx
  cases leaf with
  | mod24 zW =>
    unfold checkTouchardCRTLeaf at hleaf
    cases hfs : ctx.fixedSuffix with
    | none =>
      exact reachability_soundness h_qpn hmul (checkTwoTargets_open_unreach hfs hleaf)
    | some z =>
      have ⟨h1, h2⟩ := checkTwoTargets_fixed_ne hctx hfs hleaf
      rcases qpn_sigma_mod_24 h_qpn with h | h
      · exact h1 h
      · exact h2 h
  | div3Mod1296 zW =>
    unfold checkTouchardCRTLeaf at hleaf
    rw [Bool.and_eq_true] at hleaf
    have h3 : 3 ∣ N := ctx_primeDivides_dvd hctx hleaf.1
    cases hfs : ctx.fixedSuffix with
    | none =>
      exact reachability_soundness_mod_1296_of_3_dvd h_qpn h3 hmul
        (checkSingleTarget_open_unreach hfs hleaf.2)
    | some z =>
      exact checkSingleTarget_fixed_ne hctx hfs hleaf.2 (qpn_touchard_mod_1296_of_3_dvd h_qpn h3).2
  | div5Mod250000 zW =>
    unfold checkTouchardCRTLeaf at hleaf
    rw [Bool.and_eq_true] at hleaf
    have h5 : 5 ∣ N := ctx_primeDivides_dvd hctx hleaf.1
    cases hfs : ctx.fixedSuffix with
    | none =>
      exact reachability_soundness_mod_250000_of_5_dvd h_qpn h5 hmul
        (checkSingleTarget_open_unreach hfs hleaf.2)
    | some z =>
      exact checkSingleTarget_fixed_ne hctx hfs hleaf.2 (qpn_touchard_mod_250000_of_5_dvd h_qpn h5).2
  | div15Mod20250000 zW =>
    unfold checkTouchardCRTLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    have h3 : 3 ∣ N := ctx_primeDivides_dvd hctx hleaf.1.1
    have h5 : 5 ∣ N := ctx_primeDivides_dvd hctx hleaf.1.2
    have h15 : 15 ∣ N := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
    cases hfs : ctx.fixedSuffix with
    | none =>
      exact reachability_soundness_mod_20250000_of_15_dvd h_qpn h15 hmul
        (checkSingleTarget_open_unreach hfs hleaf.2)
    | some z =>
      exact checkSingleTarget_fixed_ne hctx hfs hleaf.2
        (qpn_touchard_mod_20250000_of_15_dvd h_qpn h15).2
  | div21Mod3111696 zW =>
    unfold checkTouchardCRTLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    have h3 : 3 ∣ N := ctx_primeDivides_dvd hctx hleaf.1.1
    have h7 : 7 ∣ N := ctx_primeDivides_dvd hctx hleaf.1.2
    have h21 : 21 ∣ N := (by decide : Nat.Coprime 3 7).mul_dvd_of_dvd_of_dvd h3 h7
    cases hfs : ctx.fixedSuffix with
    | none =>
      exact reachability_soundness_mod_3111696_of_21_dvd h_qpn h21 hmul
        (checkSingleTarget_open_unreach hfs hleaf.2)
    | some z =>
      exact checkSingleTarget_fixed_ne hctx hfs hleaf.2
        (qpn_touchard_mod_3111696_of_21_dvd h_qpn h21).2
  | div105Mod48620250000 zW =>
    unfold checkTouchardCRTLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    have h3 : 3 ∣ N := ctx_primeDivides_dvd hctx hleaf.1.1.1
    have h5 : 5 ∣ N := ctx_primeDivides_dvd hctx hleaf.1.1.2
    have h7 : 7 ∣ N := ctx_primeDivides_dvd hctx hleaf.1.2
    have h15 : 15 ∣ N := (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd h3 h5
    have h105 : 105 ∣ N := (by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 h7
    cases hfs : ctx.fixedSuffix with
    | none =>
      exact reachability_soundness_mod_48620250000_of_105_dvd h_qpn h105 hmul
        (checkSingleTarget_open_unreach hfs hleaf.2)
    | some z =>
      exact checkSingleTarget_fixed_ne hctx hfs hleaf.2
        (qpn_touchard_mod_48620250000_of_105_dvd h_qpn h105).2
  | div33Mod zW =>
    unfold checkTouchardCRTLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    have h3 : 3 ∣ N := ctx_primeDivides_dvd hctx hleaf.1.1
    have h11 : 11 ∣ N := ctx_primeDivides_dvd hctx hleaf.1.2
    have h33 : 33 ∣ N := (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3 h11
    cases hfs : ctx.fixedSuffix with
    | none =>
      have hun := checkSingleTarget_open_unreach hfs hleaf.2
      rw [mod33_eq, target33_eq] at hun
      exact reachability_soundness_mod_33_dvd h_qpn h33 hmul hun
    | some z =>
      have hne := checkSingleTarget_fixed_ne hctx hfs hleaf.2
      rw [mod33_eq, target33_eq] at hne
      exact hne (qpn_touchard_mod_33_dvd h_qpn h33).2
  | coprime15Mod240 zW =>
    unfold checkTouchardCRTLeaf at hleaf
    simp only [Bool.and_eq_true] at hleaf
    have h3 : ¬ (3 ∣ N) := ctx_excluded_not_dvd hctx hleaf.1.1
    have h5 : ¬ (5 ∣ N) := ctx_excluded_not_dvd hctx hleaf.1.2
    have hcop3 : Nat.Coprime N 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
    have hcop5 : Nat.Coprime N 5 := ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr h5).symm
    have hcop15 : Nat.Coprime N 15 := hcop3.mul_right hcop5
    cases hfs : ctx.fixedSuffix with
    | none =>
      exact reachability_soundness_mod_240_of_coprime_15 h_qpn hcop15 hmul
        (checkTwoTargets_open_unreach hfs hleaf.2)
    | some z =>
      have ⟨h1, h2⟩ := checkTwoTargets_fixed_ne hctx hfs hleaf.2
      rcases (qpn_touchard_mod_240_of_coprime_15 h_qpn hcop15).2 with h | h
      · exact h1 h
      · exact h2 h
  | uncondMod1296 zW =>
    dsimp only [checkTouchardCRTLeaf] at hleaf
    cases hfs : ctx.fixedSuffix with
    | none =>
      rw [hfs] at hleaf
      dsimp only at hleaf
      refine reachability_soundness_mod_1296 h_qpn hmul ?_
      intro r _ hcond
      exact nat_gcd_not_dvd_imp_mul_mod_ne hleaf r hcond.1
    | some z =>
      rw [hfs] at hleaf
      dsimp only at hleaf
      cases hsig : sigmaSquareWithWitness z zW with
      | none => rw [hsig] at hleaf; simp at hleaf
      | some sigZ2 =>
        rw [hsig] at hleaf
        unfold isUncondMod1296Admissible at hleaf
        simp only [nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true',
          Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hleaf
        rw [← ctx_fixed_sigma hctx hfs hsig] at hleaf
        have ⟨h16, h81⟩ := qpn_sigma_mod_1296_survival h_qpn
        rcases hleaf with hne16 | ⟨hne81, hne3⟩
        · exact hne16 h16
        · rcases h81 with h | h
          · exact hne81 h
          · exact hne3 h
  | uncondMod20250000 zW =>
    dsimp only [checkTouchardCRTLeaf] at hleaf
    cases hfs : ctx.fixedSuffix with
    | none =>
      rw [hfs] at hleaf
      dsimp only at hleaf
      refine reachability_soundness_mod_20250000 h_qpn hmul ?_
      intro r _ ⟨h16, _, h15625⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hleaf
      rcases hleaf with hbad16 | ⟨⟨hbad15625, hbad53⟩, hbad54⟩
      · exact nat_gcd_not_dvd_imp_mul_mod_ne hbad16 r h16
      · rcases h15625 with h1 | hqr
        · exact nat_gcd_not_dvd_imp_mul_mod_ne hbad15625 r h1
        · have hmem : (ctx.sigmaPrefix * r) % 5 = 3 ∨ (ctx.sigmaPrefix * r) % 5 = 4 := by
            have hq5 : quadResiduesNonzero 5 = {3, 4} := by decide
            rw [hq5] at hqr
            simpa using hqr
          rcases hmem with h3 | h4
          · exact nat_gcd_not_dvd_imp_mul_mod_ne hbad53 r h3
          · exact nat_gcd_not_dvd_imp_mul_mod_ne hbad54 r h4
    | some z =>
      rw [hfs] at hleaf
      dsimp only at hleaf
      cases hsig : sigmaSquareWithWitness z zW with
      | none => rw [hsig] at hleaf; simp at hleaf
      | some sigZ2 =>
        rw [hsig] at hleaf
        unfold isUncondMod20250000Admissible isUncondMod1296Admissible at hleaf
        simp only [nat_beq_eq_beq, nat_mod_eq, nat_mul_eq, Bool.not_eq_true',
          Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hleaf
        rw [← ctx_fixed_sigma hctx hfs hsig] at hleaf
        have ⟨h16, h81, h15625⟩ := qpn_sigma_mod_20250000_survival h_qpn
        rcases hleaf with (hne16 | ⟨hne81, hne3⟩) | ⟨⟨hne15625, hne53⟩, hne54⟩
        · exact hne16 h16
        · rcases h81 with h | h
          · exact hne81 h
          · exact hne3 h
        · rcases h15625 with h1 | hqr
          · exact hne15625 h1
          · have hmem : sigma N % 5 = 3 ∨ sigma N % 5 = 4 := by
              have hq5 : quadResiduesNonzero 5 = {3, 4} := by decide
              rw [hq5] at hqr
              simpa using hqr
            rcases hmem with h3 | h4
            · exact hne53 h3
            · exact hne54 h4

/-- Unified monolithic `RefutationTree` soundness for `TouchardCRTLeaf`. -/
@[ualbf_core_theorem]
theorem checkRefutationTree_touchardCRT_sound (tree : RefutationTree TouchardCRTLeaf) (bound : ℕ)
    (h : checkRefutationTree checkTouchardCRTLeaf tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkRefutationTree_sound checkTouchardCRTLeaf checkTouchardCRTLeaf_sound tree bound h

/-- Unified sharded `RefutationTree` soundness for `TouchardCRTLeaf`. -/
@[ualbf_core_theorem]
theorem checkShardedRefutationTree_touchardCRT_sound
    (root : RefutationTree TouchardCRTLeaf) (bound : ℕ)
    (specs : List ShardSpec) (shards : String → Option (RefutationTree TouchardCRTLeaf))
    (h : checkShardedRefutationTree checkTouchardCRTLeaf root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkShardedRefutationTree_sound checkTouchardCRTLeaf checkTouchardCRTLeaf_sound
    root bound specs shards h

end UALBF.Kernel.TouchardCRT
