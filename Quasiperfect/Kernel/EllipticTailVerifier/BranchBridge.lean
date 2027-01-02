import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.Kernel.EllipticTailCore
import Quasiperfect.Kernel.EllipticTailVerifier
import Quasiperfect.Kernel.EllipticTailVerifier.TwoPrime
import Quasiperfect.Kernel.CompressionLeafSoundness.BranchCtx
import Quasiperfect.Kernel.RefutationTree.Soundness
import Quasiperfect.Kernel.Soundness.ForcedDivBound
import Quasiperfect.Kernel.Soundness.Leaves

/-!
# Polymorphic `RefutationTree` Branch Soundness Bridge for `EllipticTailCert`

Connects `EllipticTailBranchLeaf` and `checkEllipticTailBranchLeaf` (defined in
`Quasiperfect/Kernel/EllipticTailCore.lean`) to the active `BranchCtx` invariant
`CtxHolds ctx N` — supporting both empty and non-empty `ctx.higherDivs`, as well as
sharded `.onePrimeRange` / `.twoPrimePRange` / `.twoPrimeQRange` certificate lists —
and lifts them into monolithic and sharded `RefutationTree` soundness via
`UALBF.Kernel.checkRefutationTree_sound` and
`UALBF.Kernel.checkShardedRefutationTree_sound`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.EllipticTailCert

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.Certificate
open UALBF.Certificate.CompressionLeafSoundness
open UALBF.Certificate.Soundness (CtxHolds checkLeaf_sound ctx_cofactor_card_le_of_forcedDiv_bound)
open UALBF.Kernel
open UALBF.QPN.BasicProperties
open UALBF.QPN.CofactorIdentity
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Main Polymorphic `RefutationTree` Branch Soundness Theorems -/

/-- **Active-`BranchCtx` Soundness of `checkEllipticTailBranchLeaf`**:
    every leaf accepted by `checkEllipticTailBranchLeaf` (standard `LeafReason`,
    `.ellipticTailOverflow`, `.ellipticTailOnePrime`, `.ellipticTailTwoPrime`,
    `.ellipticTailShardedOnePrime`, `.ellipticTailShardedTwoPrime`, or
    `.ellipticTailBundle`) refutes any quasiperfect number `N ≤ bound`
    satisfying `CtxHolds ctx N` (with empty or non-empty `ctx.higherDivs`). -/
@[ualbf_core_theorem]
theorem checkEllipticTailBranchLeaf_sound
    (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (leaf : EllipticTailBranchLeaf)
    (ctx : BranchCtx) (bound N : ℕ)
    (h : checkEllipticTailBranchLeaf leaf ctx bound = true)
    (hctx : CtxHolds ctx N) (hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N) :
    False := by
  cases leaf with
  | core reason =>
    exact checkLeaf_sound h_omega h hctx hN_le h_qpn
  | ellipticTailOverflow cert =>
    cases cert with
    | onePrimeOverflow m0 D m0Cert =>
      unfold checkEllipticTailBranchLeaf at h
      dsimp only at h
      rcases cond_false_true_tp h with ⟨hpfx_eq, h⟩
      rcases cond_false_true_tp h with ⟨hsig_eq, h⟩
      rcases cond_false_true_tp h with ⟨hne_qpn, hcert⟩
      simp only [nat_beq_eq_beq, nat_mul_eq, nat_add_eq, Bool.not_eq_true',
        beq_iff_eq, beq_eq_false_iff_ne] at hpfx_eq hsig_eq hne_qpn
      have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
      rw [hm0sq] at hpfx_eq hne_qpn
      have hcert' := hcert
      unfold checkEllipticTailCert at hcert'
      rcases cond_false_true_tp hcert' with ⟨hpfx_ok, hov⟩
      obtain ⟨hm0_pos, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx_ok
      simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at hov
      rw [hm0sq] at hov
      have hdvd : m0 ^ 2 ∣ N := hpfx_eq ▸ hctx.prefix_dvd
      have hcop : (m0 ^ 2).Coprime (N / m0 ^ 2) := hpfx_eq ▸ hctx.prefix_coprime
      set R := N / m0 ^ 2
      have hN_eq : m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
      by_cases hR1 : R = 1
      · rw [hR1, mul_one] at hN_eq
        have h2 := h_qpn.2; rw [← hN_eq, hD_eq] at h2; exact hne_qpn h2
      · have hR_pos : 0 < R := by
          by_contra h0; have hR0 : R = 0 := Nat.eq_zero_of_not_pos h0
          rw [hR0, mul_zero] at hN_eq; have := h_qpn.1; omega
        have hR_gt1 : 1 < R := by omega
        have hlt := qpn_proper_unitary_sigma_lt_two_mul h_qpn (Nat.pow_pos hm0_pos) hR_gt1
          hN_eq.symm hcop
        rw [hD_eq] at hlt; omega
    | _ => simp [checkEllipticTailBranchLeaf] at h
  | ellipticTailOnePrime cert =>
    cases cert with
    | onePrimeFull m0 D m0Cert depth =>
      unfold checkEllipticTailBranchLeaf at h
      dsimp only at h
      rcases cond_false_true_tp h with ⟨hpfx_eq, h⟩
      rcases cond_false_true_tp h with ⟨hsig_eq, h⟩
      rcases cond_false_true_tp h with ⟨hhi_le, h⟩
      rcases cond_false_true_tp h with ⟨hne_qpn, h⟩
      rcases cond_false_true_tp h with ⟨hbnd, hcert⟩
      simp only [nat_beq_eq_beq, nat_mul_eq, nat_add_eq, nat_sub_eq, nat_ble_eq_decide,
        nat_blt_eq_decide, Bool.not_eq_true',
        beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq]
        at hpfx_eq hsig_eq hhi_le hne_qpn hbnd
      have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
      rw [hm0sq] at hpfx_eq hne_qpn
      have hcert' := hcert
      unfold checkEllipticTailCert at hcert'
      rcases cond_false_true_tp hcert' with ⟨hpfx_ok, _⟩
      obtain ⟨hm0_pos, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx_ok
      have hdec := odd_square_cofactor_decomp h_qpn hm0_pos
        (hpfx_eq ▸ hctx.prefix_dvd) (hpfx_eq ▸ hctx.prefix_coprime)
      have hcard := ctx_cofactor_card_le_of_forcedDiv_bound (k := 1)
        h_qpn hctx hN_le hpfx_eq hhi_le hbnd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
      · have hN := hdec.1 hc0
        have h2 := h_qpn.2; rw [hN, hD_eq] at h2; exact hne_qpn h2
      · obtain ⟨p, a, hp, ha, hcop_p, hN⟩ := hdec.2.1 hc1
        exact checkEllipticTailCert_onePrimeFull_sound hcert p a hp ha hcop_p (hN ▸ h_qpn)
    | _ => simp [checkEllipticTailBranchLeaf] at h
  | ellipticTailTwoPrime oneCert twoCert =>
    cases oneCert with
    | onePrimeFull m0 D m0Cert depth1 =>
      cases twoCert with
      | twoPrimeFull m0' D' m0Cert' pDepth qDepth =>
        unfold checkEllipticTailBranchLeaf at h
        dsimp only at h
        rcases cond_false_true_tp h with ⟨hm0_eq, h⟩
        rcases cond_false_true_tp h with ⟨hD_eq_b, h⟩
        rcases cond_false_true_tp h with ⟨hpfx_eq, h⟩
        rcases cond_false_true_tp h with ⟨hsig_eq, h⟩
        rcases cond_false_true_tp h with ⟨hhi_le, h⟩
        rcases cond_false_true_tp h with ⟨hne_qpn, h⟩
        rcases cond_false_true_tp h with ⟨hbnd, h⟩
        rcases cond_false_true_tp h with ⟨hcert1, hcert2⟩
        simp only [nat_beq_eq_beq, nat_mul_eq, nat_add_eq, nat_sub_eq, nat_ble_eq_decide,
          nat_blt_eq_decide, Bool.not_eq_true',
          beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq]
          at hm0_eq hD_eq_b hpfx_eq hsig_eq hhi_le hne_qpn hbnd
        subst hm0_eq; subst hD_eq_b
        have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
        rw [hm0sq] at hpfx_eq hne_qpn
        have hcert1' := hcert1
        unfold checkEllipticTailCert at hcert1'
        rcases cond_false_true_tp hcert1' with ⟨hpfx_ok, _⟩
        obtain ⟨hm0_pos, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx_ok
        have hdec := odd_square_cofactor_decomp h_qpn hm0_pos
          (hpfx_eq ▸ hctx.prefix_dvd) (hpfx_eq ▸ hctx.prefix_coprime)
        have hcard := ctx_cofactor_card_le_of_forcedDiv_bound (k := 2)
          h_qpn hctx hN_le hpfx_eq hhi_le hbnd
        rcases (by omega : (N / m0 ^ 2).primeFactors.card = 0 ∨
            (N / m0 ^ 2).primeFactors.card = 1 ∨
            (N / m0 ^ 2).primeFactors.card = 2) with hc0 | hc1 | hc2
        · have hN := hdec.1 hc0
          have h2 := h_qpn.2; rw [hN, hD_eq] at h2; exact hne_qpn h2
        · obtain ⟨p, a, hp, ha, hcop_p, hN⟩ := hdec.2.1 hc1
          exact checkEllipticTailCert_onePrimeFull_sound hcert1 p a hp ha hcop_p (hN ▸ h_qpn)
        · obtain ⟨p, a, q, b, hp, hq, hpq, ha, hb, hcop_p, hcop_q, hN⟩ := hdec.2.2 hc2
          exact checkEllipticTailCert_twoPrimeFull_sound h_floor hcert2 p a q b hp hq hpq ha hb
            hcop_p hcop_q (hN ▸ h_qpn)
      | _ => simp [checkEllipticTailBranchLeaf] at h
    | _ => simp [checkEllipticTailBranchLeaf] at h
  | ellipticTailShardedOnePrime m0 D m0Cert oneCerts =>
    exact checkCtxEllipticTailBundle_sound (fun _ => h_floor) h_qpn hctx hN_le h
  | ellipticTailShardedTwoPrime m0 D m0Cert oneCerts twoCerts =>
    unfold checkEllipticTailBranchLeaf at h
    simp only [Bool.and_eq_true] at h
    exact checkCtxEllipticTailBundle_sound (fun _ => h_floor) h_qpn hctx hN_le h.2
  | ellipticTailBundle b =>
    exact checkCtxEllipticTailBundle_sound (fun _ => h_floor) h_qpn hctx hN_le h

/-- **Monolithic `EllipticTailBranchTree` Soundness** via `checkRefutationTree_sound`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailBranchTree_sound
    (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (tree : EllipticTailBranchTree) (bound : ℕ)
    (h : checkRefutationTree checkEllipticTailBranchLeaf tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkRefutationTree_sound checkEllipticTailBranchLeaf
    (checkEllipticTailBranchLeaf_sound h_omega h_floor)
    tree bound h

/-- **Sharded `EllipticTailBranchTree` Soundness** via `checkShardedRefutationTree_sound`. -/
@[ualbf_core_theorem]
theorem checkShardedEllipticTailBranchTree_sound
    (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (root : EllipticTailBranchTree) (bound : ℕ)
    (specs : List ShardSpec) (shards : String → Option EllipticTailBranchTree)
    (h : checkShardedRefutationTree checkEllipticTailBranchLeaf root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkShardedRefutationTree_sound checkEllipticTailBranchLeaf
    (checkEllipticTailBranchLeaf_sound h_omega h_floor)
    root bound specs shards h

end UALBF.Certificate.EllipticTailCert
