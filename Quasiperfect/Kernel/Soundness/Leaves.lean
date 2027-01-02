import Quasiperfect.Kernel.Soundness.LeafModular
import Quasiperfect.Kernel.Soundness.LeafAbundancy
import Quasiperfect.Kernel.CompressionLeafSoundness.BranchCtx
/-!
# Certificate Soundness: Leaf Refutation Dispatcher

Dispatches every `LeafReason` constructor to its dedicated soundness lemma in
`LeafModular` or `LeafAbundancy` (and rejects `.unsound`).
-/

namespace UALBF.Certificate.Soundness

open UALBF UALBF.Certificate

/-- Soundness of every accepted leaf refutation rule, parameterized by `OmegaBoundsHyp`. -/
theorem checkLeaf_sound (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    {reason : LeafReason} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf reason ctx bound = true)
    (hctx : CtxHolds ctx N)
    (hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  cases reason with
  | targetBound => exact checkLeaf_targetBound_sound hleaf hctx hN_le h_qpn
  | sieveMod8 _ _ _ _ => exact checkLeaf_sieveMod8_sound hleaf hctx hN_le h_qpn
  | sieveMod3 _ _ => exact checkLeaf_sieveMod3_sound hleaf hctx hN_le h_qpn
  | sieveMod5 _ _ => exact checkLeaf_sieveMod5_sound hleaf hctx hN_le h_qpn
  | touchardMod24 _ => exact checkLeaf_touchardMod24_sound hleaf hctx hN_le h_qpn
  | touchardMod72 _ => exact checkLeaf_touchardMod72_sound hleaf hctx hN_le h_qpn
  | mod5Reachability _ => exact checkLeaf_mod5Reachability_sound hleaf hctx hN_le h_qpn
  | specialFactorParity _ => exact checkLeaf_specialFactorParity_sound hleaf hctx hN_le h_qpn
  | mod16Conservation _ => exact checkLeaf_mod16Conservation_sound hleaf hctx hN_le h_qpn
  | prasadSunitha _ _ => exact checkLeaf_prasadSunitha_sound h_omega hleaf hctx hN_le h_qpn
  | eulerCeiling => exact checkLeaf_eulerCeiling_sound hleaf hctx hN_le h_qpn
  | coprime3Omega8 _ _ => exact checkLeaf_coprime3Omega8_sound h_omega hleaf hctx hN_le h_qpn
  | div3Omega7 _ _ => exact checkLeaf_div3Omega7_sound h_omega hleaf hctx hN_le h_qpn
  | mod8ExpBound _ _ => exact checkLeaf_mod8ExpBound_sound hleaf hctx hN_le h_qpn
  | suffixCongruence => exact checkLeaf_suffixCongruence_sound hleaf hctx hN_le h_qpn
  | directCheck _ => exact checkLeaf_directCheck_sound hleaf hctx hN_le h_qpn
  | abundancyOverflow => exact checkLeaf_abundancyOverflow_sound hleaf hctx hN_le h_qpn
  | abundancyStarvation _ => exact checkLeaf_abundancyStarvation_sound hleaf hctx hN_le h_qpn
  | abundancyTailBound _ => exact checkLeaf_abundancyTailBound_sound hleaf hctx hN_le h_qpn
  | prefixSigmaCoprime _ => exact checkLeaf_prefixSigmaCoprime_sound hleaf hctx hN_le h_qpn
  | lastPrimeDiscriminant => exact checkLeaf_lastPrimeDiscriminant_sound hleaf hctx hN_le h_qpn
  | singlePrimeQuadratic => exact checkLeaf_singlePrimeQuadratic_sound hleaf hctx hN_le h_qpn
  | twoPrimeTerminal _ => exact checkLeaf_twoPrimeTerminal_sound hleaf hctx hN_le h_qpn
  | omegaCeiling _ _ => exact checkLeaf_omegaCeiling_sound hleaf hctx hN_le h_qpn
  | cofactorPowDvd _ _ _ => exact checkLeaf_cofactorPowDvd_sound hleaf hctx hN_le h_qpn
  | compression _ =>
    exact UALBF.Certificate.CompressionLeafSoundness.checkCtxCompressionLeaf_sound
      h_qpn hctx hN_le hleaf
  | unsound _ => simp [checkLeaf] at hleaf

end UALBF.Certificate.Soundness
