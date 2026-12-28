import Quasiperfect.Kernel.TouchardCRTVerifier
/-!
# Pure-Kernel Unit Tests for Lifted Touchard CRT Verifier

Positive and negative pure-kernel `decide` tests covering all 10
`TouchardCRTLeaf` rules (both open-suffix `Nat.gcd` checks and fixed-suffix
modular evaluation), including large moduli `20250000`, `48620250000`, and
`16 * 3^12 * 11^16`, plus `RefutationTree` composition.
-/

namespace UALBF.Certificate.SoundnessTests

open UALBF UALBF.Certificate UALBF.Kernel UALBF.Kernel.TouchardCRT

/-! ### 1. Base Mod-24 (`mod24`) -/

theorem positive_touchardCRT_mod24_open_even_refuted :
    checkTouchardCRTLeaf .mod24
      { prefixProd := 9, sigmaPrefix := 2, fixedSuffix := none } 1000 = true := by
  decide

theorem positive_touchardCRT_mod24_fixed_refuted :
    checkTouchardCRTLeaf .mod24
      { prefixProd := 9, sigmaPrefix := 13, fixedSuffix := some 1 } 1000 = true := by
  decide

theorem negative_touchardCRT_mod24_valid_rejected :
    checkTouchardCRTLeaf .mod24
      { prefixProd := 9, sigmaPrefix := 19, fixedSuffix := some 1 } 1000 = false := by
  decide

/-! ### 2. `3 ∣ N` Mod-1296 (`div3Mod1296`) -/

theorem positive_touchardCRT_div3_open_gcd_refuted :
    checkTouchardCRTLeaf .div3Mod1296
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 3, fixedSuffix := none }
      1000 = true := by
  decide

theorem positive_touchardCRT_div3_fixed_refuted :
    checkTouchardCRTLeaf .div3Mod1296
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 19, fixedSuffix := some 1 }
      1000 = true := by
  decide

theorem negative_touchardCRT_div3_fixed_valid_rejected :
    checkTouchardCRTLeaf .div3Mod1296
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 163, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-! ### 3. `5 ∣ N` Mod-250000 (`div5Mod250000`) -/

theorem positive_touchardCRT_div5_open_gcd_refuted :
    checkTouchardCRTLeaf .div5Mod250000
      { exactVals := [(5, 3)], prefixProd := 15625, sigmaPrefix := 5, fixedSuffix := none }
      100000 = true := by
  decide

theorem positive_touchardCRT_div5_fixed_refuted :
    checkTouchardCRTLeaf .div5Mod250000
      { exactVals := [(5, 3)], prefixProd := 15625, sigmaPrefix := 19, fixedSuffix := some 1 }
      100000 = true := by
  decide

theorem negative_touchardCRT_div5_fixed_valid_rejected :
    checkTouchardCRTLeaf .div5Mod250000
      { exactVals := [(5, 3)], prefixProd := 15625, sigmaPrefix := 31251, fixedSuffix := some 1 }
      100000 = false := by
  decide

/-! ### 4. `15 ∣ N` Mod-20250000 (`div15Mod20250000`) -/

theorem positive_touchardCRT_div15_open_gcd_refuted :
    checkTouchardCRTLeaf .div15Mod20250000
      { exactVals := [(3, 2), (5, 3)], prefixProd := 1265625, sigmaPrefix := 15,
        fixedSuffix := none } 10000001 = true := by
  decide

theorem positive_touchardCRT_div15_fixed_refuted :
    checkTouchardCRTLeaf .div15Mod20250000
      { exactVals := [(3, 2), (5, 3)], prefixProd := 1265625, sigmaPrefix := 163,
        fixedSuffix := some 1 } 10000001 = true := by
  decide

theorem negative_touchardCRT_div15_fixed_valid_rejected :
    checkTouchardCRTLeaf .div15Mod20250000
      { exactVals := [(3, 2), (5, 3)], prefixProd := 1265625, sigmaPrefix := 2531251,
        fixedSuffix := some 1 } 10000001 = false := by
  decide

/-! ### 5. `21 ∣ N` Mod-3111696 (`div21Mod3111696`) -/

theorem positive_touchardCRT_div21_open_gcd_refuted :
    checkTouchardCRTLeaf .div21Mod3111696
      { exactVals := [(3, 2), (7, 1)], prefixProd := 3969, sigmaPrefix := 7,
        fixedSuffix := none } 10000001 = true := by
  decide

theorem positive_touchardCRT_div21_fixed_refuted :
    checkTouchardCRTLeaf .div21Mod3111696
      { exactVals := [(3, 2), (7, 1)], prefixProd := 3969, sigmaPrefix := 163,
        fixedSuffix := some 1 } 10000001 = true := by
  decide

theorem negative_touchardCRT_div21_fixed_valid_rejected :
    checkTouchardCRTLeaf .div21Mod3111696
      { exactVals := [(3, 2), (7, 1)], prefixProd := 3969, sigmaPrefix := 388963,
        fixedSuffix := some 1 } 10000001 = false := by
  decide

/-! ### 6. `105 ∣ N` Mod-48620250000 (`div105Mod48620250000`) -/

theorem positive_touchardCRT_div105_open_gcd_refuted :
    checkTouchardCRTLeaf .div105Mod48620250000
      { exactVals := [(3, 2), (5, 3), (7, 1)], prefixProd := 62015625, sigmaPrefix := 21,
        fixedSuffix := none } 100000000 = true := by
  decide

theorem positive_touchardCRT_div105_fixed_refuted :
    checkTouchardCRTLeaf .div105Mod48620250000
      { exactVals := [(3, 2), (5, 3), (7, 1)], prefixProd := 62015625, sigmaPrefix := 2531251,
        fixedSuffix := some 1 } 100000000 = true := by
  decide

theorem negative_touchardCRT_div105_fixed_valid_rejected :
    checkTouchardCRTLeaf .div105Mod48620250000
      { exactVals := [(3, 2), (5, 3), (7, 1)], prefixProd := 62015625, sigmaPrefix := 6077531251,
        fixedSuffix := some 1 } 100000000 = false := by
  decide

/-! ### 7. `33 ∣ N` Mod-`16 * 3^12 * 11^16` (`div33Mod`) -/

theorem positive_touchardCRT_div33_open_gcd_refuted :
    checkTouchardCRTLeaf .div33Mod
      { exactVals := [(3, 6), (11, 8)], prefixProd := 33, sigmaPrefix := 11,
        fixedSuffix := none } 100000000 = true := by
  decide

theorem positive_touchardCRT_div33_fixed_refuted :
    checkTouchardCRTLeaf .div33Mod
      { exactVals := [(3, 6), (11, 8)], prefixProd := 33, sigmaPrefix := 163,
        fixedSuffix := some 1 } 100000000 = true := by
  decide

theorem negative_touchardCRT_div33_fixed_valid_rejected :
    checkTouchardCRTLeaf .div33Mod
      { exactVals := [(3, 6), (11, 8)], prefixProd := 33, sigmaPrefix := TOUCHARD_TARGET_33,
        fixedSuffix := some 1 } 100000000 = false := by
  decide

/-! ### 8. `gcd(N, 15) = 1` Mod-240 (`coprime15Mod240`) -/

theorem positive_touchardCRT_coprime15_open_gcd_refuted :
    checkTouchardCRTLeaf .coprime15Mod240
      { excluded := [3, 5], prefixProd := 49, sigmaPrefix := 5, fixedSuffix := none }
      1000 = true := by
  decide

theorem positive_touchardCRT_coprime15_fixed_refuted :
    checkTouchardCRTLeaf .coprime15Mod240
      { excluded := [3, 5], prefixProd := 49, sigmaPrefix := 19, fixedSuffix := some 1 }
      1000 = true := by
  decide

theorem negative_touchardCRT_coprime15_fixed_valid_rejected :
    checkTouchardCRTLeaf .coprime15Mod240
      { excluded := [3, 5], prefixProd := 49, sigmaPrefix := 99, fixedSuffix := some 1 }
      1000 = false := by
  decide

/-! ### 9. Unconditional Mod-1296 (`uncondMod1296`) -/

theorem positive_touchardCRT_uncond1296_open_even_refuted :
    checkTouchardCRTLeaf .uncondMod1296
      { prefixProd := 49, sigmaPrefix := 2, fixedSuffix := none } 1000 = true := by
  decide

theorem positive_touchardCRT_uncond1296_fixed_refuted :
    checkTouchardCRTLeaf .uncondMod1296
      { prefixProd := 49, sigmaPrefix := 19, fixedSuffix := some 1 } 1000 = true := by
  decide

theorem negative_touchardCRT_uncond1296_fixed_valid_rejected :
    checkTouchardCRTLeaf .uncondMod1296
      { prefixProd := 49, sigmaPrefix := 163, fixedSuffix := some 1 } 1000 = false := by
  decide

/-! ### 10. Unconditional Mod-20250000 (`uncondMod20250000`) -/

theorem positive_touchardCRT_uncond20250000_open_div5_refuted :
    checkTouchardCRTLeaf .uncondMod20250000
      { prefixProd := 49, sigmaPrefix := 5, fixedSuffix := none } 1000 = true := by
  decide

theorem positive_touchardCRT_uncond20250000_fixed_refuted :
    checkTouchardCRTLeaf .uncondMod20250000
      { prefixProd := 49, sigmaPrefix := 2755, fixedSuffix := some 1 } 1000 = true := by
  decide

theorem negative_touchardCRT_uncond20250000_fixed_valid_rejected :
    checkTouchardCRTLeaf .uncondMod20250000
      { prefixProd := 49, sigmaPrefix := 2531251, fixedSuffix := some 1 } 1000 = false := by
  decide

/-! ### 11. Polymorphic `RefutationTree TouchardCRTLeaf` Composition Test -/

/-- Minimal pure-kernel `RefutationTree TouchardCRTLeaf` refuting `N ≤ 1`:
    bipartition suffix `z = 1` gives `σ(1) = 1`, refuted by `uncondMod20250000`. -/
def touchardCRTBound1Tree : RefutationTree TouchardCRTLeaf :=
  .splitBipartition 1 [(1, .leaf .uncondMod20250000)]

theorem positive_refutationTree_touchardCRT_bound1 :
    checkRefutationTree checkTouchardCRTLeaf touchardCRTBound1Tree 1 = true := by
  decide

theorem no_qpn_le_1_via_touchardCRT : ∀ N ≤ 1, ¬ IsQuasiperfect N :=
  checkRefutationTree_touchardCRT_sound touchardCRTBound1Tree 1
    positive_refutationTree_touchardCRT_bound1

end UALBF.Certificate.SoundnessTests
