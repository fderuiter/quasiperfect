import Quasiperfect.Kernel.PeriodicScreenVerifier
/-!
# Pure-Kernel Unit Tests for `d ≤ 31` Periodic Valuation & Relational Floor Screens

Positive and negative pure-kernel `decide` tests covering:
1. All 13 odd primes `p ∈ {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43}`
   at newly added `d ≤ 31` orders (`d = 17, 19, 23, 29, 31`).
2. All 5 relational valuation floors (`33 ∣ N`, `133 ∣ N`, `5219 ∣ N`,
   `93 ∣ N`, `10261 ∣ N`).
3. `PeriodicExpWitness`, `PeriodicScreenLeaf`, and `CombinedScreenLeaf`
   inside polymorphic `RefutationTree`.
-/

namespace UALBF.Certificate.SoundnessTests

open UALBF UALBF.Certificate UALBF.Kernel
open UALBF.Kernel.TouchardCRT UALBF.Kernel.PeriodicScreen

/-! ### 1. `d ≤ 31` Periodic Congruence Screen Tests Across All 13 Odd Primes `p ≤ 43` -/

theorem positive_periodic_p3_d17_and_d31 :
    checkPeriodicCongruenceInvalid 3 16 = true ∧
    checkPeriodicCongruenceInvalid 3 30 = true := by
  decide

theorem positive_periodic_p5_d19_and_d29 :
    checkPeriodicCongruenceInvalid 5 18 = true ∧
    checkPeriodicCongruenceInvalid 5 28 = true := by
  decide

theorem positive_periodic_p7_d23_and_d31 :
    checkPeriodicCongruenceInvalid 7 22 = true ∧
    checkPeriodicCongruenceInvalid 7 30 = true := by
  decide

theorem positive_periodic_p11_d19_and_d31 :
    checkPeriodicCongruenceInvalid 11 18 = true ∧
    checkPeriodicCongruenceInvalid 11 30 = true := by
  decide

theorem positive_periodic_p13_d17_and_d29 :
    checkPeriodicCongruenceInvalid 13 16 = true ∧
    checkPeriodicCongruenceInvalid 13 28 = true := by
  decide

theorem positive_periodic_p17_d17_and_d31 :
    checkPeriodicCongruenceInvalid 17 16 = true ∧
    checkPeriodicCongruenceInvalid 17 30 = true := by
  decide

theorem positive_periodic_p19_d19_and_d31 :
    checkPeriodicCongruenceInvalid 19 18 = true ∧
    checkPeriodicCongruenceInvalid 19 30 = true := by
  decide

theorem positive_periodic_p23_d17_and_d29 :
    checkPeriodicCongruenceInvalid 23 16 = true ∧
    checkPeriodicCongruenceInvalid 23 28 = true := by
  decide

theorem positive_periodic_p29_d19_and_d31 :
    checkPeriodicCongruenceInvalid 29 18 = true ∧
    checkPeriodicCongruenceInvalid 29 30 = true := by
  decide

theorem positive_periodic_p31_d23_and_d29 :
    checkPeriodicCongruenceInvalid 31 22 = true ∧
    checkPeriodicCongruenceInvalid 31 28 = true := by
  decide

theorem positive_periodic_p37_d19_and_d29 :
    checkPeriodicCongruenceInvalid 37 18 = true ∧
    checkPeriodicCongruenceInvalid 37 28 = true := by
  decide

theorem positive_periodic_p41_d17_and_d31 :
    checkPeriodicCongruenceInvalid 41 16 = true ∧
    checkPeriodicCongruenceInvalid 41 30 = true := by
  decide

theorem positive_periodic_p43_d19_and_d31 :
    checkPeriodicCongruenceInvalid 43 18 = true ∧
    checkPeriodicCongruenceInvalid 43 30 = true := by
  decide

theorem negative_periodic_admissible_exponents_rejected :
    checkPeriodicCongruenceInvalid 3 4 = false ∧
    checkPeriodicCongruenceInvalid 5 6 = false ∧
    checkPeriodicCongruenceInvalid 7 2 = false ∧
    checkPeriodicCongruenceInvalid 17 2 = false ∧
    checkPeriodicCongruenceInvalid 43 4 = false := by
  decide

/-! ### 2. All 5 Relational Valuation Floor Tests -/

theorem positive_relational_floors_expWitness :
    checkPeriodicExpWitness true (fun q => q == 3 || q == 11) 3 4
      (.relationalFloor .div33Val3) = true ∧
    checkPeriodicExpWitness false (fun q => q == 7 || q == 19) 7 2
      (.relationalFloor .div133Val7) = true ∧
    checkPeriodicExpWitness false (fun q => q == 17 || q == 307) 17 2
      (.relationalFloor .div5219Val17) = true ∧
    checkPeriodicExpWitness true (fun q => q == 31 || q == 3) 31 4
      (.relationalFloor .div93Val31) = true ∧
    checkPeriodicExpWitness false (fun q => q == 31 || q == 331) 31 4
      (.relationalFloor .div10261Val31) = true := by
  decide

theorem negative_relational_floors_at_floor_rejected :
    checkPeriodicExpWitness true (fun q => q == 3 || q == 11) 3 12
      (.relationalFloor .div33Val3) = false ∧
    checkPeriodicExpWitness false (fun q => q == 7 || q == 19) 7 4
      (.relationalFloor .div133Val7) = false ∧
    checkPeriodicExpWitness false (fun q => q == 17 || q == 307) 17 8
      (.relationalFloor .div5219Val17) = false ∧
    checkPeriodicExpWitness true (fun q => q == 31 || q == 3) 31 6
      (.relationalFloor .div93Val31) = false ∧
    checkPeriodicExpWitness false (fun q => q == 31 || q == 331) 31 6
      (.relationalFloor .div10261Val31) = false := by
  decide

/-! ### 3. `PeriodicScreenLeaf` and `CombinedScreenLeaf` `RefutationTree` Tests -/

theorem positive_periodicScreenLeaf_exactVal_refuted :
    checkPeriodicScreenLeaf (.periodicExp 19 15)
      { exactVals := [(19, 15)], prefixProd := 19, sigmaPrefix := 1 } 1000 = true ∧
    checkPeriodicScreenLeaf (.relationalFloor .div133Val7 1)
      { exactVals := [(7, 1), (19, 2)], prefixProd := 7, sigmaPrefix := 1 } 1000 = true ∧
    checkPeriodicScreenLeaf (.relationalFloor .div5219Val17 1)
      { exactVals := [(17, 1), (307, 1)], prefixProd := 17, sigmaPrefix := 1 } 1000 = true ∧
    checkPeriodicScreenLeaf (.relationalFloor .div93Val31 2)
      { exactVals := [(31, 2), (3, 2)], prefixProd := 31, sigmaPrefix := 1 } 1000 = true ∧
    checkPeriodicScreenLeaf (.relationalFloor .div10261Val31 2)
      { exactVals := [(31, 2), (331, 1)], prefixProd := 31, sigmaPrefix := 1 } 1000 = true := by
  decide

theorem negative_periodicScreenLeaf_valid_rejected :
    checkPeriodicScreenLeaf (.periodicExp 3 2)
      { exactVals := [(3, 2)], prefixProd := 81, sigmaPrefix := 121 } 1000 = false ∧
    checkPeriodicScreenLeaf (.relationalFloor .div133Val7 2)
      { exactVals := [(7, 2), (19, 2)], prefixProd := 7, sigmaPrefix := 1 } 1000 = false := by
  decide

/-- Pure-kernel `RefutationTree CombinedScreenLeaf` demonstrating legacy `targetBound`,
    lifted `TouchardCRTLeaf`, and `PeriodicScreenLeaf` working together for `N ≤ 10`. -/
def combinedScreenBound10Tree : RefutationTree CombinedScreenLeaf :=
  .splitPrimePower 3 1
    (.splitBipartition 3 [(1, .leaf (.touchardCRT .uncondMod20250000)),
                          (3, .leaf (.touchardCRT .uncondMod20250000))])
    (.leaf (.periodicScreen (.periodicExp 3 1)))
    (.leaf (.legacy .targetBound))

theorem positive_refutationTree_combinedScreen_bound10 :
    checkRefutationTree checkCombinedScreenLeaf combinedScreenBound10Tree 10 = true := by
  decide

theorem no_qpn_le_10_via_combinedScreen (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp) :
    ∀ N ≤ 10, ¬ IsQuasiperfect N :=
  checkRefutationTree_combinedScreen_sound_of_cert h_omega combinedScreenBound10Tree 10
    positive_refutationTree_combinedScreen_bound10

end UALBF.Certificate.SoundnessTests
