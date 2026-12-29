import Quasiperfect.Kernel.Div3Omega22Core
/-! Pure-kernel assembly of the `Div3Omega22` (`3 ∣ N, 5 ∤ N, ω(N) = 8, Ω(N) = 22`) certificate.
    Zero Mathlib imports; zero `sorry`; zero `native_decide`. -/

namespace UALBF.QPN.Div3Omega22

theorem div3Omega22_p1_all_ok : checkDiv3Omega22 .p1All = true := by decide
theorem div3Omega22_p1_cover_ok : checkDiv3Omega22 .p1Cover = true := by decide
theorem div3Omega22_p2_specs_ok : checkDiv3Omega22 .p2Specs = true := by decide
theorem div3Omega22_p2_cover_ok : checkDiv3Omega22 .p2Cover = true := by decide
theorem div3Omega22_pairs_ok : checkDiv3Omega22 .pairs = true := by decide

theorem div3Omega22_full_ok : checkDiv3Omega22 .full = true := by
  unfold checkDiv3Omega22
  rw [show checkP1All = true from div3Omega22_p1_all_ok,
      show checkP1Cover = true from div3Omega22_p1_cover_ok,
      show checkP2SpecsAll p2Specs = true from div3Omega22_p2_specs_ok,
      show checkP2SpecsCover p2Specs = true from div3Omega22_p2_cover_ok,
      show checkPairsList allPairs = true from div3Omega22_pairs_ok]
  rfl

end UALBF.QPN.Div3Omega22
