import Quasiperfect.Kernel.Div15Omega20Core
/-! Pure-kernel `Div15Omega20` certificate shard 0: `p_2` filter, `p_3` specs & coverage,
    and `(167, 449)` `p_4` upper bound. Zero Mathlib imports; verified strictly by `decide`. -/

namespace UALBF.QPN.Div15Omega20

theorem p2_all_valid : checkP2All = true := by decide
theorem p3_specs_all_valid : checkP3SpecsAll p3Specs = true := by decide
theorem p3_specs_cover_valid : checkP3SpecsCover p3Specs = true := by decide
theorem pair_167_449_ub_valid :
    checkP4UpperBound N5_167_449 S5_167_449 107960 = true := by decide

/-- Direct `m = 2` frontier `omegaCeiling` entries (`7^42` over `3^4 * 5^6`, `rem = 1`). -/
def frontier_m2_omegaCeiling_entries : List UALBF.QPN.ReflectiveCertCore.Entry :=
  [{ p := 7, e := 42, fixed := false }, { p := 5, e := 6, fixed := true },
   { p := 3, e := 4, fixed := true }]

theorem frontier_m2_omegaCeiling_valid :
    checkDiv15Omega20 (.omegaCeiling frontier_m2_omegaCeiling_entries 1) = true := by decide

/-- Direct `m = 2` partial-prefix `cofactorPowDvd` entries (`5^12` over `3^4`, `rem = 1`). -/
def frontier_cofactorPowDvd_entries : List UALBF.QPN.ReflectiveCertCore.Entry :=
  [{ p := 5, e := 12, fixed := true }, { p := 3, e := 4, fixed := true }]

theorem frontier_cofactorPowDvd_valid :
    checkDiv15Omega20 (.cofactorPowDvd frontier_cofactorPowDvd_entries 1 0) = true := by decide

end UALBF.QPN.Div15Omega20
