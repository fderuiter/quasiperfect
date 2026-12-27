import Quasiperfect.Kernel.Div15ConfigCCore
/-! Pure-kernel `Div15ConfigC` shard 0: `17 ∤ N` subcase and all coverage checks.
    Zero Mathlib imports; verified strictly by `rfl`. -/

namespace UALBF.QPN.Div15ConfigC

set_option maxHeartbeats 4000000 in
theorem configC_no17_cover_ok : checkNo17Cover no17SpecsC = true := rfl

set_option maxHeartbeats 4000000 in
theorem configC_no17_list_ok : checkNo17List no17SpecsC = true := rfl

set_option maxHeartbeats 4000000 in
theorem configC_pos0_cover_ok : checkPos0Cover pos0SpecsC = true := rfl

set_option maxHeartbeats 4000000 in
theorem configC_p2_cover_ok :
    UALBF.QPN.Div15ConfigDE.checkP2Cover UALBF.QPN.Div15Omega20.N3 UALBF.QPN.Div15Omega20.S3
      485 p2SpecsC = true := rfl

end UALBF.QPN.Div15ConfigC
