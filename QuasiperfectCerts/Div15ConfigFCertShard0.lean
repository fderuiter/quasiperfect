import Quasiperfect.Kernel.Div15ConfigFCore
/-! Pure-kernel `Div15ConfigF` shard 0: `17 ∤ N` subcase and all covers. Zero Mathlib; `rfl`. -/

namespace UALBF.QPN.Div15ConfigF

set_option maxHeartbeats 8000000 in
theorem configF_no17_cover_ok : checkNo17Q1Cover = true := rfl
set_option maxHeartbeats 8000000 in
theorem configF_no17_q23_ok : checkNo17SmallQ1 23 165 = true := rfl
set_option maxHeartbeats 8000000 in
theorem configF_no17_q43_ok : checkNo17SmallQ1 43 89 = true := rfl
set_option maxHeartbeats 8000000 in
theorem configF_no17_ge67_ok :
    no17Ge67SpecsF.all (fun e => checkNo17Ge67One e.1 e.2.1 e.2.2) = true := rfl
set_option maxHeartbeats 8000000 in
theorem configF_q1_cover_ok : checkQ1Cover q1SpecsF = true := rfl
set_option maxHeartbeats 8000000 in
theorem configF_p2_cover_ok :
    UALBF.QPN.Div15ConfigDE.checkP2Cover UALBF.QPN.Div15Omega20.N3 UALBF.QPN.Div15Omega20.S3
      485 p2SpecsF = true := rfl
theorem configF_127_ub3_ok :
    UALBF.QPN.Div15ConfigDE.checkUB3
      (Nat.mul UALBF.QPN.Div15Omega20.N3 (UALBF.QPN.Div15ConfigB.pow4 127))
      (Nat.mul UALBF.QPN.Div15Omega20.S3 (UALBF.QPN.Div15ConfigB.sigma4 127)) 8601 = true := rfl

end UALBF.QPN.Div15ConfigF
