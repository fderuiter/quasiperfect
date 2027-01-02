import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `222` (`9876690 ≤ p < 10122450`, `R367_r5`, mode `2`).
    Covers wheel-30 blocks `[329223, 337415)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 64000000

theorem shard222_367_ok : checkWheelTree367 R367_r5 2 329223 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
