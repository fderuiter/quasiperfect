import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `225` (`10613970 ≤ p < 10859730`, `R367_r5`, mode `2`).
    Covers wheel-30 blocks `[353799, 361991)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 64000000

theorem shard225_367_ok : checkWheelTree367 R367_r5 2 353799 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
