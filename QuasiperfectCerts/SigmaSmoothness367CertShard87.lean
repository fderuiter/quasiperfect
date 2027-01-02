import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `87` (`4838610 ≤ p < 4961490`, `R367_r7`, mode `3`).
    Covers wheel-30 blocks `[161287, 165383)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 64000000

theorem shard87_367_ok : checkWheelTree367 R367_r7 3 161287 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
