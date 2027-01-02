import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `165` (`8525010 ≤ p < 8647890`, `R367_r3_11`, mode `1`).
    Covers wheel-30 blocks `[284167, 288263)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 64000000

theorem shard165_367_ok : checkWheelTree367 R367_r3_11 1 284167 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
