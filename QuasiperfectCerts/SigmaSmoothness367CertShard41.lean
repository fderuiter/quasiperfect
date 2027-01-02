import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `41` (`368850 ≤ p < 384210`, `R367_t3`, mode `0`).
    Covers wheel-30 blocks `[12295, 12807)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 32000000

theorem shard41_367_ok : checkWheelTree367 R367_t3 0 12295 9 = true := rfl

end UALBF.QPN.SigmaSmoothness281
