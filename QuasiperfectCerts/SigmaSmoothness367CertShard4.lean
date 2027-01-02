import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `4` (`30930 ≤ p < 38610`, `R367_t1`, mode `0`).
    Covers wheel-30 blocks `[1031, 1287)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 32000000

theorem shard4_367_ok : checkWheelTree367 R367_t1 0 1031 8 = true := rfl

end UALBF.QPN.SigmaSmoothness281
