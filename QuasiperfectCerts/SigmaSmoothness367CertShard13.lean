import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `13` (`100050 ≤ p < 107730`, `R367_t1`, mode `0`).
    Covers wheel-30 blocks `[3335, 3591)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 32000000

theorem shard13_367_ok : checkWheelTree367 R367_t1 0 3335 8 = true := rfl

end UALBF.QPN.SigmaSmoothness281
