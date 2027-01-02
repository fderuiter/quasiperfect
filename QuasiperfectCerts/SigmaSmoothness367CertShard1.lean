import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `1` (`7890 ≤ p < 15570`, `R367_t1`, mode `0`).
    Covers wheel-30 blocks `[263, 519)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 32000000

theorem shard1_367_ok : checkWheelTree367 R367_t1 0 263 8 = true := rfl

end UALBF.QPN.SigmaSmoothness281
