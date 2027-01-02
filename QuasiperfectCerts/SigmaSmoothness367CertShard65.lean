import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `65` (`2135250 ≤ p < 2258130`, `R367_r7`, mode `3`).
    Covers wheel-30 blocks `[71175, 75271)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 64000000

theorem shard65_367_ok : checkWheelTree367 R367_r7 3 71175 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
