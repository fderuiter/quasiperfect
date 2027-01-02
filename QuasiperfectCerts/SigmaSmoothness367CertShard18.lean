import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `18` (`138450 ≤ p < 146130`, `R367_t2`, mode `0`).
    Covers wheel-30 blocks `[4615, 4871)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 32000000

theorem shard18_367_ok : checkWheelTree367 R367_t2 0 4615 8 = true := rfl

end UALBF.QPN.SigmaSmoothness281
