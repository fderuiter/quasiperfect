import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `217` (`8647890 ≤ p < 8893650`, `R367_r5`, mode `2`).
    Covers wheel-30 blocks `[288263, 296455)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 64000000

theorem shard217_367_ok : checkWheelTree367 R367_r5 2 288263 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
