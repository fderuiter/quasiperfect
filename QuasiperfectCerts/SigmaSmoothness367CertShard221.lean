import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `221` (`9630930 ≤ p < 9876690`, `R367_r5`, mode `2`).
    Covers wheel-30 blocks `[321031, 329223)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 64000000

theorem shard221_367_ok : checkWheelTree367 R367_r5 2 321031 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
