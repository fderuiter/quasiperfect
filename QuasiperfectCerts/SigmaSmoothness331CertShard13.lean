import Quasiperfect.Kernel.SigmaSmoothnessCore
/-! Pure-kernel `B = 331` smoothness-exclusion shard `13` (`50130 ≤ p < 53970`, `R331`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard13_331_ok : checkWheelTree331 R331 1671 7 = true := rfl

end UALBF.QPN.SigmaSmoothness281
