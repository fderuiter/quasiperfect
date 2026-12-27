import Quasiperfect.Kernel.SigmaSmoothnessCore
/-! Pure-kernel `B = 331` smoothness-exclusion shard `41` (`242160 ≤ p < 249840`, `R331_t2`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard41_331_ok : checkWheelTree331 R331_t2 8072 8 = true := rfl

end UALBF.QPN.SigmaSmoothness281
