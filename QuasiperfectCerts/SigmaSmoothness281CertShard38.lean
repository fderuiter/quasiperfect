import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `38` (`245763 ≤ p < 253955`, `R281_mid`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard38_ok : checkOddTree R281_mid 245763 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
