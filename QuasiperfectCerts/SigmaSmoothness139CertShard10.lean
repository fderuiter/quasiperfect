import Quasiperfect.Kernel.SigmaSmoothness139Core
/-! Pure-kernel smoothness-exclusion shard `10` (`20483 ≤ p < 22531`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness139

set_option maxHeartbeats 4000000

theorem shard10_ok : checkOddTree 20483 10 = true := rfl

end UALBF.QPN.SigmaSmoothness139
