import Quasiperfect.Kernel.SigmaSmoothness139Core
/-! Pure-kernel smoothness-exclusion shard `8` (`16387 ≤ p < 18435`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness139

set_option maxHeartbeats 4000000

theorem shard8_ok : checkOddTree 16387 10 = true := rfl

end UALBF.QPN.SigmaSmoothness139
