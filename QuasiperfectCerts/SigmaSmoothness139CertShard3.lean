import Quasiperfect.Kernel.SigmaSmoothness139Core
/-! Pure-kernel smoothness-exclusion shard `3` (`6147 ≤ p < 8195`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness139

set_option maxHeartbeats 4000000

theorem shard3_ok : checkOddTree 6147 10 = true := rfl

end UALBF.QPN.SigmaSmoothness139
