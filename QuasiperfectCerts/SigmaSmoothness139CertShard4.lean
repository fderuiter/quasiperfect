import Quasiperfect.Kernel.SigmaSmoothness139Core
/-! Pure-kernel smoothness-exclusion shard `4` (`8195 ≤ p < 10243`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness139

set_option maxHeartbeats 4000000

theorem shard4_ok : checkOddTree 8195 10 = true := rfl

end UALBF.QPN.SigmaSmoothness139
