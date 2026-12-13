import Quasiperfect.Kernel.SigmaSmoothness139Core
/-! Pure-kernel smoothness-exclusion shard `2` (`4099 ≤ p < 6147`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness139

set_option maxHeartbeats 4000000

theorem shard2_ok : checkOddTree 4099 10 = true := rfl

end UALBF.QPN.SigmaSmoothness139
