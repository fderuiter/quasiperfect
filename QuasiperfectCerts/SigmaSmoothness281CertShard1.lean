import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `1` (`4099 ≤ p < 8195`, `R281`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard1_ok : checkOddTree R281 4099 11 = true := rfl

end UALBF.QPN.SigmaSmoothness281
