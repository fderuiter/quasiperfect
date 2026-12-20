import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `75` (`835587 ≤ p < 851971`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard75_ok : checkOddTree R281_high 835587 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
