import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `71` (`770051 ≤ p < 786435`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard71_ok : checkOddTree R281_high 770051 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
