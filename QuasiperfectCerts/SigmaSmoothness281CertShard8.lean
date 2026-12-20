import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `8` (`32771 ≤ p < 36867`, `R281`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard8_ok : checkOddTree R281 32771 11 = true := rfl

end UALBF.QPN.SigmaSmoothness281
