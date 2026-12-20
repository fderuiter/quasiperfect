import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `13` (`53251 ≤ p < 57347`, `R281`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard13_ok : checkOddTree R281 53251 11 = true := rfl

end UALBF.QPN.SigmaSmoothness281
