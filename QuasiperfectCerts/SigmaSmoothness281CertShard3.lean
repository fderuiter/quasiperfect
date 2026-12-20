import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `3` (`12291 ≤ p < 16387`, `R281`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard3_ok : checkOddTree R281 12291 11 = true := rfl

end UALBF.QPN.SigmaSmoothness281
