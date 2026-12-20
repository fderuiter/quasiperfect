import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `37` (`237571 ≤ p < 245763`, `R281_mid`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard37_ok : checkOddTree R281_mid 237571 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
