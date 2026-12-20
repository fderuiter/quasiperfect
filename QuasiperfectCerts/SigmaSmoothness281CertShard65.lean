import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `65` (`671747 ≤ p < 688131`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard65_ok : checkOddTree R281_high 671747 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
