import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `40` (`262147 ≤ p < 278531`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard40_ok : checkOddTree R281_high 262147 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
