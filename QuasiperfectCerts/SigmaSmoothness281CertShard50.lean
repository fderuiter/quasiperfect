import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `50` (`425987 ≤ p < 442371`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard50_ok : checkOddTree R281_high 425987 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
