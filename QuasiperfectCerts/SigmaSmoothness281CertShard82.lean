import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `82` (`950275 ≤ p < 966659`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard82_ok : checkOddTree R281_high 950275 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
