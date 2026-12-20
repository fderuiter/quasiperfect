import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `83` (`966659 ≤ p < 983043`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard83_ok : checkOddTree R281_high 966659 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
