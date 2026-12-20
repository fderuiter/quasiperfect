import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `60` (`589827 ≤ p < 606211`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard60_ok : checkOddTree R281_high 589827 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
