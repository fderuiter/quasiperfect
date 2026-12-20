import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `78` (`884739 ≤ p < 901123`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard78_ok : checkOddTree R281_high 884739 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
