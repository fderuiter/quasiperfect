import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `26` (`147459 ≤ p < 155651`, `R281_mid`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard26_ok : checkOddTree R281_mid 147459 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
