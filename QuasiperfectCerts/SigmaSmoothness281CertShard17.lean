import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `17` (`73731 ≤ p < 81923`, `R281_mid`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard17_ok : checkOddTree R281_mid 73731 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
