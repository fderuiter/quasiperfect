import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `79` (`901123 ≤ p < 917507`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard79_ok : checkOddTree R281_high 901123 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
