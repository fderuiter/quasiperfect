import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `62` (`622595 ≤ p < 638979`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard62_ok : checkOddTree R281_high 622595 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
