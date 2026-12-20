import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `72` (`786435 ≤ p < 802819`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard72_ok : checkOddTree R281_high 786435 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
