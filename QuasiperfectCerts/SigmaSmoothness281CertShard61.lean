import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `61` (`606211 ≤ p < 622595`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard61_ok : checkOddTree R281_high 606211 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
