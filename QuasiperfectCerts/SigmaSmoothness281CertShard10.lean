import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `10` (`40963 ≤ p < 45059`, `R281`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard10_ok : checkOddTree R281 40963 11 = true := rfl

end UALBF.QPN.SigmaSmoothness281
