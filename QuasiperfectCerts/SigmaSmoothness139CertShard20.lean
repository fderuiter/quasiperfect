import Quasiperfect.Kernel.SigmaSmoothness139Core
/-! Pure-kernel smoothness-exclusion shard `20` (`40963 ≤ p < 43011`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness139

set_option maxHeartbeats 4000000

theorem shard20_ok : checkOddTree 40963 10 = true := rfl

end UALBF.QPN.SigmaSmoothness139
