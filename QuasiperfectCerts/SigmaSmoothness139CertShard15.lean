import Quasiperfect.Kernel.SigmaSmoothness139Core
/-! Pure-kernel smoothness-exclusion shard `15` (`30723 ≤ p < 32771`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness139

set_option maxHeartbeats 4000000

theorem shard15_ok : checkOddTree 30723 10 = true := rfl

end UALBF.QPN.SigmaSmoothness139
