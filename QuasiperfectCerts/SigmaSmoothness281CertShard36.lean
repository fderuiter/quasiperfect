import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `36` (`229379 ≤ p < 237571`, `R281_mid`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard36_ok : checkOddTree R281_mid 229379 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
