import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `39` (`253955 ≤ p < 262147`, `R281_mid`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard39_ok : checkOddTree R281_mid 253955 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
