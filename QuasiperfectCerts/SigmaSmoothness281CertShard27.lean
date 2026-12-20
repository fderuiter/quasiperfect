import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `27` (`155651 ≤ p < 163843`, `R281_mid`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard27_ok : checkOddTree R281_mid 155651 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
