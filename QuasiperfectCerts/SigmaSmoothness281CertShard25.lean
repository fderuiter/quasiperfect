import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `25` (`139267 ≤ p < 147459`, `R281_mid`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard25_ok : checkOddTree R281_mid 139267 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
