import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `87` (`1032195 ≤ p < 1048579`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard87_ok : checkOddTree R281_high 1032195 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
