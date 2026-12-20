import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `81` (`933891 ≤ p < 950275`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard81_ok : checkOddTree R281_high 933891 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
