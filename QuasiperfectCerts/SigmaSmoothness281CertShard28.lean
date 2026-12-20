import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `28` (`163843 ≤ p < 172035`, `R281_mid`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard28_ok : checkOddTree R281_mid 163843 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
