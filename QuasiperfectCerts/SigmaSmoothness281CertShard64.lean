import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `64` (`655363 ≤ p < 671747`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard64_ok : checkOddTree R281_high 655363 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
