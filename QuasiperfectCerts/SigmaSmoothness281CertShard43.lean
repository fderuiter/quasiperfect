import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `43` (`311299 ≤ p < 327683`, `R281_high`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard43_ok : checkOddTree R281_high 311299 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
