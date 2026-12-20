import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `30` (`180227 ≤ p < 188419`, `R281_mid`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard30_ok : checkOddTree R281_mid 180227 12 = true := rfl

end UALBF.QPN.SigmaSmoothness281
