import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `15` (`61443 ≤ p < 65539`, `R281`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard15_ok : checkOddTree R281 61443 11 = true := rfl

end UALBF.QPN.SigmaSmoothness281
