import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `9` (`36867 ≤ p < 40963`, `R281`).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard9_ok : checkOddTree R281 36867 11 = true := rfl

end UALBF.QPN.SigmaSmoothness281
