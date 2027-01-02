import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `213` (`7664850 ≤ p < 7910610`, `R367_r5`, mode `2`).
    Covers wheel-30 blocks `[255495, 263687)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 64000000

theorem shard213_367_ok : checkWheelTree367 R367_r5 2 255495 13 = true := rfl

end UALBF.QPN.SigmaSmoothness281
