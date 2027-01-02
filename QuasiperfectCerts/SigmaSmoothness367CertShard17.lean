import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `17` (`130770 ≤ p < 138450`, `R367_t2`, mode `0`).
    Covers wheel-30 blocks `[4359, 4615)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 32000000

theorem shard17_367_ok : checkWheelTree367 R367_t2 0 4359 8 = true := rfl

end UALBF.QPN.SigmaSmoothness281
