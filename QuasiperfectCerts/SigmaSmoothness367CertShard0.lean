import Quasiperfect.Kernel.SigmaSmoothness367Core
/-! Pure-kernel `B = 367` smoothness-exclusion shard `0` (`3 ≤ p < 7890`, `R367_t1`, mode `0`).
    Covers wheel-30 blocks `[7, 263)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 32000000

theorem shard0_367_small_ok :
    checkPrimeList367 R367 smallOddPrimes210 = true := rfl

theorem shard0_367_ok : checkWheelTree367 R367_t1 0 7 8 = true := rfl

end UALBF.QPN.SigmaSmoothness281
