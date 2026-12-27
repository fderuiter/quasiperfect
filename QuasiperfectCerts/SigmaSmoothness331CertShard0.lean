import Quasiperfect.Kernel.SigmaSmoothnessCore
/-! Pure-kernel `B = 331` smoothness-exclusion shard `0` (`3 ≤ p < 4050`, `R331`).
    Checks all 45 odd primes `< 210` directly and covers wheel-30 blocks `[7, 135)`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard0_331_small_ok :
    checkPrimeList331 R331 smallOddPrimes210 = true := rfl

theorem shard0_331_ok : checkWheelTree331 R331 7 7 = true := rfl

end UALBF.QPN.SigmaSmoothness281
