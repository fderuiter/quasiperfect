import Quasiperfect.Kernel.SigmaSmoothness281Core
/-! Pure-kernel smoothness-exclusion shard `0` (`3 ≤ p < 4099`, `R281`).
    Checks odd primes `< 17` directly (`3, 5, 7, 11, 13`, skipping composite `15`)
    and covers `[17, 4113) ⊇ [17, 4099)` via `checkOddTree R281 17 11`.
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl`. -/

namespace UALBF.QPN.SigmaSmoothness281

set_option maxHeartbeats 8000000

theorem shard0_small_ok :
    (checkOddCandidate R281 3 &&
     checkOddCandidate R281 5 &&
     checkOddCandidate R281 7 &&
     checkOddCandidate R281 11 &&
     checkOddCandidate R281 13) = true := rfl

theorem shard0_hi_ok : checkOddTree R281 17 11 = true := rfl

end UALBF.QPN.SigmaSmoothness281
