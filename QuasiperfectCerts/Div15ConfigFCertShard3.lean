import Quasiperfect.Kernel.Div15ConfigFCore
/-! Pure-kernel `Div15ConfigF` shard 3: `O1` for `q_1 = 127, p_2 ∈ [128, 2900]`. Zero Mathlib; `rfl`. -/

namespace UALBF.QPN.Div15ConfigF

set_option maxHeartbeats 8000000 in
theorem configF_o1_127_0_ok : checkO1Range 127 128 2900 = true := rfl

end UALBF.QPN.Div15ConfigF
