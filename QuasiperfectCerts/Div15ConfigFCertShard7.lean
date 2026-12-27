import Quasiperfect.Kernel.Div15ConfigFCore
/-! Pure-kernel `Div15ConfigF` shard 7: `O2` for `q_1 = 127, p_2 ∈ [128, 2900]`. Zero Mathlib; `rfl`. -/

namespace UALBF.QPN.Div15ConfigF

set_option maxHeartbeats 8000000 in
theorem configF_o2_127_0_ok : checkO2Range 127 128 2900 = true := rfl

end UALBF.QPN.Div15ConfigF
