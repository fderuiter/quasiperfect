import Quasiperfect.Kernel.Div15ConfigFCore
/-! Pure-kernel `Div15ConfigF` shard 5: `O1` for `q_1 = 127, p_2 ∈ [2921, 8601]`. Zero Mathlib; `rfl`. -/

namespace UALBF.QPN.Div15ConfigF

set_option maxHeartbeats 8000000 in
theorem configF_o1_127_2_ok : checkO1Range 127 2921 3000 = true := rfl
set_option maxHeartbeats 8000000 in
theorem configF_o1_127_3_ok : checkO1Range 127 3001 8601 = true := rfl

end UALBF.QPN.Div15ConfigF
