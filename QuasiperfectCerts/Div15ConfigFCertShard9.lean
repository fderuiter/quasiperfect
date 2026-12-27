import Quasiperfect.Kernel.Div15ConfigFCore
/-! Pure-kernel `Div15ConfigF` shard 9: `O2` for `q_1 = 127, p_2 ∈ [2921, 8601]` and `q_1 ≥ 139`. Zero Mathlib; `rfl`. -/

namespace UALBF.QPN.Div15ConfigF

set_option maxHeartbeats 8000000 in
theorem configF_o2_127_2_ok : checkO2Range 127 2921 3000 = true := rfl
set_option maxHeartbeats 8000000 in
theorem configF_o2_127_3_ok : checkO2Range 127 3001 8601 = true := rfl
set_option maxHeartbeats 8000000 in
theorem configF_o2_rest_ok : checkO2List q1SpecsF_rest = true := rfl

end UALBF.QPN.Div15ConfigF
