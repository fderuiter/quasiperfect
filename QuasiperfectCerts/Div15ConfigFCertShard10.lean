import Quasiperfect.Kernel.Div15ConfigFCore
/-! Pure-kernel `Div15ConfigF` shard 10: `O3`, `O4`, and `O5`. Zero Mathlib; `rfl`. -/

namespace UALBF.QPN.Div15ConfigF

set_option maxHeartbeats 8000000 in
theorem configF_o3_ok : checkO3List p2SpecsF = true := rfl
set_option maxHeartbeats 8000000 in
theorem configF_o4_ok : checkO4List p2SpecsF = true := rfl
set_option maxHeartbeats 8000000 in
theorem configF_o5_ok : checkO5List p2SpecsF = true := rfl

end UALBF.QPN.Div15ConfigF
