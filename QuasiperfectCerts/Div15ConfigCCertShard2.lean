import Quasiperfect.Kernel.Div15ConfigCCore
/-! Pure-kernel `Div15ConfigC` shard 2: Pos 0 second half (`q ≥ 229`) and Pos 1.
    Zero Mathlib imports; verified strictly by `rfl`. -/

namespace UALBF.QPN.Div15ConfigC

set_option maxHeartbeats 8000000 in
theorem configC_pos0_1_ok : checkPos0List pos0SpecsC1 = true := rfl

set_option maxHeartbeats 8000000 in
theorem configC_pos1_ok : checkPos1List p2SpecsC = true := rfl

end UALBF.QPN.Div15ConfigC
