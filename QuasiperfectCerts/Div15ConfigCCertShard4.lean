import Quasiperfect.Kernel.Div15ConfigCCore
/-! Pure-kernel `Div15ConfigC` shard 4: Pos 2 tail (`p_2 ≥ 239`) and Pos 3 (sextic root refutation).
    Zero Mathlib imports; verified strictly by `rfl`. -/

namespace UALBF.QPN.Div15ConfigC

set_option maxHeartbeats 8000000 in
theorem configC_pos2_tail_ok : checkPos2List p2SpecsC_tail = true := rfl

set_option maxHeartbeats 8000000 in
theorem configC_pos3_ok : checkPos3List p2SpecsC = true := rfl

end UALBF.QPN.Div15ConfigC
