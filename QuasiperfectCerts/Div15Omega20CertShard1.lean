import Quasiperfect.Kernel.Div15Omega20Core
/-! Pure-kernel `Div15Omega20` certificate shard 1: 46 non-dominant `(p_2, p_3)` pairs
    covering 3,622 mod-24 triples. Zero Mathlib imports; verified strictly by `decide`. -/

namespace UALBF.QPN.Div15Omega20

theorem other_pairs_valid : checkPairsList otherPairs = true := by decide

end UALBF.QPN.Div15Omega20
