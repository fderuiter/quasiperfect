import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `38` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 5 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness101Cert

open UALBF.QPN.SmoothnessStraddle

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private abbrev m8 := ExpWitness.mod8
private abbrev m3 := ExpWitness.mod3
private abbrev cp := ExpWitness.coprime
private abbrev pm := ExpWitness.primeMod8
private abbrev st := StraddleTree.starve
private abbrev ov := StraddleTree.overflow
private abbrev sp := StraddleTree.split
private abbrev bn := @BTree.node SubsetStraddleCert
private abbrev be : BTree SubsetStraddleCert := BTree.empty

def shard38State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 11, 7, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 6,
    eNum := 8253245,
    eDen := 4423680,
    uNum := 67204995,
    uDen := 36126720,
    lNum := 858774353088656436582066297431803713,
    lDen := 461743184386987507294698320428140625,
    mask := 62,
    bit := 128 }

noncomputable def shard38Certs : BTree SubsetStraddleCert :=
  (bn 3281146 ⟨[(2, []), (2, []), (12, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 2695418 ⟨[(2, []), (4, []), (30, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 1450234 ⟨[(2, []), (6, []), (12, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 17342714 ⟨[(2, []), (4, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 9478394 ⟨[(4, []), (2, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be))

theorem shard38_ok : checkFixedMaxPrimeShard 97 67 11 shard38State shard38Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
