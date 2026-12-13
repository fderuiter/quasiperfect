import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `2` (`B = 97`, 3 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness97Cert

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

def shard2State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 3,
    eNum := 273,
    eDen := 144,
    uNum := 11011,
    uDen := 5832,
    lNum := 1772232482603,
    lDen := 938722641129,
    mask := 21,
    bit := 64 }

noncomputable def shard2Certs : BTree SubsetStraddleCert :=
  (bn 21364821 ⟨[(2, []), (4, []), (6, []), (12, []), (6, []), (4, []), (4, [])], (sp 5 10 [(pm 29), m3] st ov)⟩
  (bn 18481237 ⟨[(2, []), (2, []), (4, []), (12, []), (6, []), (4, []), (4, [])], (sp 5 10 [(pm 29), m3] st (sp 1 12 [(pm 5), (cp 7), (pm 37), (pm 23)] (sp 0 8 [m8, m8] st ov) ov))⟩ be be)
  (bn 29392981 ⟨[(2, []), (4, []), (4, []), (6, []), (6, []), (4, []), (4, [])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be))

theorem shard2_ok : checkSmoothnessShard 13 shard2State shard2Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
