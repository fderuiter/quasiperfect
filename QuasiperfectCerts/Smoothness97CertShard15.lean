import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `15` (`B = 97`, 3 leaves).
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

def shard15State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 11, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 7293,
    eDen := 3840,
    uNum := 7293,
    uDen := 3840,
    lNum := 64681827173786748303934845090097,
    lDen := 34064026014700475192681156961801,
    mask := 57,
    bit := 64 }

noncomputable def shard15Certs : BTree SubsetStraddleCert :=
  (bn 8921316 ⟨[(4, []), (4, []), (2, []), (2, []), (6, []), (16, []), (12, [])], (sp 3 8 [m8, m8] st ov)⟩
  (bn 2392292 ⟨[(16, [m3, (pm 23), m8, m8]), (6, []), (6, []), (2, []), (6, []), (16, []), (12, [])], (sp 3 8 [m8, m8] st ov)⟩ be be)
  (bn 16875748 ⟨[(2, []), (30, []), (6, []), (2, []), (6, []), (16, []), (12, [])], (sp 3 8 [m8, m8] st ov)⟩ be be))

theorem shard15_ok : checkSmoothnessShard 13 shard15State shard15Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
