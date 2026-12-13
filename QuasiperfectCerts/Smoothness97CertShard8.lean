import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `8` (`B = 97`, 3 leaves).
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

def shard8State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 1,
    eNum := 3,
    eDen := 2,
    uNum := 121,
    uDen := 81,
    lNum := 121,
    lDen := 81,
    mask := 1,
    bit := 64 }

noncomputable def shard8Certs : BTree SubsetStraddleCert :=
  (bn 15334661 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 7306501 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 33209605 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))

theorem shard8_ok : checkSmoothnessShard 13 shard8State shard8Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
