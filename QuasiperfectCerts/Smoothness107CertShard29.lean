import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `29` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 3 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness107Cert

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

def shard29State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 1570647,
    eDen := 861696,
    uNum := 1144016159,
    uDen := 630357552,
    lNum := 6458748035965775063812001,
    lDen := 3558797021085149429311401,
    mask := 177,
    bit := 256 }

noncomputable def shard29Certs : BTree SubsetStraddleCert :=
  (bn 290753306 ⟨[(30, []), (4, []), (2, []), (6, []), (30, []), (2, []), (4, []), (2, []), (6, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 107498266 ⟨[(2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (6, []), (4, []), (4, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov)⟩ be be)
  (bn 491391770 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (12, []), (6, []), (4, []), (2, []), (6, []), (4, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 2 8 [m8, m8] st (sp 7 10 [(pm 29), (cp 79)] st ov)) ov)⟩ be be))

theorem shard29_ok : checkFixedMaxPrimeShard 103 71 13 shard29State shard29Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
