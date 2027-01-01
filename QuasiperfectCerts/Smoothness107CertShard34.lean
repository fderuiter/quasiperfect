import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `34` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 7 leaves).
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

def shard34State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 68289,
    eDen := 39168,
    uNum := 2754323,
    uDen := 1586304,
    lNum := 532983598837805151950892803,
    lDen := 306962556070901866507461609,
    mask := 49,
    bit := 256 }

noncomputable def shard34Certs : BTree SubsetStraddleCert :=
  (bn 304665362 ⟨[(30, []), (4, []), (4, []), (12, []), (2, []), (30, []), (22, []), (8, []), (6, []), (4, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 237024018 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (8, []), (6, []), (4, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 49513234 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (8, []), (6, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 255492882 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (4, []), (6, []), (12, []), (6, []), (2, []), (8, []), (6, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 1 8 [m8, m8] st ov))⟩ be be))
  (bn 434733842 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (4, []), (2, []), (8, []), (6, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 326927122 ⟨[(30, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (8, []), (6, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov) ov)⟩ be be)
  (bn 441258770 ⟨[(30, []), (10, [m3]), (4, []), (2, []), (12, []), (30, []), (4, []), (22, []), (8, []), (6, []), (4, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov)⟩ be be)))

theorem shard34_ok : checkFixedMaxPrimeShard 103 71 13 shard34State shard34Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
