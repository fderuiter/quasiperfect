import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `35` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 4 leaves).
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

def shard35State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1755429,
    eDen := 969408,
    uNum := 70802303,
    uDen := 39261024,
    lNum := 6405435731822337411976534765165567648186363,
    lDen := 3551918489142006281504294180774121811024329,
    mask := 209,
    bit := 256 }

noncomputable def shard35Certs : BTree SubsetStraddleCert :=
  (bn 426806546 ⟨[(30, []), (10, [m3]), (4, []), (2, []), (4, []), (6, []), (2, []), (4, []), (16, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 167882002 ⟨[(10, [m3]), (4, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (16, []), (6, []), (4, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 113298706 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (2, []), (30, []), (4, []), (16, []), (6, []), (4, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov))⟩ be be)
  be)
  (bn 454593810 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (6, []), (12, []), (2, []), (4, []), (16, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))

theorem shard35_ok : checkFixedMaxPrimeShard 103 71 13 shard35State shard35Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
