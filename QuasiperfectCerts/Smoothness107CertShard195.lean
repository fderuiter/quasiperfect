import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `195` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 4 leaves).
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

def shard195State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 8763755,
    eDen := 4700160,
    uNum := 8763755,
    uDen := 4700160,
    lNum := 2756670473208900255097975563885535344373722960273,
    lDen := 1478472472766559086919812989614291174413210640625,
    mask := 62,
    bit := 256 }

noncomputable def shard195Certs : BTree SubsetStraddleCert :=
  (bn 343938016 ⟨[(30, []), (2, []), (2, []), (22, []), (8, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 8 16 [(pm 31), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov) ov)⟩
  (bn 163840992 ⟨[(2, []), (4, []), (2, []), (2, []), (30, []), (8, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩
  (bn 75695072 ⟨[(2, []), (2, []), (10, [(cp 43), (pm 37)]), (4, []), (8, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 8 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩ be be)
  be)
  (bn 353108960 ⟨[(30, []), (2, []), (4, []), (12, []), (30, []), (8, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩ be be))

theorem shard195_ok : checkFixedMaxPrimeShard 103 71 13 shard195State shard195Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
