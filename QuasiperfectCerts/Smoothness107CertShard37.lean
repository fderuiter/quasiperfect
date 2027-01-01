import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `37` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 12 leaves).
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

def shard37State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 92391,
    eDen := 53856,
    uNum := 3726437,
    uDen := 2181168,
    lNum := 21038267218129560468443,
    lDen := 12314176543547229859209,
    mask := 145,
    bit := 256 }

noncomputable def shard37Certs : BTree SubsetStraddleCert :=
  (bn 198387986 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (6, [(pm 5)]), (4, []), (6, []), (4, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov)⟩
  (bn 123390226 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (6, []), (2, []), (30, []), (4, []), (6, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 78551314 ⟨[(2, []), (16, [m3, (cp 23), m8, m8]), (4, []), (12, []), (30, []), (6, []), (2, []), (22, []), (4, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 51890450 ⟨[(4, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (4, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 112691474 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (4, []), (6, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 127973650 ⟨[(2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (6, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 125180178 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (6, []), (22, []), (4, []), (6, []), (4, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov)⟩ be be)
  be))
  (bn 413264146 ⟨[(30, []), (10, [m3]), (16, [m3, (cp 23), m8, m8]), (4, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (6, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 380934418 ⟨[(30, []), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (30, []), (2, []), (22, []), (4, []), (6, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 305457426 ⟨[(30, []), (4, []), (4, []), (6, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (6, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 474859794 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (6, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 427940114 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)))

theorem shard37_ok : checkFixedMaxPrimeShard 103 71 13 shard37State shard37Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
