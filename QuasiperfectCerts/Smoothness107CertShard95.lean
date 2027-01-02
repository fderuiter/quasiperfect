import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `95` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 8 leaves).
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

def shard95State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [11, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 3399,
    eDen := 2040,
    uNum := 3399,
    uDen := 2040,
    lNum := 4579390118841815561594532519737,
    lDen := 2748444160858931978096941684881,
    mask := 9,
    bit := 256 }

noncomputable def shard95Certs : BTree SubsetStraddleCert :=
  (bn 256610448 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (22, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 97693840 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (6, []), (2, []), (6, [(cp 11)]), (22, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 94752912 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (30, []), (4, []), (2, []), (30, []), (22, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov) ov)⟩
  (bn 47112336 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (12, []), (30, []), (6, []), (2, []), (30, []), (6, [(cp 11)]), (16, []), (12, []), (16, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 241934480 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(cp 11)]), (16, []), (12, []), (16, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 12 [(cp 11), (pm 7), (pm 37), (pm 23)] (sp 1 8 [m8, m8] st ov) ov))⟩ be be))
  (bn 438677648 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (30, []), (4, []), (2, []), (6, [(cp 11)]), (22, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 384094352 ⟨[(30, []), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (30, []), (2, []), (30, []), (22, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 4 12 [(cp 11), (pm 7), (cp 37), (pm 23)] st ov))⟩ be be)
  (bn 510177424 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (12, []), (2, []), (6, [(cp 11)]), (22, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))

theorem shard95_ok : checkFixedMaxPrimeShard 103 71 13 shard95State shard95Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
