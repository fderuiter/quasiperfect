import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `65` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 8 leaves).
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

def shard65State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [7, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 3,
    eNum := 2163,
    eDen := 1224,
    uNum := 865509,
    uDen := 489804,
    lNum := 253772818903689481,
    lDen := 143613780751599921,
    mask := 5,
    bit := 256 }

noncomputable def shard65Certs : BTree SubsetStraddleCert :=
  (bn 241991761 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (2, []), (4, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 172019793 ⟨[(10, [m3]), (4, []), (2, []), (2, []), (30, []), (22, []), (4, []), (12, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(pm 5), (cp 7), (cp 37), (pm 23)] st ov) ov)⟩
  (bn 73502801 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (22, []), (4, []), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 1 12 [(pm 5), (cp 7), (pm 37), (pm 23)] st (sp 0 8 [m8, m8] (sp 7 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov) ov)))⟩
  (bn 38903889 ⟨[(4, []), (2, []), (6, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 195072081 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (2, []), (22, []), (4, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 390873169 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (12, []), (30, []), (30, []), (4, []), (12, []), (4, [])], (sp 4 12 [(pm 5), (cp 7), (cp 37), (pm 23)] st (sp 1 8 [m8, m8] (sp 9 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (pm 13), m8] st ov) ov))⟩
  (bn 381702225 ⟨[(30, []), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (30, []), (22, []), (4, []), (12, []), (4, [])], (sp 4 12 [(pm 5), (cp 7), (cp 37), (pm 23)] (sp 1 10 [m8, m8, (cp 73)] (sp 8 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov) ov) ov)⟩ be be)
  (bn 491356241 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (12, []), (4, []), (2, []), (4, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 4 12 [(pm 5), (cp 7), (pm 37), (pm 23)] (sp 2 8 [m8, m8] (sp 9 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (pm 13), m8] st ov) ov) ov) ov)⟩ be be)))

theorem shard65_ok : checkFixedMaxPrimeShard 103 71 13 shard65State shard65Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
