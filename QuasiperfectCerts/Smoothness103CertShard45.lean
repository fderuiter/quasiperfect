import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `45` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 8 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness103Cert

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

def shard45State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 13, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 74841,
    eDen := 43200,
    uNum := 74841,
    uDen := 43200,
    lNum := 1727704859656103606854026688093365153354590449197064612941907445004811721695448647356999606833,
    lDen := 997272857668489129792223343830644509646690220965168166061507137352880273977432748629836044689,
    mask := 81,
    bit := 128 }

noncomputable def shard45Certs : BTree SubsetStraddleCert :=
  (bn 104270472 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (4, []), (12, []), (30, []), (6, []), (22, []), (16, []), (6, []), (12, []), (30, [])], (sp 2 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 1 8 [m8, m8] st (sp 10 36 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8, (cp 59), m8, (cp 13), m8] st ov)) ov)⟩
  (bn 73811592 ⟨[(10, [m3]), (16, [m3, (cp 23), m8, m8]), (2, []), (12, []), (30, []), (2, []), (4, []), (16, []), (6, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 67625608 ⟨[(10, [m3]), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (16, []), (6, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 53053064 ⟨[(2, []), (4, []), (2, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (4, []), (16, []), (6, []), (12, []), (30, [])], (sp 2 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st (sp 0 8 [m8, m8] (sp 9 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st (sp 6 10 [(pm 29), (cp 19)] st ov)) ov))⟩ be be)
  be)
  (bn 92336776 ⟨[(10, [m3]), (4, []), (4, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (6, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 128981640 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (4, []), (6, [(pm 5)]), (22, []), (16, []), (6, []), (12, []), (30, [])], (sp 4 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 1 8 [m8, m8] (sp 10 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov) ov) ov)⟩
  (bn 122737288 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (4, []), (2, []), (6, [(pm 5)]), (16, []), (6, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 130075272 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (2, []), (22, []), (16, []), (6, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))

theorem shard45_ok : checkFixedMaxPrimeShard 101 67 13 shard45State shard45Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
