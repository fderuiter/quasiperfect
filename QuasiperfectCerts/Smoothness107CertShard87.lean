import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `87` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 7 leaves).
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

def shard87State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 11, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 57783,
    eDen := 32640,
    uNum := 1043493,
    uDen := 589560,
    lNum := 1405872766484437377409521483559259,
    lDen := 794300362488231341670016146930609,
    mask := 41,
    bit := 256 }

noncomputable def shard87Certs : BTree SubsetStraddleCert :=
  (bn 93160088 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (30, []), (4, []), (2, []), (2, []), (16, []), (12, []), (18, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 8512152 ⟨[(16, [m3, (pm 23), m8, m8]), (4, []), (2, []), (30, []), (6, [(cp 11)]), (2, []), (16, []), (12, []), (18, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 5718680 ⟨[(2, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (16, []), (12, []), (18, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 0 12 [(cp 11), (pm 7), (cp 37), (pm 23)] (sp 8 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov) ov)⟩ be be)
  (bn 81801880 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, [(cp 11)]), (22, []), (2, []), (16, []), (12, []), (18, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 2 12 [(cp 11), (pm 7), (pm 37), (pm 23)] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 8 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov) ov))⟩ be be))
  (bn 295223960 ⟨[(30, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (2, []), (30, []), (2, []), (16, []), (12, []), (18, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 227582616 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (2, []), (6, [(cp 11)]), (2, []), (16, []), (12, []), (18, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 327336600 ⟨[(30, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (2, []), (30, []), (2, []), (16, []), (12, []), (18, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))

theorem shard87_ok : checkFixedMaxPrimeShard 103 71 13 shard87State shard87Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
