import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `94` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 12 leaves).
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

def shard94State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 11, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 78177,
    eDen := 44880,
    uNum := 78177,
    uDen := 44880,
    lNum := 1339750952558480402515658028506776457,
    lDen := 769127362418924383682626258038783921,
    mask := 137,
    bit := 256 }

noncomputable def shard94Certs : BTree SubsetStraddleCert :=
  (bn 292784272 ⟨[(30, []), (4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (4, []), (16, []), (12, []), (16, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 92706960 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (30, []), (6, []), (2, []), (22, []), (4, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 47470736 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (30, []), (30, []), (22, []), (4, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 2 12 [(cp 11), (pm 7), (cp 37), (cp 23)] (sp 9 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov) ov)⟩
  (bn 17229968 ⟨[(4, []), (30, []), (6, []), (2, []), (30, []), (6, [(cp 11)]), (4, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 78030992 ⟨[(2, []), (16, [m3, (cp 23), m8, m8]), (4, []), (30, []), (6, []), (2, []), (6, [(cp 11)]), (4, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 157124752 ⟨[(10, [m3]), (4, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (4, []), (16, []), (12, []), (16, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 12 [(cp 11), (pm 7), (pm 37), (cp 23)] (sp 10 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] st ov) ov) ov)⟩
  (bn 134862992 ⟨[(10, [m3]), (12, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be))
  (bn 439011472 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (12, []), (6, []), (2, []), (30, []), (4, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 10 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] st ov))⟩
  (bn 416688272 ⟨[(30, []), (10, [m3]), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (30, []), (6, []), (6, [(cp 11)]), (4, []), (16, []), (12, []), (16, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3])], (sp 3 12 [(cp 11), (pm 7), (pm 37), (cp 23)] st (sp 10 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] (sp 8 12 [(pm 29), (pm 7), (cp 11)] st ov) ov))⟩
  (bn 302102672 ⟨[(30, []), (4, []), (4, []), (2, []), (6, [(cp 11)]), (22, []), (4, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 488138896 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (6, []), (12, []), (30, []), (6, [(cp 11)]), (4, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 2 8 [m8, m8] st (sp 10 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] st ov))⟩
  (bn 452102288 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (6, []), (2, []), (4, []), (16, []), (12, []), (16, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)))

theorem shard94_ok : checkFixedMaxPrimeShard 103 71 13 shard94State shard94Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
