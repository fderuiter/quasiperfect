import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `93` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 7 leaves).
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

def shard93State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 11, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 64581,
    eDen := 36720,
    uNum := 64581,
    uDen := 36720,
    lNum := 1394268301331681635628371357655875672162656929381017,
    lDen := 792765118869824717325940075891613532240116763530961,
    mask := 73,
    bit := 256 }

noncomputable def shard93Certs : BTree SubsetStraddleCert :=
  (bn 206161040 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (12, []), (4, []), (2, []), (30, []), (16, []), (16, []), (12, []), (16, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(cp 11), (pm 7), (cp 37), (pm 23)] st (sp 1 8 [m8, m8] st (sp 9 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (pm 13), m8] st ov))) ov)⟩
  (bn 121406608 ⟨[(2, []), (4, []), (4, []), (4, []), (6, []), (12, []), (30, []), (2, []), (16, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 48833680 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (4, []), (6, [(cp 11)]), (16, []), (16, []), (12, []), (16, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3])], ov⟩ be be)
  (bn 141771920 ⟨[(10, [m3]), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (16, []), (16, []), (12, []), (16, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3])], (sp 1 12 [(cp 11), (pm 7), (cp 37), (pm 23)] st ov)⟩ be be))
  (bn 286229648 ⟨[(30, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 229213328 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (4, []), (2, []), (16, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 10 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (pm 13), m8] st ov) ov))⟩ be be)
  (bn 437802128 ⟨[(30, []), (10, [m3]), (4, []), (6, []), (12, []), (30, []), (22, []), (16, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 9 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (pm 13), m8] st ov)⟩ be be)))

theorem shard93_ok : checkFixedMaxPrimeShard 103 71 13 shard93State shard93Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
