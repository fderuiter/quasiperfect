import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `99` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 7 leaves).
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

def shard99State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 68289,
    eDen := 39168,
    uNum := 1233219,
    uDen := 707472,
    lNum := 145442919514291960914881,
    lDen := 83437620846622422753321,
    mask := 49,
    bit := 256 }

noncomputable def shard99Certs : BTree SubsetStraddleCert :=
  (bn 110191384 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (4, []), (30, []), (6, [(pm 5)]), (2, []), (6, []), (12, []), (4, [])], (sp 0 10 [m8, m8, (cp 73)] st ov)⟩
  (bn 49185560 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (2, []), (6, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov) ov)⟩
  (bn 24290072 ⟨[(4, []), (2, []), (4, []), (6, []), (6, []), (2, []), (6, [(pm 5)]), (2, []), (6, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 9 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov) ov) ov)⟩ be be)
  (bn 52077336 ⟨[(4, []), (4, []), (6, []), (12, []), (6, []), (2, []), (6, [(pm 5)]), (2, []), (6, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 392889112 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, []), (12, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st (sp 1 8 [m8, m8] (sp 11 36 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8, (cp 59), m8, (cp 13), m8] st ov) ov))⟩
  (bn 138621720 ⟨[(10, [m3]), (2, []), (10, [(cp 43), (pm 37)]), (4, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (12, []), (4, [])], (sp 1 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 8 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov) ov)⟩ be be)
  (bn 403546904 ⟨[(30, []), (10, [m3]), (12, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (2, []), (6, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))

theorem shard99_ok : checkFixedMaxPrimeShard 103 71 13 shard99State shard99Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
