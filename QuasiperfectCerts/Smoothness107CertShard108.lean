import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `108` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 3 leaves).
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

def shard108State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 2295561,
    eDen := 1292544,
    uNum := 41455131,
    uDen := 23346576,
    lNum := 2477567602348377310405134550124495569609867,
    lDen := 1395310163070124222554166908344012538183249,
    mask := 225,
    bit := 256 }

noncomputable def shard108Certs : BTree SubsetStraddleCert :=
  (bn 276467224 ⟨[(30, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (4, []), (16, []), (2, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 110530072 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (6, []), (30, []), (6, []), (2, []), (4, []), (16, []), (2, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 411102744 ⟨[(30, []), (10, [m3]), (16, [m3, (cp 23), m8, m8]), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (2, []), (12, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))

theorem shard108_ok : checkFixedMaxPrimeShard 103 71 13 shard108State shard108Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
