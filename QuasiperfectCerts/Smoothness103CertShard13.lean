import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `13` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 7 leaves).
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

def shard13State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 13, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 74841,
    eDen := 43200,
    uNum := 3018587,
    uDen := 1749600,
    lNum := 262246005535128457650759669952866715200449400250193898304070069716885570575014691298491713,
    lDen := 152000130722220565430913480236342708374743213071965884173374049284084784937880315291851249,
    mask := 81,
    bit := 128 }

noncomputable def shard13Certs : BTree SubsetStraddleCert :=
  (bn 53367433 ⟨[(2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (16, []), (6, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 9468553 ⟨[(4, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (6, []), (4, []), (30, [])], (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 5196425 ⟨[(16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (30, []), (6, []), (2, []), (22, []), (16, []), (6, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 29907593 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (6, []), (4, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 95472265 ⟨[(10, [m3]), (4, []), (4, []), (2, []), (4, []), (4, []), (2, []), (22, []), (16, []), (6, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov) ov)⟩
  (bn 77765257 ⟨[(10, [m3]), (4, []), (2, []), (30, []), (4, []), (6, [(pm 5)]), (22, []), (16, []), (6, []), (4, []), (30, [])], (sp 2 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov)⟩ be be)
  (bn 107270793 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (12, []), (4, []), (2, []), (6, [(pm 5)]), (16, []), (6, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov))⟩ be be)))

theorem shard13_ok : checkFixedMaxPrimeShard 101 67 13 shard13State shard13Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
