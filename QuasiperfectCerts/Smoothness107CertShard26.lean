import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `26` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 8 leaves).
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

def shard26State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [7, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 2163,
    eDen := 1224,
    uNum := 87241,
    uDen := 49572,
    lNum := 92491627411602441,
    lDen := 52555507938514161,
    mask := 5,
    bit := 256 }

noncomputable def shard26Certs : BTree SubsetStraddleCert :=
  (bn 376012882 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (12, []), (4, []), (2, []), (10, [m3]), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 109756498 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (6, []), (2, []), (30, []), (10, [m3]), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 81969234 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (2, []), (30, []), (10, [m3]), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 29413458 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (2, []), (30, []), (22, []), (10, [m3]), (4, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(pm 5), (cp 7), (cp 37), (pm 23)] st ov))⟩ be be)
  be)
  (bn 140214354 ⟨[(10, [m3]), (2, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (10, [m3]), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 1 12 [(pm 5), (cp 7), (pm 37), (pm 23)] st ov))⟩ be be))
  (bn 423264338 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (6, []), (12, []), (6, []), (2, []), (10, [m3]), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 408457298 ⟨[(30, []), (10, [m3]), (2, []), (6, []), (12, []), (2, []), (22, []), (10, [m3]), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 440569938 ⟨[(30, []), (10, [m3]), (4, []), (2, []), (6, []), (2, []), (22, []), (10, [m3]), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))

theorem shard26_ok : checkFixedMaxPrimeShard 103 71 13 shard26State shard26Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
