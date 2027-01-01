import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `47` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 13 leaves).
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

def shard47State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 135033,
    eDen := 80784,
    uNum := 5446331,
    uDen := 3271752,
    lNum := 1224972854845970364362376588826209241,
    lDen := 735873014478510809419700299053499281,
    mask := 193,
    bit := 256 }

noncomputable def shard47Certs : BTree SubsetStraddleCert :=
  (bn 187681810 ⟨[(10, [m3]), (4, []), (4, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (4, []), (16, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 122272786 ⟨[(2, []), (4, []), (4, []), (2, []), (12, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 28765202 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 11254802 ⟨[(16, [m3, (cp 23), m8, m8]), (4, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 81189906 ⟨[(2, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 178510866 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 146398226 ⟨[(10, [m3]), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be))
  (bn 365407250 ⟨[(30, []), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (16, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 4 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 1 10 [m8, m8, (cp 73)] st ov) ov))⟩
  (bn 313637906 ⟨[(30, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 200772626 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (4, []), (16, []), (4, []), (4, [])], (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 4 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov) ov)⟩ be be)
  (bn 322808850 ⟨[(30, []), (4, []), (4, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (16, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 455924754 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (4, []), (12, []), (30, []), (2, []), (30, []), (22, []), (4, []), (16, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 375233554 ⟨[(30, []), (2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (22, []), (4, []), (16, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)))

theorem shard47_ok : checkFixedMaxPrimeShard 103 71 13 shard47State shard47Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
