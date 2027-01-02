import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `45` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 10 leaves).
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

def shard45State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 120819,
    eDen := 71808,
    uNum := 4873033,
    uDen := 2908224,
    lNum := 29820029144833407003902081,
    lDen := 17796583343869054944025041,
    mask := 161,
    bit := 256 }

noncomputable def shard45Certs : BTree SubsetStraddleCert :=
  (bn 444230162 ⟨[(30, []), (10, [m3]), (4, []), (2, []), (4, []), (6, []), (12, []), (6, []), (30, []), (6, [(pm 5)]), (4, []), (8, []), (4, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov)⟩
  (bn 120248850 ⟨[(2, []), (4, []), (4, []), (4, []), (12, []), (6, []), (2, []), (30, []), (22, []), (4, []), (8, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 66107922 ⟨[(4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (8, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 16685586 ⟨[(16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (22, []), (4, []), (8, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 418630162 ⟨[(30, []), (10, [m3]), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (4, []), (8, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 242166290 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (6, [(pm 5)]), (4, []), (8, []), (4, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov)⟩ be be)
  be))
  (bn 487701010 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (6, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (8, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 484809234 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (30, []), (4, []), (2, []), (22, []), (4, []), (8, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 4 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 2 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov) ov)⟩
  (bn 446417426 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (4, []), (8, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 512596498 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (12, []), (30, []), (4, []), (2, []), (22, []), (4, []), (8, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)))

theorem shard45_ok : checkFixedMaxPrimeShard 103 71 13 shard45State shard45Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
