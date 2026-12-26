import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `50` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 9 leaves).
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

def shard50State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 5151,
    eDen := 3200,
    uNum := 5151,
    uDen := 3200,
    lNum := 8043201341114368497240561769380404714003136721426177360183542552997927547971,
    lDen := 4996750230144754442575004084995267459065403099820484206131955257228269995481,
    mask := 33,
    bit := 128 }

noncomputable def shard50Certs : BTree SubsetStraddleCert :=
  (bn 89771272 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (22, []), (4, []), (8, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 57830664 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (30, []), (2, []), (30, []), (22, []), (4, []), (8, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 34565384 ⟨[(2, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (8, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 16738568 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (8, []), (12, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 59276552 ⟨[(2, []), (4, []), (4, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (8, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 120872200 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (12, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (8, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 1 8 [m8, m8] (sp 11 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] st ov) ov) ov) ov)⟩
  (bn 106343688 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (4, []), (12, []), (30, []), (4, []), (30, []), (22, []), (4, []), (8, []), (12, []), (30, [])], (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 11 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] st ov) ov)⟩
  (bn 94356744 ⟨[(10, [m3]), (4, []), (4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (4, []), (8, []), (12, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 127564040 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (4, []), (6, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (8, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))

theorem shard50_ok : checkFixedMaxPrimeShard 101 67 13 shard50State shard50Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
