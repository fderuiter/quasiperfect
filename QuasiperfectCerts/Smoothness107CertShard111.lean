import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `111` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 8 leaves).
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

def shard111State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 3,
    eNum := 5253,
    eDen := 3264,
    uNum := 94863,
    uDen := 58956,
    lNum := 27814443200083067,
    lDen := 17286290144611569,
    mask := 33,
    bit := 256 }

noncomputable def shard111Certs : BTree SubsetStraddleCert :=
  (bn 463598104 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 366277144 ⟨[(30, []), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 98034200 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (2, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 53408280 ⟨[(4, []), (4, []), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 11 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (pm 13), m8] st ov) ov)⟩ be be)
  be)
  (bn 414175768 ⟨[(30, []), (10, [m3]), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (2, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 510517784 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (2, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 498717208 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (22, []), (2, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov)⟩ be be)
  (bn 525193752 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (2, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))

theorem shard111_ok : checkFixedMaxPrimeShard 103 71 13 shard111State shard111Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
