import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `4` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 9 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness101Cert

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

def shard4State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 7, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 4,
    eNum := 34629,
    eDen := 18432,
    uNum := 1396703,
    uDen := 746496,
    lNum := 823969677953031422443587,
    lDen := 440503025708859442397649,
    mask := 37,
    bit := 128 }

noncomputable def shard4Certs : BTree SubsetStraddleCert :=
  (bn 17399957 ⟨[(2, []), (4, []), (30, []), (6, []), (2, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 4 8 [m8, m8] (sp 5 10 [(pm 29), m3] st ov) ov)⟩
  (bn 9535637 ⟨[(4, []), (2, []), (30, []), (6, []), (2, []), (4, []), (4, []), (10, [m3])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 2916501 ⟨[(16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (6, []), (2, []), (4, []), (4, []), (10, [m3])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 1507477 ⟨[(2, []), (6, []), (12, []), (30, []), (2, []), (4, []), (4, []), (10, [m3])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 9584789 ⟨[(4, []), (2, []), (12, []), (4, []), (2, []), (4, []), (4, []), (10, [m3])], (sp 4 8 [m8, m8] (sp 5 10 [(pm 29), m3] (sp 1 12 [(pm 5), (cp 7), (pm 37), (pm 23)] st ov) ov) ov)⟩ be be))
  (bn 19927189 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (30, []), (2, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov))⟩
  (bn 19013781 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (12, []), (2, []), (2, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 4 8 [m8, m8] (sp 5 10 [(pm 29), m3] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)) ov)⟩
  (bn 18096277 ⟨[(2, []), (2, []), (6, []), (2, []), (2, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov))⟩ be be)
  be)
  (bn 30670997 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (2, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 5 8 [m8, m8] (sp 6 10 [(pm 29), m3] st (sp 3 12 [(pm 5), (cp 7), (pm 37), (pm 23)] st ov)) ov)⟩ be be)))

theorem shard4_ok : checkFixedMaxPrimeShard 97 67 11 shard4State shard4Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
