import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `7` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 5 leaves).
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

def shard7State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 7, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 40299,
    eDen := 21600,
    uNum := 1625393,
    uDen := 874800,
    lNum := 140475238299607559142232686848813381201198530993298985904246774271505604979843567996491,
    lDen := 75609437594081633973837221660823712479146876245940141385389621244819832033099017801561,
    mask := 69,
    bit := 128 }

noncomputable def shard7Certs : BTree SubsetStraddleCert :=
  (bn 67453481 ⟨[(10, [m3]), (12, []), (6, []), (2, []), (16, []), (4, []), (4, []), (30, [])], (sp 5 10 [(pm 29), m3] st ov)⟩
  (bn 35701289 ⟨[(2, []), (2, []), (4, []), (2, []), (16, []), (4, []), (4, []), (30, [])], (sp 5 10 [(pm 29), m3] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 17400361 ⟨[(4, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (16, []), (4, []), (4, []), (30, [])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be)
  be)
  (bn 96485929 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (16, []), (4, []), (4, []), (30, [])], (sp 6 10 [(pm 29), m3] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 85328425 ⟨[(10, [m3]), (4, []), (4, []), (12, []), (30, []), (16, []), (4, []), (4, []), (30, [])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be)
  be))

theorem shard7_ok : checkFixedMaxPrimeShard 101 67 13 shard7State shard7Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
