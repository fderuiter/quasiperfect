import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `69` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 4 leaves).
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

def shard69State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 13, 11, 7, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 9604595,
    eDen := 5184000,
    uNum := 9604595,
    uDen := 5184000,
    lNum := 5992896096607191673720325035285483716444639710756511715601566044660561623784393685525516352725204111208813385811,
    lDen := 3234849582395596292101551053268034647405876066306160876268275813959203654373853314515382276499275915227487015625,
    mask := 94,
    bit := 128 }

noncomputable def shard69Certs : BTree SubsetStraddleCert :=
  (bn 33768176 ⟨[(2, []), (30, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 7 10 [(pm 29), (cp 19)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 8 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov)⟩
  (bn 22676208 ⟨[(4, []), (2, []), (4, []), (6, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 4801264 ⟨[(2, []), (6, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 7 10 [(pm 29), (cp 19)] st ov)⟩ be be)
  be)
  (bn 51970800 ⟨[(2, []), (4, []), (4, []), (6, []), (6, []), (16, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be))

theorem shard69_ok : checkFixedMaxPrimeShard 101 67 13 shard69State shard69Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
