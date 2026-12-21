import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `47` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 12 leaves).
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

def shard47State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 11, 7, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 6,
    eNum := 8253245,
    eDen := 4423680,
    uNum := 8253245,
    uDen := 4423680,
    lNum := 42200473035110994366076626300113722809,
    lDen := 22625416034962387857440217700978890625,
    mask := 62,
    bit := 128 }

noncomputable def shard47Certs : BTree SubsetStraddleCert :=
  (bn 17178872 ⟨[(2, []), (6, []), (12, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 8618232 ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 8 [m8, m8] (sp 7 10 [(pm 29), (pm 37)] st ov) ov)⟩
  (bn 3285240 ⟨[(2, []), (2, []), (12, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 8 [m8, m8] (sp 7 10 [(pm 29), (pm 37)] st ov) ov)⟩
  (bn 1671416 ⟨[(2, []), (4, []), (30, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 8 [m8, m8] (sp 7 10 [(pm 29), (pm 37)] (sp 8 16 [(pm 31), m8, m8, (cp 71)] st (sp 0 12 [(cp 11), (cp 7), (pm 37), (pm 23)] st ov)) ov) ov)⟩ be be)
  (bn 4858104 ⟨[(4, []), (4, []), (12, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 8 [m8, m8] st (sp 7 10 [(pm 29), (pm 37)] st ov))⟩ be be))
  (bn 10559736 ⟨[(4, []), (2, []), (30, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 8995064 ⟨[(4, []), (4, []), (30, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 8 [m8, m8] (sp 7 10 [(pm 29), (pm 37)] st ov) ov)⟩ be be)
  be))
  (bn 25207032 ⟨[(2, []), (4, []), (6, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 22806776 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 8 [m8, m8] (sp 8 10 [(pm 29), (pm 37)] (sp 9 16 [(pm 31), m8, m8, (cp 71)] (sp 2 12 [(cp 11), (cp 7), (pm 37), (pm 23)] st (sp 0 8 [m8, m8] (sp 10 8 [m8, m8] st ov) ov)) ov) ov) ov)⟩
  (bn 19009784 ⟨[(2, []), (2, []), (12, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 8 [m8, m8] st (sp 7 10 [(pm 29), (cp 37)] (sp 8 16 [(pm 31), m8, m8, (cp 11)] (sp 1 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov)) ov) ov))⟩ be be)
  be)
  (bn 29753592 ⟨[(2, []), (4, []), (4, []), (6, []), (12, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 8 [m8, m8] (sp 8 10 [(pm 29), (pm 37)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov) ov) ov)⟩
  (bn 26870008 ⟨[(2, []), (4, []), (2, []), (4, []), (12, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 8 [m8, m8] (sp 8 10 [(pm 29), (pm 37)] st ov) ov)⟩ be be)
  be)))

theorem shard47_ok : checkFixedMaxPrimeShard 97 67 11 shard47State shard47Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
