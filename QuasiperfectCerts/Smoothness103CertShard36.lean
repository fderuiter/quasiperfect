import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `36` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 6 leaves).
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

def shard36State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 11, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 56661,
    eDen := 32000,
    uNum := 1023231,
    uDen := 578000,
    lNum := 16839246474721726367172412197785213918890978497542788757775962765631951868923463372849,
    lDen := 9512114632210621195167601040033161097945060669141966747712569574239491560691599263289,
    mask := 41,
    bit := 128 }

noncomputable def shard36Certs : BTree SubsetStraddleCert :=
  (bn 47203660 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (2, []), (4, []), (2, []), (16, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 14764364 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (2, []), (22, []), (2, []), (16, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 7426380 ⟨[(16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (2, []), (6, [(cp 11)]), (2, []), (16, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 33614156 ⟨[(2, []), (4, []), (2, []), (30, []), (22, []), (2, []), (16, []), (12, []), (30, [])], (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 111448396 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (12, []), (4, []), (6, [(cp 11)]), (2, []), (16, []), (12, []), (30, [])], (sp 3 12 [(cp 11), (pm 7), (pm 37), (pm 23)] st (sp 1 8 [m8, m8] st (sp 9 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (pm 13), m8] st ov)))⟩
  (bn 100878668 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (30, []), (6, []), (2, []), (22, []), (2, []), (16, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 1 8 [m8, m8] st (sp 8 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov)))⟩ be be)
  be))

theorem shard36_ok : checkFixedMaxPrimeShard 101 67 13 shard36State shard36Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
