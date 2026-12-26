import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `38` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 3 leaves).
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

def shard38State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 11, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 56661,
    eDen := 32000,
    uNum := 56661,
    uDen := 32000,
    lNum := 406541221748779208550111719554022164688188827230292319357197298877902382252302942780129644067,
    lDen := 229599323270893491631220436668272188289764660110600393168617740265506350071111164937987404441,
    mask := 41,
    bit := 128 }

noncomputable def shard38Certs : BTree SubsetStraddleCert :=
  (bn 50678088 ⟨[(2, []), (4, []), (12, []), (6, []), (2, []), (22, []), (8, []), (16, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 36784456 ⟨[(2, []), (2, []), (4, []), (6, []), (2, []), (22, []), (8, []), (16, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 12 [(cp 11), (pm 7), (pm 37), (pm 23)] st (sp 0 8 [m8, m8] st ov)) ov)⟩ be be)
  (bn 78153032 ⟨[(10, [m3]), (4, []), (2, []), (6, []), (4, []), (4, []), (8, []), (16, []), (12, []), (30, [])], (sp 2 12 [(cp 11), (pm 7), (pm 37), (cp 23)] st ov)⟩ be be))

theorem shard38_ok : checkFixedMaxPrimeShard 101 67 13 shard38State shard38Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
