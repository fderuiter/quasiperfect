import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `4` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard4State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 7, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 36057,
    eDen := 19200,
    uNum := 26262929,
    uDen := 14045400,
    lNum := 141644410693554900020769851164218921073610836666529236164878724896657,
    lDen := 75755860416926200087310139025067207123528937219974457364701500382009,
    mask := 37,
    bit := 128 }

noncomputable def shard4Certs : BTree SubsetStraddleCert :=
  (bn 26222893 ⟨[(4, []), (4, []), (4, []), (30, []), (2, []), (4, []), (4, []), (30, [])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be)

theorem shard4_ok : checkFixedMaxPrimeShard 101 67 13 shard4State shard4Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
