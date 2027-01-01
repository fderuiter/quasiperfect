import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `28` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard28State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 1297491,
    eDen := 705024,
    uNum := 945056827,
    uDen := 515747088,
    lNum := 6721568389735670801907281465765530156081,
    lDen := 3668170294424476096621799587064515933641,
    mask := 113,
    bit := 256 }

noncomputable def shard28Certs : BTree SubsetStraddleCert :=
  (bn 339789594 ⟨[(30, []), (2, []), (2, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)

theorem shard28_ok : checkFixedMaxPrimeShard 103 71 13 shard28State shard28Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
