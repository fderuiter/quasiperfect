import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `2` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard2State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [5, 3, 103],
    has3 := true,
    has5 := true,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 1545,
    eDen := 816,
    uNum := 62315,
    uDen := 33048,
    lNum := 268593687757571,
    lDen := 142447208765625,
    mask := 3,
    bit := 256 }

noncomputable def shard2Certs : BTree SubsetStraddleCert :=
  (bn 403308594 ⟨[(30, []), (10, [m3]), (12, []), (6, []), (6, []), (4, []), (4, [])], (sp 4 16 [(pm 31), m8, m8, (pm 31)] st ov)⟩ be be)

theorem shard2_ok : checkFixedMaxPrimeShard 103 71 13 shard2State shard2Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
