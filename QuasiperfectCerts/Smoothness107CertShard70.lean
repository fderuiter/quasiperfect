import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `70` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard70State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 7, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 36771,
    eDen := 19584,
    uNum := 664041,
    uDen := 353736,
    lNum := 187068847000921875498267,
    lDen := 99652022711946917582769,
    mask := 37,
    bit := 256 }

noncomputable def shard70Certs : BTree SubsetStraddleCert :=
  (bn 20185688 ⟨[(4, []), (4, []), (6, []), (30, []), (2, []), (10, [m3]), (12, []), (4, [])], (sp 6 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov)⟩ be be)

theorem shard70_ok : checkFixedMaxPrimeShard 103 71 13 shard70State shard70Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
