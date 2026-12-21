import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `70` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 0 leaves).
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

def shard70State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 107185,
    eDen := 73728,
    uNum := 107185,
    uDen := 73728,
    lNum := 298077065871496617,
    lDen := 205079122806390625,
    mask := 50,
    bit := 128 }

noncomputable def shard70Certs : BTree SubsetStraddleCert :=
  be

theorem shard70_ok : checkFixedMaxPrimeShard 97 67 11 shard70State shard70Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
