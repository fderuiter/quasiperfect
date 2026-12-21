import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `16` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 0 leaves).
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

def shard16State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [5, 3, 97],
    has3 := true,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 1455,
    eDen := 768,
    uNum := 1455,
    uDen := 768,
    lNum := 123294839235082952080066011,
    lDen := 65080211669207602043765625,
    mask := 3,
    bit := 128 }

noncomputable def shard16Certs : BTree SubsetStraddleCert :=
  be

theorem shard16_ok : checkFixedMaxPrimeShard 97 67 11 shard16State shard16Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
