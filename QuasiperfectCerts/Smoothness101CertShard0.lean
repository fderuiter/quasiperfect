import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `0` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 0 leaves).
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

def shard0State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 5, 3, 97],
    has3 := true,
    has5 := true,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 4,
    eNum := 27645,
    eDen := 13824,
    uNum := 1115015,
    uDen := 559872,
    lNum := 5698006453580844395920966056793307172983211,
    lDen := 2861123037516572940778495031231874886265625,
    mask := 67,
    bit := 128 }

noncomputable def shard0Certs : BTree SubsetStraddleCert :=
  be

theorem shard0_ok : checkFixedMaxPrimeShard 97 67 11 shard0State shard0Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
