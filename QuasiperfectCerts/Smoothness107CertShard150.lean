import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `150` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 0 leaves).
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

def shard150State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 7,
    eNum := 225280055,
    eDen := 116328960,
    uNum := 90144204865,
    uDen := 46550972160,
    lNum := 13797541134861135681937323058607278990756150370294957159605833,
    lDen := 7125226446147947231830836004009786249737381626173425680640625,
    mask := 222,
    bit := 256 }

noncomputable def shard150Certs : BTree SubsetStraddleCert :=
  be

theorem shard150_ok : checkFixedMaxPrimeShard 103 71 13 shard150State shard150Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
