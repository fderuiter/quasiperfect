import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `22` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 0 leaves).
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

def shard22State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [5, 3, 101],
    has3 := true,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 1515,
    eDen := 800,
    uNum := 1515,
    uDen := 800,
    lNum := 21194984854776918425829087717812497488968648518254471943604911429677721,
    lDen := 11192221490834917372700321623475304270961236169893807195067550069390625,
    mask := 3,
    bit := 128 }

noncomputable def shard22Certs : BTree SubsetStraddleCert :=
  be

theorem shard22_ok : checkFixedMaxPrimeShard 101 67 13 shard22State shard22Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
