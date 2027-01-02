import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `266` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 0 leaves).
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

def shard266State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 3825935,
    eDen := 2585088,
    uNum := 3825935,
    uDen := 2585088,
    lNum := 138137323673861761333598779516300692800507643,
    lDen := 93337208020363353874949365528081591613265625,
    mask := 226,
    bit := 256 }

noncomputable def shard266Certs : BTree SubsetStraddleCert :=
  be

theorem shard266_ok : checkFixedMaxPrimeShard 103 71 13 shard266State shard266Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
