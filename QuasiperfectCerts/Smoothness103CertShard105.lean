import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `105` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 0 leaves).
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

def shard105State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 163115,
    eDen := 115200,
    uNum := 2945665,
    uDen := 2080800,
    lNum := 2485216073726614809779661361500649011155599128442461829053449124507216203936689349575907,
    lDen := 1755564125214159112782784457413099874350952602300859471842493654565945023032906825140625,
    mask := 98,
    bit := 128 }

noncomputable def shard105Certs : BTree SubsetStraddleCert :=
  be

theorem shard105_ok : checkFixedMaxPrimeShard 101 67 13 shard105State shard105Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
