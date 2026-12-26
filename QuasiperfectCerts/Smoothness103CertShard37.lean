import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `37` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 0 leaves).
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

def shard37State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 11, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1076559,
    eDen := 576000,
    uNum := 1076559,
    uDen := 576000,
    lNum := 123777953823321476101957855759921457220219342511918386947426266416034305256502111652801697079406150388545305140547,
    lDen := 66225953358425736472404857666969987955657140761539624436578726035398144029222240288873621140421111595870825071321,
    mask := 105,
    bit := 128 }

noncomputable def shard37Certs : BTree SubsetStraddleCert :=
  be

theorem shard37_ok : checkFixedMaxPrimeShard 101 67 13 shard37State shard37Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
