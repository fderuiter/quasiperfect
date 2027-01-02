import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `61` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard61State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 7, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 4,
    eNum := 36771,
    eDen := 19584,
    uNum := 14713653,
    uDen := 7836864,
    lNum := 1880898731637031393222646161,
    lDen := 1001814899708115721570762161,
    mask := 37,
    bit := 256 }

noncomputable def shard61Certs : BTree SubsetStraddleCert :=
  (bn 358613585 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (8, []), (4, []), (12, []), (4, [])], (sp 3 12 [(pm 5), (cp 7), (pm 37), (pm 23)] st (sp 1 8 [m8, m8] st ov))⟩ be be)

theorem shard61_ok : checkFixedMaxPrimeShard 103 71 13 shard61State shard61Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
