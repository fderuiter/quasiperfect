import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `85` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 0 leaves).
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

def shard85State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 11, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 1097877,
    eDen := 587520,
    uNum := 19826367,
    uDen := 10612080,
    lNum := 428040368508826262137910006800353831353935677319972219,
    lDen := 229109119353379343307196681932676310817393744660447729,
    mask := 105,
    bit := 256 }

noncomputable def shard85Certs : BTree SubsetStraddleCert :=
  be

theorem shard85_ok : checkFixedMaxPrimeShard 103 71 13 shard85State shard85Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
