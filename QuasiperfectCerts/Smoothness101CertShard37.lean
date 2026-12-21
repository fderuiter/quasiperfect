import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `37` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard37State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 291,
    eDen := 192,
    uNum := 291,
    uDen := 192,
    lNum := 6312776572376373564081,
    lDen := 4165133546829286530801,
    mask := 1,
    bit := 128 }

noncomputable def shard37Certs : BTree SubsetStraddleCert :=
  (bn 8289796 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (12, []), (10, [m3])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)

theorem shard37_ok : checkFixedMaxPrimeShard 97 67 11 shard37State shard37Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
