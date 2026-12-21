import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `23` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 2 leaves).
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

def shard23State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 11, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 707421,
    eDen := 368640,
    uNum := 707421,
    uDen := 368640,
    lNum := 512220145292078371924630055077221803739082106937,
    lDen := 266974541847344251433410428332314413752271466761,
    mask := 57,
    bit := 128 }

noncomputable def shard23Certs : BTree SubsetStraddleCert :=
  (bn 12845284 ⟨[(4, []), (4, []), (6, []), (2, []), (6, []), (16, []), (12, []), (10, [m3])], (sp 3 8 [m8, m8] st ov)⟩
  (bn 9961700 ⟨[(4, []), (2, []), (4, []), (2, []), (6, []), (16, []), (12, []), (10, [m3])], (sp 3 8 [m8, m8] st (sp 1 12 [(cp 11), (pm 7), (pm 37), (pm 23)] st ov))⟩ be be)
  be)

theorem shard23_ok : checkFixedMaxPrimeShard 97 67 11 shard23State shard23Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
