import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `46` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 0 leaves).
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

def shard46State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 17, 13, 11, 7, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 7,
    eNum := 156811655,
    eDen := 79626240,
    uNum := 156811655,
    uDen := 79626240,
    lNum := 12848606545218012030312229068499862388940128455083011647769,
    lDen := 6526106983680073624487870673254194830127936318294483890625,
    mask := 126,
    bit := 128 }

noncomputable def shard46Certs : BTree SubsetStraddleCert :=
  be

theorem shard46_ok : checkFixedMaxPrimeShard 97 67 11 shard46State shard46Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
