import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `13` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard13State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 3,
    eNum := 5529,
    eDen := 3456,
    uNum := 223003,
    uDen := 139968,
    lNum := 291741664716647606160512316665470645281,
    lDen := 183111874401060668209823681998839992721,
    mask := 65,
    bit := 128 }

noncomputable def shard13Certs : BTree SubsetStraddleCert :=
  (bn 6022917 ⟨[(4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (4, []), (16, []), (4, []), (10, [m3])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 1 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov))⟩ be be)

theorem shard13_ok : checkFixedMaxPrimeShard 97 67 11 shard13State shard13Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
