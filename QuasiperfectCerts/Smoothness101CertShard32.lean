import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `32` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard32State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 13, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 71877,
    eDen := 41472,
    uNum := 71877,
    uDen := 41472,
    lNum := 10050353627356385153387008389039798504571619220003,
    lDen := 5798913890523730542412273079491196102618737473129,
    mask := 81,
    bit := 128 }

noncomputable def shard32Certs : BTree SubsetStraddleCert :=
  (bn 26161476 ⟨[(2, []), (4, []), (4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (16, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)

theorem shard32_ok : checkFixedMaxPrimeShard 97 67 11 shard32State shard32Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
