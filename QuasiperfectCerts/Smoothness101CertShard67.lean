import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `67` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard67State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 11, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 90695,
    eDen := 61440,
    uNum := 90695,
    uDen := 61440,
    lNum := 2881256994990024311221425363,
    lDen := 1952289865543051308802515625,
    mask := 42,
    bit := 128 }

noncomputable def shard67Certs : BTree SubsetStraddleCert :=
  (bn 29351592 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (16, []), (6, []), (2, [])], (sp 14 8 [m8, m8] st ov)⟩ be be)

theorem shard67_ok : checkFixedMaxPrimeShard 97 67 11 shard67State shard67Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
