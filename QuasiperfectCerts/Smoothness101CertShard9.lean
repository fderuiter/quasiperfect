import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `9` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 5 leaves).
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

def shard9State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 13, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 4,
    eNum := 71877,
    eDen := 41472,
    uNum := 2899039,
    uDen := 1679616,
    lNum := 1525529709694933148460383805873362619412096083,
    lDen := 883846043365909242861190836685138866425657289,
    mask := 81,
    bit := 128 }

noncomputable def shard9Certs : BTree SubsetStraddleCert :=
  (bn 11057477 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (6, []), (4, []), (10, [m3])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 6698309 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (2, []), (30, []), (22, []), (16, []), (6, []), (4, []), (10, [m3])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 3029317 ⟨[(16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (6, []), (4, []), (10, [m3])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 26456389 ⟨[(2, []), (4, []), (2, []), (12, []), (30, []), (6, []), (2, []), (30, []), (16, []), (6, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 14726469 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (2, []), (30, []), (22, []), (16, []), (6, []), (4, []), (10, [m3])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard9_ok : checkFixedMaxPrimeShard 97 67 11 shard9State shard9Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
