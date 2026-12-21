import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `33` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 3 leaves).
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

def shard33State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 3783,
    eDen := 2304,
    uNum := 3783,
    uDen := 2304,
    lNum := 33009780146348669550642804483,
    lDen := 20104304090037521690449044009,
    mask := 17,
    bit := 128 }

noncomputable def shard33Certs : BTree SubsetStraddleCert :=
  (bn 20233284 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 18986564 ⟨[(2, []), (16, [m3, (cp 23), m8, m8]), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 22526020 ⟨[(2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))

theorem shard33_ok : checkFixedMaxPrimeShard 97 67 11 shard33State shard33Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
