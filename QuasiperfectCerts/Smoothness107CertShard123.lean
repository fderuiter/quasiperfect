import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `123` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard123State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 8763755,
    eDen := 4700160,
    uNum := 71362005,
    uDen := 38384640,
    lNum := 23363000120421552592933272006691374440633961,
    lDen := 12566808666172760388272003923656734646390625,
    mask := 62,
    bit := 256 }

noncomputable def shard123Certs : BTree SubsetStraddleCert :=
  (bn 277881828 ⟨[(30, []), (2, []), (6, []), (2, []), (8, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] st ov)⟩
  (bn 272778212 ⟨[(30, []), (2, []), (6, []), (30, []), (8, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 8 16 [(pm 31), m8, m8, (cp 11)] st (sp 1 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st ov))⟩ be be)
  be)

theorem shard123_ok : checkFixedMaxPrimeShard 103 71 13 shard123State shard123Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
