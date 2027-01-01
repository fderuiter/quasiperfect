import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `102` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 3 leaves).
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

def shard102State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1570647,
    eDen := 861696,
    uNum := 1570647,
    uDen := 861696,
    lNum := 1027285007010339856478901229353838403,
    lDen := 563594549475201792167288855218672809,
    mask := 177,
    bit := 256 }

noncomputable def shard102Certs : BTree SubsetStraddleCert :=
  (bn 408455952 ⟨[(30, []), (10, [m3]), (2, []), (6, []), (12, []), (2, []), (4, []), (8, []), (6, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 29412112 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (2, []), (30, []), (4, []), (8, []), (6, []), (12, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov))⟩ be be)
  (bn 440568592 ⟨[(30, []), (10, [m3]), (4, []), (2, []), (6, []), (2, []), (4, []), (8, []), (6, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))

theorem shard102_ok : checkFixedMaxPrimeShard 103 71 13 shard102State shard102Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
