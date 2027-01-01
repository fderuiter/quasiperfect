import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `286` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard286State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 13, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 6,
    eNum := 69632017,
    eDen := 46531584,
    uNum := 27862754231,
    uDen := 18620388864,
    lNum := 103590965189335451032697769766522642033576843412979,
    lDen := 69228839844726810203446459100968754169529428900841,
    mask := 244,
    bit := 256 }

noncomputable def shard286Certs : BTree SubsetStraddleCert :=
  (bn 267910977 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (2, [])], (sp 13 6 [(pm 5)] st (sp 11 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))⟩ be be)

theorem shard286_ok : checkFixedMaxPrimeShard 103 71 13 shard286State shard286Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
