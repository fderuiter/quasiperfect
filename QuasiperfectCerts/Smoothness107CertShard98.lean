import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `98` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard98State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 1570647,
    eDen := 861696,
    uNum := 28364037,
    uDen := 15564384,
    lNum := 42550925976020770377218500241,
    lDen := 23349267255339665405712101961,
    mask := 177,
    bit := 256 }

noncomputable def shard98Certs : BTree SubsetStraddleCert :=
  (bn 19303192 ⟨[(4, []), (4, []), (30, []), (6, []), (2, []), (4, []), (2, []), (6, []), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 4496152 ⟨[(2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (12, []), (4, [])], (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)

theorem shard98_ok : checkFixedMaxPrimeShard 103 71 13 shard98State shard98Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
