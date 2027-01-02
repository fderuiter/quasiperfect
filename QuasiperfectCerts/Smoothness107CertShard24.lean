import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `24` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard24State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 7, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 41097,
    eDen := 22032,
    uNum := 1657579,
    uDen := 892296,
    lNum := 28160549962315254352172587420012037481,
    lDen := 15159185000549360503476966218974030641,
    mask := 69,
    bit := 256 }

noncomputable def shard24Certs : BTree SubsetStraddleCert :=
  (bn 413172818 ⟨[(30, []), (10, [m3]), (16, [m3, (pm 23), m8, m8]), (4, []), (2, []), (16, []), (10, [m3]), (4, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)

theorem shard24_ok : checkFixedMaxPrimeShard 103 71 13 shard24State shard24Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
