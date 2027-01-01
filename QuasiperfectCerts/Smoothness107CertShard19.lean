import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `19` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard19State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 7, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 36771,
    eDen := 19584,
    uNum := 26782987,
    uDen := 14326308,
    lNum := 28394929615361949387,
    lDen := 15188541794230592529,
    mask := 37,
    bit := 256 }

noncomputable def shard19Certs : BTree SubsetStraddleCert :=
  (bn 277119578 ⟨[(30, []), (16, [m3, (pm 23), m8, m8]), (30, []), (2, []), (2, []), (10, [m3]), (4, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 21365338 ⟨[(4, []), (2, []), (30, []), (6, []), (2, []), (10, [m3]), (4, []), (4, [])], (sp 1 12 [(pm 5), (cp 7), (pm 37), (pm 23)] st ov)⟩ be be)
  be)

theorem shard19_ok : checkFixedMaxPrimeShard 103 71 13 shard19State shard19Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
