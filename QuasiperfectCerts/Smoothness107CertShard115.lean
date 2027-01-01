import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `115` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard115State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 5253,
    eDen := 3264,
    uNum := 5253,
    uDen := 3264,
    lNum := 671509722112471043635361,
    lDen := 417249021119581724935761,
    mask := 33,
    bit := 256 }

noncomputable def shard115Certs : BTree SubsetStraddleCert :=
  (bn 248836624 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (8, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 89518608 ⟨[(2, []), (4, []), (2, []), (6, []), (30, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (8, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov))⟩ be be)
  be)

theorem shard115_ok : checkFixedMaxPrimeShard 103 71 13 shard115State shard115Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
