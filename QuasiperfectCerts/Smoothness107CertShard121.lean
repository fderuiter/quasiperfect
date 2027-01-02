import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `121` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard121State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 8763755,
    eDen := 4700160,
    uNum := 1288713855,
    uDen := 693322560,
    lNum := 967713226531900326612356815439877267,
    lDen := 520632739203055634487135134596890625,
    mask := 62,
    bit := 256 }

noncomputable def shard121Certs : BTree SubsetStraddleCert :=
  (bn 304874476 ⟨[(30, []), (4, []), (4, []), (12, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩
  (bn 269124588 ⟨[(30, []), (12, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 8 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩ be be)
  be)

theorem shard121_ok : checkFixedMaxPrimeShard 103 71 13 shard121State shard121Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
