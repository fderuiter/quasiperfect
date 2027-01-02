import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `234` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard234State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 82915,
    eDen := 53856,
    uNum := 82915,
    uDen := 53856,
    lNum := 411702131721954994083,
    lDen := 267417694085693265625,
    mask := 134,
    bit := 256 }

noncomputable def shard234Certs : BTree SubsetStraddleCert :=
  (bn 184416352 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 31)] (sp 3 12 [(cp 5), (cp 7), (cp 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 8 [m8, m8] st (sp 16 4 [] st (sp 13 10 [(cp 29), (cp 7)] st ov)))) (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 8 [m8, m8] st (sp 16 4 [] st ov)) ov)) ov) ov))⟩ be be)

theorem shard234_ok : checkFixedMaxPrimeShard 103 71 13 shard234State shard234Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
