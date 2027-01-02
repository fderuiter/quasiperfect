import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `158` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard158State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 7,
    eNum := 294596995,
    eDen := 155105280,
    uNum := 117880883285,
    uDen := 62067962880,
    lNum := 19556890047201180483215117050182186428788282647572211668738279211,
    lDen := 10297455606908524594472104926509827148417313420654505812885765625,
    mask := 238,
    bit := 256 }

noncomputable def shard158Certs : BTree SubsetStraddleCert :=
  (bn 174067425 ⟨[(2, []), (4, []), (2, []), (4, []), (4, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (cp 11)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 0 8 [m8, m8] (sp 10 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov))⟩ be be)

theorem shard158_ok : checkFixedMaxPrimeShard 103 71 13 shard158State shard158Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
