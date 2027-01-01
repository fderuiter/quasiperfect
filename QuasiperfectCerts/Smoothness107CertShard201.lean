import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `201` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard201State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 12808565,
    eDen := 7050240,
    uNum := 231307615,
    uDen := 127344960,
    lNum := 6648434862929911166237849254541932825959006919079136297,
    lDen := 3660304502574623186673598206395677527879477754241265625,
    mask := 110,
    bit := 256 }

noncomputable def shard201Certs : BTree SubsetStraddleCert :=
  (bn 59639528 ⟨[(4, []), (4, []), (2, []), (12, []), (30, []), (6, []), (16, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩
  (bn 31852264 ⟨[(4, []), (2, []), (2, []), (4, []), (30, []), (6, []), (16, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩
  (bn 13903592 ⟨[(2, []), (2, []), (6, []), (30, []), (2, []), (16, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] (sp 9 16 [(cp 19), m8, m8, (cp 11)] (sp 1 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 0 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 10 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) ov) ov)⟩ be be)
  be)
  (bn 421627624 ⟨[(30, []), (2, []), (4, []), (4, []), (4, []), (2, []), (16, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 11)] st (sp 1 8 [m8, m8] st (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) (sp 10 16 [(cp 19), m8, m8, (cp 11)] (sp 1 8 [m8, m8] (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] (sp 4 12 [m8, (cp 19), m8] st ov) ov) ov) ov))⟩
  (bn 72492776 ⟨[(2, []), (2, []), (6, []), (6, []), (2, []), (16, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be)
  be))

theorem shard201_ok : checkFixedMaxPrimeShard 103 71 13 shard201State shard201Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
