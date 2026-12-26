import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `68` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 7 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness103Cert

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

def shard68State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 11, 7, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 8593585,
    eDen := 4608000,
    uNum := 8593585,
    uDen := 4608000,
    lNum := 145887588901107387374223138436998444382051468136699489754327688676638532266805897087492916074244205451,
    lDen := 78232614955694088173012319416428789165361263556255319338503831025044803439875511117018165927272015625,
    mask := 62,
    bit := 128 }

noncomputable def shard68Certs : BTree SubsetStraddleCert :=
  (bn 54530544 ⟨[(2, []), (4, []), (2, []), (2, []), (8, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 7 10 [(pm 29), (pm 37)] (sp 3 6 [(cp 5)] st ov) ov)⟩
  (bn 35922416 ⟨[(2, []), (2, []), (12, []), (30, []), (8, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 7 10 [(pm 29), (cp 37)] st ov)⟩
  (bn 31719920 ⟨[(4, []), (4, []), (2, []), (2, []), (12, []), (8, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (pm 37)] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩ be be)
  (bn 47448560 ⟨[(2, []), (4, []), (2, []), (4, []), (12, []), (8, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (pm 37)] st ov)⟩ be be))
  (bn 109707760 ⟨[(2, []), (2, []), (4, []), (6, []), (30, []), (8, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (pm 37)] st ov)⟩
  (bn 103940592 ⟨[(2, []), (2, []), (2, []), (4, []), (30, []), (8, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (pm 37)] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩ be be)
  (bn 117834224 ⟨[(2, []), (2, []), (4, []), (12, []), (30, []), (8, []), (6, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (pm 37)] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 1 8 [m8, m8] st ov)))⟩ be be)))

theorem shard68_ok : checkFixedMaxPrimeShard 101 67 13 shard68State shard68Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
