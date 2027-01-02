import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `293` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard293State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 11, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 40313273,
    eDen := 25850880,
    uNum := 40313273,
    uDen := 25850880,
    lNum := 41293035190848859123020778707998367000426028517763,
    lDen := 26479181776093866332334552756905782818493905848521,
    mask := 188,
    bit := 256 }

noncomputable def shard293Certs : BTree SubsetStraddleCert :=
  (bn 511146944 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 11 6 [(cp 11)] (sp 4 12 [(cp 11), (cp 7), (cp 37), (cp 23)] (sp 2 8 [m8, m8] (sp 1 8 [m8, m8] (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] (sp 13 12 [(cp 29), (cp 7), (cp 11)] st (sp 15 40 [(cp 61), m8, m8, (cp 61), (cp 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 23), m8, m8, (cp 53)] (sp 9 12 [m8, (pm 181), m8] st (sp 5 24 [m8, (cp 7), m8, (pm 79), m8, (pm 239), m8, (cp 7), m8] (sp 17 12 [] (sp 3 12 [m8, (cp 37), m8] st ov) ov) ov)) ov)) ov) ov) ov) ov) ov)⟩
  (bn 492813248 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (10, [(pm 37)]), (2, [])], (sp 11 6 [(cp 11)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))⟩
  (bn 108919744 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))⟩ be be)
  be)
  (bn 532409280 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (8, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 13 6 [(cp 11)] (sp 11 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 5 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 19 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st (sp 14 12 [(pm 29), (cp 7), (cp 11)] st ov))) (sp 1 8 [m8, m8] (sp 19 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)))) ov)⟩
  (bn 517602240 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (2, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩ be be)
  be))

theorem shard293_ok : checkFixedMaxPrimeShard 103 71 13 shard293State shard293Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
