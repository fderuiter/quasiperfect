import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `208` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 14 leaves).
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

def shard208State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 17329235,
    eDen := 9694080,
    uNum := 17329235,
    uDen := 9694080,
    lNum := 6335741862976018699367138162078314037444276948705899655331,
    lDen := 3544301980294066184020506559432431816883463440223633265625,
    mask := 206,
    bit := 256 }

noncomputable def shard208Certs : BTree SubsetStraddleCert :=
  (bn 287878368 ⟨[(30, []), (4, []), (4, []), (12, []), (2, []), (2, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov)⟩
  (bn 97815776 ⟨[(2, []), (4, []), (2, []), (2, []), (6, []), (30, []), (2, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 19), m8, m8, (cp 11)] st (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 12 16 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov)) (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 12 16 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov) ov))) (sp 11 16 [(cp 19), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 12 16 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov)) ov) ov) ov))⟩
  (bn 75554016 ⟨[(2, []), (2, []), (2, []), (30, []), (22, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩
  (bn 4828384 ⟨[(2, []), (12, []), (4, []), (2, []), (2, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov) ov))⟩ be be)
  (bn 84724960 ⟨[(2, []), (4, []), (12, []), (30, []), (2, []), (30, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be))
  (bn 195136736 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (4, []), (2, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩
  (bn 172084448 ⟨[(2, []), (4, []), (2, []), (4, []), (2, []), (30, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩ be be)
  (bn 226954464 ⟨[(2, []), (2, []), (4, []), (2, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩ be be)))
  (bn 429018336 ⟨[(30, []), (2, []), (4, []), (2, []), (6, []), (6, []), (30, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩
  (bn 381766880 ⟨[(30, []), (2, []), (4, []), (2, []), (2, []), (4, []), (30, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩
  (bn 323652832 ⟨[(30, []), (4, []), (4, []), (2, []), (12, []), (6, []), (2, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩ be be)
  (bn 419720416 ⟨[(30, []), (2, []), (4, []), (30, []), (30, []), (2, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩ be be))
  (bn 495197408 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 12 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st (sp 7 12 [(cp 29), (cp 7), (cp 11)] st ov))) (sp 1 8 [m8, m8] (sp 12 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov)) ov) ov)⟩
  (bn 480521440 ⟨[(30, []), (2, []), (2, []), (2, []), (4, []), (30, []), (2, []), (4, []), (16, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 6 [(cp 5)] st (sp 11 16 [(cp 19), m8, m8, (cp 11)] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 12 16 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st (sp 7 12 [(pm 29), (cp 7), (cp 11)] st ov))) (sp 1 8 [m8, m8] (sp 12 16 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov))) ov))⟩ be be)
  be)))

theorem shard208_ok : checkFixedMaxPrimeShard 103 71 13 shard208State shard208Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
