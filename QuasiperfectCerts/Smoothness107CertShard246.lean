import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `246` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 14 leaves).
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

def shard246State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 13, 11, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1693835,
    eDen := 1077120,
    uNum := 1693835,
    uDen := 1077120,
    lNum := 16178933040025103803305201570484366713,
    lDen := 10288424996209469091908366866798140625,
    mask := 154,
    bit := 256 }

noncomputable def shard246Certs : BTree SubsetStraddleCert :=
  (bn 462682528 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 8 [m8, m8] (sp 16 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov)) ov) ov) ov)⟩
  (bn 419035552 ⟨[(30, []), (2, []), (2, []), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 31), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (pm 7), (cp 37), (cp 23)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 8 [m8, m8] st (sp 16 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov)))) ov)))⟩
  (bn 125499808 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 31), m8, m8, (cp 11)] st ov)) ov)⟩
  (bn 54000032 ⟨[(4, []), (4, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 9 6 [(cp 5)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 11)] st ov)) ov)⟩ be be)
  (bn 326072736 ⟨[(30, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 15 16 [(cp 31), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 16 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov) ov) ov)⟩ be be))
  (bn 451148192 ⟨[(30, []), (2, []), (4, []), (2, []), (2, []), (4, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 11)] st (sp 4 12 [(cp 5), (pm 7), (cp 37), (cp 23)] st (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov))) (sp 15 16 [(cp 31), m8, m8, (cp 11)] (sp 4 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 8 [m8, m8] (sp 16 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov)) (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 8 [m8, m8] (sp 16 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov) ov)) ov)))⟩
  (bn 440367520 ⟨[(30, []), (2, []), (4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] st ov)⟩ be be)
  (bn 460319136 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 16 16 [(cp 31), m8, m8, (cp 11)] (sp 4 12 [(cp 5), (pm 7), (cp 37), (cp 23)] st (sp 1 8 [m8, m8] (sp 17 16 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11)] st (sp 13 12 [(pm 29), (cp 79), (cp 11)] st ov)) ov)) ov)))⟩ be be)))
  (bn 517847456 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 16 16 [(cp 31), m8, m8, (cp 11)] st ov)) ov)⟩
  (bn 486267296 ⟨[(30, []), (2, []), (2, []), (2, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 16 16 [(pm 31), m8, m8, (cp 11)] (sp 4 12 [(cp 5), (pm 7), (cp 37), (cp 23)] st (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 17 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov)) (sp 1 8 [m8, m8] (sp 17 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov)))) ov) ov)⟩
  (bn 476969376 ⟨[(30, []), (2, []), (2, []), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 31), m8, m8, (cp 11)] st (sp 3 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 2 8 [m8, m8] (sp 1 8 [m8, m8] st (sp 16 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov)) (sp 1 8 [m8, m8] (sp 16 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov)) ov))) ov)⟩ be be)
  (bn 509602208 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 16 16 [(cp 31), m8, m8, (cp 11)] (sp 4 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 2 8 [m8, m8] (sp 1 8 [m8, m8] st (sp 17 16 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov)) ov) ov) ov) ov) ov)⟩ be be))
  (bn 535796128 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 12 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 17 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩
  (bn 532654496 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 13 6 [(cp 5)] (sp 12 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 17 16 [(cp 31), m8, m8, (cp 11)] st (sp 5 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 18 16 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov)) (sp 1 8 [m8, m8] (sp 18 16 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov)) ov)) (sp 17 16 [(cp 31), m8, m8, (cp 11)] (sp 5 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] (sp 18 16 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11)] (sp 14 12 [(pm 29), (cp 79), (cp 11)] st ov) ov) ov) ov) ov) ov)) ov)⟩ be be)
  be)))

theorem shard246_ok : checkFixedMaxPrimeShard 103 71 13 shard246State shard246Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
