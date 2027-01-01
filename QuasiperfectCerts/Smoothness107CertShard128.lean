import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `128` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 18 leaves).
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

def shard128State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 15505105,
    eDen := 8616960,
    uNum := 126255855,
    uDen := 70371840,
    lNum := 1307142182275160071956025412594548409283747,
    lDen := 728578301720754113082665141711641020015625,
    mask := 174,
    bit := 256 }

noncomputable def shard128Certs : BTree SubsetStraddleCert :=
  (bn 157362916 ⟨[(2, []), (4, []), (2, []), (4, []), (4, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 31), m8, m8, (cp 11)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 0 8 [m8, m8] (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)) ov))⟩
  (bn 119581412 ⟨[(2, []), (4, []), (4, []), (4, []), (2, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(cp 31), m8, m8, (cp 11)] st (sp 0 8 [m8, m8] (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)) ov) ov)⟩
  (bn 59067108 ⟨[(4, []), (4, []), (2, []), (30, []), (4, []), (30, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov))⟩
  (bn 38701796 ⟨[(4, []), (2, []), (12, []), (30, []), (6, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(pm 31), m8, m8, (cp 11)] st (sp 1 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)) ov)⟩
  (bn 12225252 ⟨[(2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩ be be)
  be)
  (bn 93465316 ⟨[(2, []), (4, []), (2, []), (6, []), (6, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩ be be))
  (bn 144067300 ⟨[(2, []), (2, []), (6, []), (30, []), (6, []), (30, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩
  (bn 130566884 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (12, []), (30, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 11 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 12 [(cp 5), (cp 7), (cp 37), (cp 23)] st (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov))))⟩
  (bn 123243236 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(pm 31), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 0 8 [m8, m8] st (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov) ov) ov)⟩ be be)
  be)
  (bn 155855588 ⟨[(2, []), (4, []), (2, []), (12, []), (6, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 31), m8, m8, (cp 11)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 0 8 [m8, m8] st (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) ov) ov)⟩ be be)))
  (bn 438110948 ⟨[(30, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 11 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩
  (bn 410323684 ⟨[(30, []), (2, []), (2, []), (4, []), (6, []), (30, []), (4, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 11 16 [(pm 31), m8, m8, (cp 11)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 1 8 [m8, m8] st (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) ov)⟩
  (bn 344115940 ⟨[(30, []), (2, []), (2, []), (6, []), (2, []), (30, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩
  (bn 185150180 ⟨[(2, []), (4, []), (4, []), (12, []), (4, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 31), m8, m8, (cp 11)] st ov))⟩ be be)
  be)
  (bn 411609828 ⟨[(30, []), (2, []), (2, []), (12, []), (2, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(cp 31), m8, m8, (cp 11)] st ov) ov) ov)⟩ be be))
  (bn 458238692 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (6, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] (sp 11 16 [(cp 31), m8, m8, (cp 11)] (sp 4 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 1 8 [m8, m8] st (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] (sp 7 12 [(pm 29), (cp 7), (cp 11)] st ov) ov))) ov) ov)⟩
  (bn 448891620 ⟨[(30, []), (2, []), (4, []), (2, []), (2, []), (4, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 8 [m8, m8] st (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov) ov)))⟩ be be)
  (bn 505948900 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (12, []), (2, []), (4, []), (8, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st ov)⟩ be be))))

theorem shard128_ok : checkFixedMaxPrimeShard 103 71 13 shard128State shard128Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
