import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `206` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 18 leaves).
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

def shard206State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 15505105,
    eDen := 8616960,
    uNum := 15505105,
    uDen := 8616960,
    lNum := 154233627513192962370307306508268550456617159771,
    lDen := 85716508619145000650062471257232854363818265625,
    mask := 174,
    bit := 256 }

noncomputable def shard206Certs : BTree SubsetStraddleCert :=
  (bn 188820192 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (2, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩
  (bn 84044512 ⟨[(2, []), (4, []), (6, []), (30, []), (2, []), (4, []), (8, []), (16, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] st ov)⟩
  (bn 34384608 ⟨[(4, []), (12, []), (30, []), (2, []), (2, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(cp 31), m8, m8, (cp 11)] st ov)) ov)⟩
  (bn 15895264 ⟨[(2, []), (2, []), (4, []), (6, []), (6, []), (2, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(pm 31), m8, m8, (cp 11)] (sp 1 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 0 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] (sp 6 12 [(pm 29), (cp 7), (cp 11)] st ov) ov) ov) ov) ov) ov)⟩
  (bn 6597344 ⟨[(2, []), (4, []), (30, []), (2, []), (2, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(cp 31), m8, m8, (cp 11)] st ov)) ov)⟩ be be)
  be)
  (bn 43682528 ⟨[(4, []), (2, []), (6, []), (12, []), (6, []), (2, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩ be be))
  (bn 135568096 ⟨[(2, []), (6, []), (30, []), (2, []), (22, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 0 8 [m8, m8] (sp 10 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st (sp 5 12 [(cp 29), (cp 7), (cp 11)] st ov)) ov) ov))⟩
  (bn 103123680 ⟨[(2, []), (4, []), (4, []), (30, []), (4, []), (2, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 92289760 ⟨[(2, []), (4, []), (2, []), (2, []), (22, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 3 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 11)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 10 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov)))⟩ be be)
  be)
  (bn 139397856 ⟨[(2, []), (2, []), (12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] (sp 1 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 0 8 [m8, m8] st (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] (sp 6 12 [(pm 29), (cp 7), (cp 11)] st ov) ov)) ov) ov)⟩ be be)))
  (bn 345250528 ⟨[(30, []), (2, []), (2, []), (6, []), (30, []), (22, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 11 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)))⟩
  (bn 305187552 ⟨[(30, []), (4, []), (4, []), (6, []), (2, []), (30, []), (4, []), (8, []), (16, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 269773536 ⟨[(30, []), (6, []), (30, []), (30, []), (2, []), (4, []), (8, []), (16, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 11)] st ov))⟩
  (bn 220277472 ⟨[(2, []), (2, []), (4, []), (4, []), (4, []), (2, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 31), m8, m8, (cp 11)] (sp 1 8 [m8, m8] (sp 0 8 [m8, m8] (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov) ov) ov)⟩ be be)
  be)
  (bn 317262560 ⟨[(30, []), (4, []), (2, []), (2, []), (4, []), (12, []), (4, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 11 16 [(pm 31), m8, m8, (cp 11)] st (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov)))⟩ be be))
  (bn 441780960 ⟨[(30, []), (2, []), (4, []), (2, []), (6, []), (30, []), (4, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 11 16 [(pm 31), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 1 8 [m8, m8] (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov) ov)⟩
  (bn 415279840 ⟨[(30, []), (2, []), (2, []), (2, []), (2, []), (2, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(cp 31), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov)) ov) ov) ov)⟩ be be)
  (bn 509618912 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (2, []), (4, []), (8, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 6 6 [(cp 5)] (sp 11 16 [(cp 31), m8, m8, (cp 11)] st (sp 4 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 2 8 [m8, m8] (sp 1 8 [m8, m8] (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st (sp 7 12 [(pm 29), (cp 7), (cp 11)] st ov)) ov) ov))) ov)⟩ be be))))

theorem shard206_ok : checkFixedMaxPrimeShard 103 71 13 shard206State shard206Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
