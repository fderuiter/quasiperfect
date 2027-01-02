import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `202` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 14 leaves).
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

def shard202State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 15505105,
    eDen := 8616960,
    uNum := 280003955,
    uDen := 155643840,
    lNum := 6388474106544590395706494087963883021337,
    lDen := 3551165762349348463801904460935268765625,
    mask := 174,
    bit := 256 }

noncomputable def shard202Certs : BTree SubsetStraddleCert :=
  (bn 110631656 ⟨[(2, []), (4, []), (2, []), (6, []), (12, []), (22, []), (4, []), (2, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 11 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st (sp 6 12 [(cp 29), (cp 7), (cp 11)] st ov))) ov) ov)⟩
  (bn 56896232 ⟨[(4, []), (4, []), (2, []), (4, []), (30, []), (2, []), (4, []), (2, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 31), m8, m8, (cp 11)] st ov))⟩
  (bn 9554664 ⟨[(2, []), (6, []), (4, []), (2, []), (30, []), (4, []), (2, []), (16, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 0 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 10 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] (sp 5 12 [(pm 29), (cp 7), (cp 11)] st ov) ov) ov) ov) ov)⟩
  (bn 7367400 ⟨[(2, []), (4, []), (6, []), (30, []), (2, []), (4, []), (2, []), (16, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] st ov)⟩ be be)
  (bn 35154664 ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (4, []), (2, []), (16, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] st ov)⟩ be be))
  (bn 69753576 ⟨[(2, []), (4, []), (12, []), (30, []), (22, []), (4, []), (2, []), (16, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩
  (bn 59083496 ⟨[(4, []), (4, []), (2, []), (30, []), (4, []), (2, []), (4, []), (2, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩ be be)
  (bn 103893736 ⟨[(2, []), (4, []), (4, []), (6, []), (4, []), (30, []), (4, []), (2, []), (16, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩ be be)))
  (bn 379882216 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (30, []), (2, []), (4, []), (2, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(pm 31), m8, m8, (cp 11)] (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 12 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)) ov) ov)⟩
  (bn 144083688 ⟨[(2, []), (2, []), (6, []), (30, []), (6, []), (2, []), (4, []), (2, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 16 [(pm 31), m8, m8, (cp 11)] st (sp 1 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 8 [m8, m8] (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov)) ov)⟩
  (bn 130583272 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (12, []), (2, []), (4, []), (2, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩ be be)
  (bn 213986024 ⟨[(2, []), (2, []), (2, []), (2, []), (4, []), (2, []), (4, []), (2, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 31), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 0 8 [m8, m8] st (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))))) ov) ov)⟩ be be))
  (bn 487787240 ⟨[(30, []), (2, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (4, []), (2, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 11 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩
  (bn 465578728 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (2, []), (4, []), (2, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 6 6 [(cp 5)] st ov)⟩ be be)
  be)))

theorem shard202_ok : checkFixedMaxPrimeShard 103 71 13 shard202State shard202Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
