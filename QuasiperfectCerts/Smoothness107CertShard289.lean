import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `289` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 9 leaves).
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

def shard289State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 11, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 40313273,
    eDen := 25850880,
    uNum := 728010283,
    uDen := 466931520,
    lNum := 1710388910322474251013070143116528941966161,
    lDen := 1097011127180780563789773226827680236501609,
    mask := 188,
    bit := 256 }

noncomputable def shard289Certs : BTree SubsetStraddleCert :=
  (bn 335264712 ⟨[(30, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (10, [(pm 37)]), (2, [])], (sp 11 6 [(cp 11)] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)⟩
  (bn 128449480 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)))) ov)⟩
  (bn 117435336 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (2, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 12 6 [(cp 11)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))⟩
  (bn 96336840 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 10 6 [(cp 11)] st ov)⟩ be be)
  be)
  (bn 132111304 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 4 12 [(cp 11), (cp 7), (cp 37), (cp 23)] st (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)))) ov)⟩ be be))
  (bn 507493320 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (10, [(pm 37)]), (2, [])], (sp 11 6 [(cp 11)] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)⟩
  (bn 467106760 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩
  (bn 385678280 ⟨[(30, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 11 6 [(cp 11)] st (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 4 12 [(cp 11), (cp 7), (cp 37), (cp 23)] st (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st (sp 13 12 [(cp 29), (cp 7), (cp 11)] st ov))) ov)) ov))⟩ be be)
  be)
  (bn 514816968 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (10, [(cp 37)]), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩ be be)))

theorem shard289_ok : checkFixedMaxPrimeShard 103 71 13 shard289State shard289Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
