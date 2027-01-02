import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `288` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 8 leaves).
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

def shard288State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 13, 11, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 33302269,
    eDen := 21150720,
    uNum := 601399799,
    uDen := 382034880,
    lNum := 1779988315035564562717621318904188830579650986491338083041,
    lDen := 1130725805809133719618867448640928886570650504926177861769,
    mask := 124,
    bit := 256 }

noncomputable def shard288Certs : BTree SubsetStraddleCert :=
  (bn 494655432 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (22, []), (16, []), (2, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 4 12 [(cp 11), (cp 7), (cp 37), (pm 23)] (sp 2 8 [m8, m8] st (sp 1 8 [m8, m8] st ov)) ov) ov)⟩
  (bn 427423688 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 12 [(cp 11), (cp 7), (cp 37), (pm 23)] st ov)))⟩
  (bn 415217608 ⟨[(30, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (16, []), (2, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 6 [(cp 11)] st ov)⟩
  (bn 232191944 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (6, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 4 12 [(cp 11), (cp 7), (cp 37), (pm 23)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 0 8 [m8, m8] st (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)))) (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 0 8 [m8, m8] st (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 0 8 [m8, m8] (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov)))) ov)⟩ be be)
  be)
  (bn 459536328 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩ be be))
  (bn 531871688 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (16, []), (2, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 11 6 [(cp 11)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 526235592 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (2, []), (22, []), (16, []), (2, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 11 6 [(cp 11)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 5 12 [(cp 11), (cp 7), (pm 37), (pm 23)] st (sp 2 8 [m8, m8] st (sp 1 8 [m8, m8] (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)))) ov)⟩ be be)
  (bn 533559240 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 11 6 [(cp 11)] st (sp 6 12 [(cp 11), (cp 7), (cp 37), (pm 23)] (sp 5 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov)) (sp 5 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st (sp 15 40 [(pm 61), m8, m8, (pm 61), (cp 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (pm 23), m8, m8, (cp 53)] (sp 9 12 [m8, (cp 19), m8] st (sp 17 12 [] (sp 4 6 [] (sp 3 12 [m8, (cp 19), m8] st (sp 11 16 [(pm 3637), (pm 23), (pm 42407), (cp 11)] st ov)) ov) ov)) ov)) ov) ov) ov)))⟩ be be)))

theorem shard288_ok : checkFixedMaxPrimeShard 103 71 13 shard288State shard288Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
