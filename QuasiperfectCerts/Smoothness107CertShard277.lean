import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `277` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 11 leaves).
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

def shard277State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 13, 11, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 6,
    eNum := 33302269,
    eDen := 21150720,
    uNum := 13325665067,
    uDen := 8463813120,
    lNum := 17897035330862071351560419772793771571705866962451133578562403,
    lDen := 11367335342689948349657253953946013004453248620383364450113161,
    mask := 124,
    bit := 256 }

noncomputable def shard277Certs : BTree SubsetStraddleCert :=
  (bn 325040065 ⟨[(30, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] st ov)⟩
  (bn 195016641 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 167229377 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 3 12 [(cp 11), (cp 7), (pm 37), (pm 23)] st (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov)) ov) ov)⟩
  (bn 154138561 ⟨[(2, []), (4, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 9 6 [(cp 11)] (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩ be be)
  be)
  (bn 268023745 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 11 6 [(cp 11)] st (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩
  (bn 259778497 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 12 6 [(cp 11)] st ov)⟩ be be)
  be))
  (bn 443480001 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] st ov)⟩
  (bn 381089729 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov) ov)))⟩
  (bn 363820993 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] st ov)⟩ be be)
  be)
  (bn 528021441 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 11 6 [(cp 11)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 5 12 [(cp 11), (cp 7), (cp 37), (pm 23)] (sp 2 8 [m8, m8] st (sp 1 8 [m8, m8] st (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) (sp 2 8 [m8, m8] (sp 1 8 [m8, m8] (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov))) ov)⟩
  (bn 456521665 ⟨[(30, []), (2, []), (4, []), (4, []), (4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩ be be)
  be)))

theorem shard277_ok : checkFixedMaxPrimeShard 103 71 13 shard277State shard277Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
