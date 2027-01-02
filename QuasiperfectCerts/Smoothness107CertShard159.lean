import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `159` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard159State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 6,
    eNum := 12808565,
    eDen := 7050240,
    uNum := 5125255795,
    uDen := 2821271040,
    lNum := 66847221766404888153975126726331214443443530229839970702651,
    lDen := 36797522903750789178398107948834613757159649303191833265625,
    mask := 110,
    bit := 256 }

noncomputable def shard159Certs : BTree SubsetStraddleCert :=
  (bn 294455009 ⟨[(30, []), (4, []), (2, []), (12, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (cp 11)] st (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov))⟩
  (bn 87426785 ⟨[(2, []), (4, []), (4, []), (6, []), (30, []), (6, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩
  (bn 67167969 ⟨[(2, []), (2, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 8 16 [(cp 19), m8, m8, (cp 11)] st ov) ov))⟩ be be)
  be)
  (bn 486811361 ⟨[(30, []), (2, []), (2, []), (4, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 19), m8, m8, (cp 11)] st (sp 2 8 [m8, m8] (sp 1 8 [m8, m8] st (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) (sp 1 8 [m8, m8] (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov))) ov)⟩
  (bn 428877537 ⟨[(30, []), (2, []), (4, []), (2, []), (6, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be)
  be))

theorem shard159_ok : checkFixedMaxPrimeShard 103 71 13 shard159State shard159Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
