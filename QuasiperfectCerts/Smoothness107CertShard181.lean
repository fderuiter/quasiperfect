import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `181` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 10 leaves).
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

def shard181State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := true,
    count := 4,
    eNum := 61285,
    eDen := 39168,
    uNum := 442852105,
    uDen := 283106712,
    lNum := 179923159668921,
    lDen := 115022943765625,
    mask := 38,
    bit := 256 }

noncomputable def shard181Certs : BTree SubsetStraddleCert :=
  (bn 401060457 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (22, []), (2, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 31)] st (sp 5 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 4 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 16 4 [] st ov) ov)))) (sp 15 16 [(cp 31), m8, m8, (cp 31)] (sp 5 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 4 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 16 4 [] st ov))) (sp 4 16 [m8, m8, (pm 181), (pm 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 16 4 [] st ov)) ov)) ov)) ov)⟩
  (bn 330035817 ⟨[(30, []), (4, []), (4, []), (2, []), (4, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (2, []), (4, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)))⟩
  (bn 199221865 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (2, []), (4, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov)⟩
  (bn 166589033 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (2, []), (4, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] (sp 3 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 8 [m8, m8] st ov))) ov) ov))⟩ be be)
  be)
  (bn 379318889 ⟨[(30, []), (2, []), (4, []), (2, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (2, []), (4, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 1 10 [m8, m8, (cp 73)] (sp 15 4 [] st ov) ov)) ov) ov) ov)⟩
  (bn 368947817 ⟨[(30, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (2, []), (22, []), (2, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)⟩ be be)
  be))
  (bn 515355241 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (2, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 31)] st (sp 4 16 [m8, m8, (pm 181), (pm 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 1 8 [m8, m8] st (sp 16 4 [] st ov))) ov)) (sp 15 16 [(cp 31), m8, m8, (cp 31)] (sp 4 16 [m8, m8, (pm 181), (pm 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 1 8 [m8, m8] (sp 16 4 [] st ov) ov) ov) ov) ov)))⟩
  (bn 467464809 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (2, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 31)] (sp 5 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st (sp 4 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 1 8 [m8, m8] st (sp 16 4 [] st ov)))) ov) ov) ov)⟩
  (bn 454554217 ⟨[(30, []), (2, []), (4, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (2, []), (4, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))⟩ be be)
  be)
  (bn 526053993 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (2, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))⟩ be be)))

theorem shard181_ok : checkFixedMaxPrimeShard 103 71 13 shard181State shard181Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
