import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `187` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 4 leaves).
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

def shard187State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 4,
    eNum := 68495,
    eDen := 44064,
    uNum := 27407785,
    uDen := 17632944,
    lNum := 178438023825673400068826999848323,
    lDen := 114800624541404406499913708265625,
    mask := 70,
    bit := 256 }

noncomputable def shard187Certs : BTree SubsetStraddleCert :=
  (bn 297268321 ⟨[(30, []), (4, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (4, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 19), m8, m8, (cp 31)] st ov) ov))⟩
  (bn 266728545 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 31)] st (sp 5 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 0 8 [m8, m8] st ov)))))))⟩
  (bn 265221217 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 15 16 [(cp 19), m8, m8, (cp 31)] (sp 5 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 10 [m8, m8, (cp 73)] st (sp 0 8 [m8, m8] st (sp 16 4 [] st ov))) (sp 1 10 [m8, m8, (cp 73)] (sp 0 8 [m8, m8] (sp 16 4 [] st ov) ov) ov)) (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 10 [m8, m8, (cp 73)] (sp 0 8 [m8, m8] (sp 16 4 [] st ov) ov) ov) ov)) ov) ov))⟩ be be)
  be)
  (bn 368768097 ⟨[(30, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 15 16 [(cp 19), m8, m8, (cp 31)] st (sp 4 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)) (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov))) (sp 15 16 [(cp 19), m8, m8, (cp 31)] (sp 4 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 16 4 [] st ov)) ov) ov) ov)))⟩ be be))

theorem shard187_ok : checkFixedMaxPrimeShard 103 71 13 shard187State shard187Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
