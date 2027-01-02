import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `233` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 9 leaves).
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

def shard233State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 68495,
    eDen := 44064,
    uNum := 68495,
    uDen := 44064,
    lNum := 428455177250972097528133858981392723,
    lDen := 275636299523911980006292813545765625,
    mask := 70,
    bit := 256 }

noncomputable def shard233Certs : BTree SubsetStraddleCert :=
  (bn 313521248 ⟨[(30, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 19), m8, m8, (cp 31)] st ov) ov))⟩
  (bn 249541728 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 31)] (sp 4 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 1 10 [m8, m8, (cp 73)] (sp 0 8 [m8, m8] st (sp 16 4 [] st ov)) (sp 0 8 [m8, m8] (sp 16 4 [] st ov) ov)))) ov)))⟩
  (bn 220197984 ⟨[(2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 19), m8, m8, (cp 31)] st ov) ov) ov)⟩
  (bn 208663648 ⟨[(2, []), (2, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 14 16 [(cp 19), m8, m8, (cp 31)] st ov)))⟩ be be)
  be)
  (bn 266728544 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 15 16 [(cp 19), m8, m8, (cp 31)] st ov) ov) ov)⟩ be be))
  (bn 511046752 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 31)] st ov)))⟩
  (bn 509539424 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 31)] st ov)) ov)⟩
  (bn 398062688 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 31)] st ov)) ov)⟩ be be)
  be)
  (bn 532591712 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 12 6 [(cp 5)] st (sp 11 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 19), m8, m8, (cp 31)] st ov) ov))⟩ be be)))

theorem shard233_ok : checkFixedMaxPrimeShard 103 71 13 shard233State shard233Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
