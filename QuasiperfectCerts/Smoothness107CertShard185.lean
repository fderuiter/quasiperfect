import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `185` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 8 leaves).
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

def shard185State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 4,
    eNum := 61285,
    eDen := 39168,
    uNum := 24522755,
    uDen := 15673728,
    lNum := 4343791823613210870843,
    lDen := 2776374241725893265625,
    mask := 38,
    bit := 256 }

noncomputable def shard185Certs : BTree SubsetStraddleCert :=
  (bn 251507297 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (2, []), (22, []), (8, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)⟩
  (bn 196342369 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (8, []), (4, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 8 [m8, m8] st (sp 15 4 [] st ov))) ov) ov) ov)⟩
  (bn 190706273 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (8, []), (4, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st (sp 3 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 0 8 [m8, m8] st (sp 15 4 [] st ov)) ov)) ov) ov)⟩
  (bn 115274337 ⟨[(2, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (8, []), (4, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st (sp 3 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 10 [m8, m8, (cp 73)] st (sp 15 4 [] st ov))) (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] (sp 0 10 [m8, m8, (cp 73)] st ov) ov))) (sp 14 16 [(cp 31), m8, m8, (cp 31)] (sp 3 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov) ov) ov)))⟩ be be)
  be)
  (bn 243262049 ⟨[(2, []), (2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (8, []), (4, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 31)] (sp 3 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 1 8 [m8, m8] st (sp 0 8 [m8, m8] st ov)) ov) ov) ov) ov)⟩ be be))
  (bn 400388705 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (8, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 15 16 [(cp 31), m8, m8, (cp 31)] st (sp 5 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 4 16 [m8, m8, (pm 181), (pm 23), m8, m8] (sp 1 10 [m8, m8, (cp 73)] st (sp 16 4 [] st ov)) ov) ov)) ov)⟩
  (bn 326365793 ⟨[(30, []), (4, []), (4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (8, []), (4, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)⟩ be be)
  (bn 534635105 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (8, []), (4, []), (6, []), (2, [])], (sp 13 6 [(cp 5)] st (sp 11 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 16 16 [(cp 31), m8, m8, (cp 31)] st (sp 6 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 5 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 2 10 [m8, m8, (cp 73)] st (sp 1 8 [m8, m8] st (sp 17 4 [] st ov)))) (sp 5 16 [m8, m8, (pm 181), (pm 23), m8, m8] (sp 2 10 [m8, m8, (cp 73)] st (sp 1 8 [m8, m8] st (sp 17 4 [] st ov))) (sp 2 10 [m8, m8, (cp 73)] (sp 1 8 [m8, m8] (sp 17 4 [] st ov) ov) ov))))))⟩ be be)))

theorem shard185_ok : checkFixedMaxPrimeShard 103 71 13 shard185State shard185Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
