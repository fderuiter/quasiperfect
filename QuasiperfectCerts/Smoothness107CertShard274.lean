import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `274` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 9 leaves).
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

def shard274State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 11, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := true,
    count := 6,
    eNum := 40313273,
    eDen := 25850880,
    uNum := 291308114669,
    uDen := 186850429920,
    lNum := 712322859743426702994663149192079275361,
    lDen := 456897595660466707117773105717484480009,
    mask := 188,
    bit := 256 }

noncomputable def shard274Certs : BTree SubsetStraddleCert :=
  (bn 343669705 ⟨[(30, []), (2, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] st ov)⟩
  (bn 240122825 ⟨[(2, []), (2, []), (4, []), (2, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)⟩
  (bn 213646281 ⟨[(2, []), (2, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 0 8 [m8, m8] st (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) (sp 0 8 [m8, m8] (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)) ov) ov) ov)⟩
  (bn 182189001 ⟨[(2, []), (4, []), (2, []), (2, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(cp 11), (cp 7), (cp 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 8 [m8, m8] (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov) ov) ov))⟩ be be)
  be)
  (bn 263175113 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩ be be))
  (bn 498564041 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 11 6 [(cp 11)] st (sp 4 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 1 8 [m8, m8] st (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov)))⟩
  (bn 465238985 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩
  (bn 393198537 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 11 6 [(cp 11)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))⟩ be be)
  be)
  (bn 528341961 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 11 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)))

theorem shard274_ok : checkFixedMaxPrimeShard 103 71 13 shard274State shard274Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
