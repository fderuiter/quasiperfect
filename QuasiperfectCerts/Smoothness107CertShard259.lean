import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `259` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard259State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 13, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 2162485,
    eDen := 1410048,
    uNum := 39051935,
    uDen := 25468992,
    lNum := 102266851310880938545249017466168316523,
    lDen := 66697575492485926821642954616780140625,
    mask := 114,
    bit := 256 }

noncomputable def shard259Certs : BTree SubsetStraddleCert :=
  (bn 452966184 ⟨[(30, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (16, []), (2, []), (6, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] st (sp 11 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 17 16 [(cp 19), m8, m8, (cp 31)] st (sp 4 12 [(cp 5), (pm 7), (pm 37), (pm 23)] st (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 1 8 [m8, m8] (sp 18 4 [] st ov) ov)))) (sp 17 16 [(cp 19), m8, m8, (cp 31)] (sp 4 12 [(cp 5), (pm 7), (pm 37), (pm 23)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 1 8 [m8, m8] st (sp 18 4 [] st ov))) (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 8 [m8, m8] st (sp 18 4 [] st ov)) ov)) ov)))⟩
  (bn 423622440 ⟨[(30, []), (2, []), (4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 19), m8, m8, (cp 31)] st ov) ov) ov)⟩ be be)
  be)

theorem shard259_ok : checkFixedMaxPrimeShard 103 71 13 shard259State shard259Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
