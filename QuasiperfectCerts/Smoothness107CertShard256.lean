import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `256` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 3 leaves).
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

def shard256State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 11, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 2475605,
    eDen := 1615680,
    uNum := 2475605,
    uDen := 1615680,
    lNum := 942033561458079166362550820674362638735821073641731,
    lDen := 614817750047931608397324826899043317693613958265625,
    mask := 202,
    bit := 256 }

noncomputable def shard256Certs : BTree SubsetStraddleCert :=
  (bn 502660256 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (16, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 17 16 [(cp 19), m8, m8, (cp 11)] (sp 5 12 [(cp 5), (pm 7), (cp 37), (cp 23)] st (sp 4 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 1 8 [m8, m8] st (sp 18 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st (sp 14 12 [(cp 29), (cp 19), (cp 11)] st ov)))) (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] (sp 18 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st (sp 14 12 [(cp 29), (cp 19), (cp 11)] st ov)) ov) ov))) ov) ov))⟩
  (bn 501152928 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (16, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 17 16 [(cp 19), m8, m8, (cp 11)] (sp 5 12 [(cp 5), (pm 7), (cp 37), (cp 23)] st (sp 4 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 1 8 [m8, m8] (sp 18 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov)))) ov) ov) ov)⟩ be be)
  (bn 530447520 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (16, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 17 16 [(cp 19), m8, m8, (cp 11)] st ov) ov))⟩ be be))

theorem shard256_ok : checkFixedMaxPrimeShard 103 71 13 shard256State shard256Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
