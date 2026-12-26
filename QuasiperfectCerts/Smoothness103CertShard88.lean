import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `88` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 3 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness103Cert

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

def shard88State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [7, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 3535,
    eDen := 2400,
    uNum := 3535,
    uDen := 2400,
    lNum := 74473227589194840829828948854237482097846212370688952312064133737761,
    lDen := 50565394464286038547747486960855872156227931311123964984555553140625,
    mask := 6,
    bit := 128 }

noncomputable def shard88Certs : BTree SubsetStraddleCert :=
  (bn 116653104 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (4, []), (6, []), (30, [])], (sp 14 10 [(cp 29), (cp 37)] st (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)))⟩
  (bn 62848048 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (4, []), (6, []), (30, [])], (sp 14 10 [(cp 29), (cp 37)] (sp 11 6 [(cp 5)] (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 31), m8, m8, (cp 31)] (sp 3 12 [(cp 5), (cp 7), (cp 37), (cp 23)] st (sp 0 8 [m8, m8] st ov)) ov)) ov) ov)⟩ be be)
  (bn 130546736 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (4, []), (6, []), (30, [])], (sp 14 10 [(cp 29), (cp 37)] st (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 15 16 [(cp 31), m8, m8, (cp 31)] st (sp 4 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 10 [m8, m8, (cp 73)] st (sp 0 8 [m8, m8] st ov)) ov)) (sp 15 16 [(cp 31), m8, m8, (cp 31)] (sp 4 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 10 [m8, m8, (cp 73)] (sp 0 8 [m8, m8] st ov) ov) ov) ov))))⟩ be be))

theorem shard88_ok : checkFixedMaxPrimeShard 101 67 13 shard88State shard88Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
