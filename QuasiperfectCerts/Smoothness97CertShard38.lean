import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `38` (`B = 97`, 5 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness97Cert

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

def shard38State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 35,
    eDen := 24,
    uNum := 35,
    uDen := 24,
    lNum := 54706331,
    lDen := 37515625,
    mask := 6,
    bit := 64 }

noncomputable def shard38Certs : BTree SubsetStraddleCert :=
  (bn 28572440 ⟨[(2, []), (4, []), (2, []), (2, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (16, []), (4, []), (6, [])], (sp 13 10 [(pm 29), (cp 37)] (sp 10 6 [(cp 5)] (sp 14 16 [(cp 31), m8, m8, (cp 71)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(cp 5), (cp 7), (cp 37), (cp 23)] (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] st ov) ov) ov) ov) ov) ov)⟩
  (bn 11263768 ⟨[(4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (4, []), (6, [])], (sp 12 10 [(cp 29), (cp 37)] (sp 8 6 [(cp 5)] st ov) ov)⟩
  (bn 9432856 ⟨[(4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (4, []), (6, [])], (sp 12 10 [(cp 29), (cp 19)] (sp 8 6 [(cp 5)] (sp 13 16 [(cp 31), m8, m8, (cp 31)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 10 [(cp 29), (cp 19)] st ov) ov)) ov) ov)⟩ be be)
  be)
  (bn 32399128 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (4, []), (6, [])], (sp 13 10 [(cp 29), (cp 37)] (sp 9 6 [(cp 5)] st ov) ov)⟩
  (bn 32349976 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (6, []), (30, []), (2, []), (22, []), (4, []), (16, []), (4, []), (6, [])], (sp 13 10 [(cp 29), (cp 37)] st (sp 9 6 [(cp 5)] st ov))⟩ be be)
  be))

theorem shard38_ok : checkSmoothnessShard 13 shard38State shard38Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
