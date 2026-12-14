import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `6` (`B = 97`, 10 leaves).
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

def shard6State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 2,
    eNum := 39,
    eDen := 24,
    uNum := 1573,
    uDen := 972,
    lNum := 632714203,
    lDen := 390971529,
    mask := 17,
    bit := 64 }

noncomputable def shard6Certs : BTree SubsetStraddleCert :=
  (bn 17888581 ⟨[(2, []), (2, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (16, []), (6, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 6466885 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (6, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (6, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 5629509 ⟨[(4, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (22, []), (4, []), (6, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 1960517 ⟨[(2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (6, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 15001925 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, [(pm 5)]), (16, []), (6, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 8907333 ⟨[(4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (6, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be))
  (bn 31630149 ⟨[(2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (12, []), (6, []), (2, []), (4, []), (16, []), (6, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 24683333 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (2, []), (4, []), (16, []), (6, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 18286405 ⟨[(2, []), (2, []), (6, []), (12, []), (30, []), (22, []), (4, []), (16, []), (6, []), (4, [])], (sp 1 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 0 8 [m8, m8] st ov) ov)⟩ be be)
  be)
  (bn 32141637 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (4, []), (2, []), (30, []), (16, []), (6, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))

theorem shard6_ok : checkSmoothnessShard 13 shard6State shard6Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
