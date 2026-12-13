import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `18` (`B = 97`, 15 leaves).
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

def shard18State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [11, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 33,
    eDen := 20,
    uNum := 33,
    uDen := 20,
    lNum := 40292265868552552098697,
    lDen := 24419570388426652814001,
    mask := 9,
    bit := 64 }

noncomputable def shard18Certs : BTree SubsetStraddleCert :=
  (bn 22778148 ⟨[(2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (6, []), (30, []), (16, []), (16, []), (12, [])], (sp 2 12 [(cp 11), (pm 7), (cp 37), (pm 23)] (sp 0 8 [m8, m8] (sp 10 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (pm 13), m8] st ov) ov) ov)⟩
  (bn 8793380 ⟨[(4, []), (6, []), (12, []), (2, []), (6, [(cp 11)]), (22, []), (16, []), (16, []), (12, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 4422692 ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (6, [(cp 11)]), (22, []), (16, []), (12, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 3078180 ⟨[(16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (6, [(cp 11)]), (16, []), (12, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 6747172 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (22, []), (16, []), (12, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 19622948 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (30, []), (4, []), (2, []), (6, [(cp 11)]), (22, []), (16, []), (12, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 11504164 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (12, []), (30, []), (6, []), (6, [(cp 11)]), (4, []), (16, []), (12, [])], (sp 10 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] st ov)⟩ be be)
  (bn 22639140 ⟨[(2, []), (4, []), (2, []), (4, []), (30, []), (4, []), (2, []), (30, []), (4, []), (16, []), (12, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)))
  (bn 27432228 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (6, []), (30, []), (22, []), (16, []), (16, []), (12, [])], (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 9 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (pm 13), m8] st ov))⟩
  (bn 27009828 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (2, []), (4, []), (16, []), (16, []), (12, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 26746404 ⟨[(2, []), (4, []), (2, []), (4, []), (30, []), (6, [(cp 11)]), (22, []), (4, []), (16, []), (12, [])], (sp 2 12 [(cp 11), (pm 7), (cp 37), (cp 23)] (sp 0 8 [m8, m8] st (sp 9 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov)) ov)⟩ be be)
  (bn 27293220 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 30832676 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (4, []), (2, []), (30, []), (6, [(cp 11)]), (16, []), (12, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 29585956 ⟨[(2, []), (4, []), (4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (16, []), (12, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 32858660 ⟨[(2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (30, []), (4, []), (2, []), (4, []), (16, []), (12, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 4 12 [(cp 11), (pm 7), (pm 37), (cp 23)] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov) ov) ov)⟩ be be))))

theorem shard18_ok : checkSmoothnessShard 13 shard18State shard18Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
