import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `23` (`B = 97`, 20 leaves).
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

def shard23State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 5,
    eNum := 85085,
    eDen := 46080,
    uNum := 692835,
    uDen := 376320,
    lNum := 90330740831877189079842883920459,
    lDen := 49074629013390105993697345140625,
    mask := 62,
    bit := 64 }

noncomputable def shard23Certs : BTree SubsetStraddleCert :=
  (bn 13897978 ⟨[(4, []), (4, []), (2, []), (6, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 5 8 [m8, m8] st ov)⟩
  (bn 5144826 ⟨[(4, []), (4, []), (6, []), (12, []), (6, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 5 8 [m8, m8] st ov)⟩
  (bn 1443066 ⟨[(2, []), (6, []), (12, []), (22, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 1323258 ⟨[(2, []), (6, []), (2, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st (sp 8 16 [(pm 31), m8, m8, (cp 71)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))⟩
  (bn 626938 ⟨[(4, []), (30, []), (6, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 2688250 ⟨[(2, []), (4, []), (30, []), (22, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 2240762 ⟨[(2, []), (12, []), (2, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be))
  (bn 9471226 ⟨[(4, []), (2, []), (6, []), (22, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 8685818 ⟨[(4, []), (6, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 6310138 ⟨[(4, []), (2, []), (4, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 10846458 ⟨[(4, []), (2, []), (6, []), (30, []), (6, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 5 8 [m8, m8] st ov)⟩ be be)))
  (bn 21762298 ⟨[(2, []), (4, []), (4, []), (6, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 5 8 [m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 19996922 ⟨[(2, []), (2, []), (2, []), (30, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 5 8 [m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 71)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(cp 11), (cp 7), (pm 37), (pm 23)] (sp 1 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov) ov) ov)) ov)⟩
  (bn 17836282 ⟨[(2, []), (2, []), (2, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 17335546 ⟨[(2, []), (4, []), (6, []), (22, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 21569786 ⟨[(2, []), (4, []), (4, []), (30, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 5 8 [m8, m8] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov))⟩ be be))
  (bn 25825530 ⟨[(2, []), (4, []), (4, []), (12, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 5 8 [m8, m8] st ov)⟩
  (bn 25690874 ⟨[(2, []), (4, []), (4, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 23118074 ⟨[(2, []), (4, []), (2, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 5 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 29098234 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 6 8 [m8, m8] st ov)⟩ be be))))

theorem shard23_ok : checkSmoothnessShard 13 shard23State shard23Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
