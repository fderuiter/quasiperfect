import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `13` (`B = 97`, 13 leaves).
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

def shard13State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 357,
    eDen := 192,
    uNum := 357,
    uDen := 192,
    lNum := 685484324027,
    lDen := 368761064049,
    mask := 37,
    bit := 64 }

noncomputable def shard13Certs : BTree SubsetStraddleCert :=
  (bn 8593556 ⟨[(4, []), (12, []), (30, []), (2, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov))⟩
  (bn 4530324 ⟨[(4, []), (6, []), (30, []), (2, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 1839252 ⟨[(2, []), (4, []), (6, []), (30, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] (sp 5 10 [(pm 29), m3] st ov) ov)⟩
  (bn 1646740 ⟨[(2, []), (4, []), (30, []), (2, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov))⟩ be be)
  (bn 3195028 ⟨[(16, [m3, (pm 23), m8, m8]), (2, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] st ov)⟩ be be))
  (bn 6361236 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (30, []), (30, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 5283988 ⟨[(4, []), (2, []), (6, []), (2, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] (sp 5 10 [(pm 29), m3] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)) ov)⟩ be be)
  be))
  (bn 19400852 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, [(pm 5)]), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov))⟩
  (bn 12607636 ⟨[(4, []), (4, []), (4, []), (2, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 8786068 ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] (sp 5 10 [(pm 29), m3] st ov) ov)⟩ be be)
  (bn 14221460 ⟨[(4, []), (4, []), (2, []), (4, []), (30, []), (2, []), (4, []), (12, [])], (sp 5 8 [m8, m8] (sp 6 10 [(pm 29), m3] st ov) ov)⟩ be be))
  (bn 23069844 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (22, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] st (sp 5 10 [(cp 29), m3] st ov))⟩
  (bn 21008532 ⟨[(2, []), (4, []), (6, []), (30, []), (2, []), (4, []), (12, [])], (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov))⟩ be be)
  be)))

theorem shard13_ok : checkSmoothnessShard 13 shard13State shard13Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
