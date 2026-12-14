import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `20` (`B = 97`, 11 leaves).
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

def shard20State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 39,
    eDen := 24,
    uNum := 39,
    uDen := 24,
    lNum := 4168389146923,
    lDen := 2565164201769,
    mask := 17,
    bit := 64 }

noncomputable def shard20Certs : BTree SubsetStraddleCert :=
  (bn 20182084 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (6, []), (12, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 0 10 [m8, m8, (cp 73)] st (sp 11 24 [m8, (pm 1871), m8, (cp 13), m8] st ov))))⟩
  (bn 12791108 ⟨[(4, []), (4, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (6, []), (12, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 8168772 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (6, []), (2, []), (22, []), (16, []), (6, []), (12, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov))⟩
  (bn 5844292 ⟨[(4, []), (2, []), (4, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (6, []), (12, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 19262020 ⟨[(2, []), (16, [m3, (cp 23), m8, m8]), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (6, []), (12, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 0 10 [m8, m8, (cp 73)] (sp 10 24 [m8, (pm 1871), m8, (cp 13), m8] st ov) ov))⟩
  (bn 17593668 ⟨[(2, []), (4, []), (6, []), (4, []), (2, []), (30, []), (22, []), (16, []), (6, []), (12, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))
  (bn 31007556 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (30, []), (2, []), (4, []), (16, []), (6, []), (12, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 0 8 [m8, m8] st (sp 10 24 [m8, (pm 1871), m8, (cp 13), m8] st (sp 7 10 [(pm 29), (cp 79)] st ov))) ov))⟩
  (bn 25572164 ⟨[(2, []), (4, []), (6, []), (12, []), (2, []), (30, []), (4, []), (16, []), (6, []), (12, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 0 8 [m8, m8] st ov) ov)⟩
  (bn 22384196 ⟨[(2, []), (4, []), (2, []), (6, []), (30, []), (6, []), (6, [(pm 5)]), (22, []), (4, []), (6, []), (12, [])], (sp 2 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st (sp 0 8 [m8, m8] st (sp 10 24 [m8, (pm 1871), m8, (cp 13), m8] st ov)))⟩ be be)
  be)
  (bn 32537668 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (6, []), (12, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 4 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 0 10 [m8, m8, (cp 73)] (sp 11 24 [m8, (pm 1871), m8, (cp 13), m8] st ov) ov)))⟩
  (bn 31237700 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (6, []), (2, []), (22, []), (4, []), (6, []), (12, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)))

theorem shard20_ok : checkSmoothnessShard 13 shard20State shard20Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
