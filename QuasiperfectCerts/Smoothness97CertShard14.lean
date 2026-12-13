import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `14` (`B = 97`, 23 leaves).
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

def shard14State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 21,
    eDen := 12,
    uNum := 21,
    uDen := 12,
    lNum := 2232847961,
    lDen := 1275989841,
    mask := 5,
    bit := 64 }

noncomputable def shard14Certs : BTree SubsetStraddleCert :=
  (bn 16828948 ⟨[(2, []), (10, [(cp 43), (pm 37)]), (4, []), (6, [(pm 5)]), (4, []), (4, []), (12, [])], (sp 5 10 [(pm 29), m3] st ov)⟩
  (bn 7915540 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (10, [(cp 43), (pm 37)]), (4, []), (6, [(pm 5)]), (4, []), (12, [])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 2957844 ⟨[(16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (30, []), (2, []), (4, []), (4, []), (12, [])], (sp 6 10 [(pm 29), m3] st ov)⟩
  (bn 1204500 ⟨[(2, []), (12, []), (4, []), (2, []), (16, []), (4, []), (12, [])], (sp 5 10 [(pm 29), m3] st ov)⟩
  (bn 931860 ⟨[(4, []), (6, []), (12, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (12, [])], (sp 6 10 [(pm 29), m3] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩ be be)
  be)
  (bn 4600852 ⟨[(4, []), (6, []), (12, []), (2, []), (30, []), (22, []), (4, []), (12, [])], (sp 6 10 [(cp 29), m3] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩
  (bn 3092500 ⟨[(16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (4, []), (12, [])], (sp 7 10 [(pm 29), m3] (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩ be be)
  be))
  (bn 11120660 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (30, []), (6, []), (2, []), (30, []), (4, []), (12, [])], (sp 7 10 [(pm 29), m3] (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 10372116 ⟨[(4, []), (2, []), (4, []), (6, []), (12, []), (4, []), (22, []), (4, []), (12, [])], (sp 7 10 [(cp 29), m3] st ov)⟩
  (bn 8960020 ⟨[(4, []), (4, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (12, [])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be)
  be)
  (bn 14862356 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (6, [(pm 5)]), (4, []), (12, [])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 12629012 ⟨[(4, []), (4, []), (6, []), (2, []), (30, []), (22, []), (4, []), (12, [])], (sp 6 10 [(cp 29), m3] st ov)⟩ be be)
  be)))
  (bn 24187924 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (30, []), (30, []), (22, []), (4, []), (12, [])], (sp 7 10 [(cp 29), m3] st ov)⟩
  (bn 19801108 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (2, []), (22, []), (4, []), (12, [])], (sp 7 10 [(cp 29), m3] st (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩
  (bn 18688020 ⟨[(2, []), (2, []), (4, []), (6, []), (30, []), (2, []), (6, [(pm 5)]), (4, []), (12, [])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 17739796 ⟨[(2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (4, []), (12, [])], (sp 7 10 [(pm 29), m3] st ov)⟩ be be)
  be)
  (bn 22357012 ⟨[(2, []), (4, []), (2, []), (6, []), (30, []), (2, []), (22, []), (4, []), (12, [])], (sp 7 10 [(cp 29), m3] st ov)⟩
  (bn 20518932 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (30, []), (30, []), (6, [(pm 5)]), (4, []), (12, [])], (sp 7 10 [(pm 29), m3] st ov)⟩ be be)
  be))
  (bn 27465748 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (30, []), (30, []), (6, [(pm 5)]), (4, []), (12, [])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 26420244 ⟨[(2, []), (4, []), (2, []), (12, []), (30, []), (2, []), (22, []), (4, []), (12, [])], (sp 7 10 [(cp 29), m3] st (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(pm 5), (cp 7), (pm 37), (pm 23)] st (sp 0 8 [m8, m8] st ov))))⟩
  (bn 25634836 ⟨[(2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (4, []), (12, [])], (sp 7 10 [(pm 29), m3] st ov)⟩ be be)
  be)
  (bn 30122004 ⟨[(2, []), (4, []), (4, []), (4, []), (12, []), (30, []), (6, []), (2, []), (4, []), (12, [])], (sp 8 10 [(pm 29), m3] st (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩
  (bn 27829268 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (2, []), (22, []), (4, []), (12, [])], (sp 7 10 [(cp 29), m3] st (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩ be be)
  be))))

theorem shard14_ok : checkSmoothnessShard 13 shard14State shard14Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
