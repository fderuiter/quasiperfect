import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `3` (`B = 97`, 22 leaves).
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

def shard3State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 3,
    eNum := 357,
    eDen := 192,
    uNum := 14399,
    uDen := 7776,
    lNum := 104048747,
    lDen := 56205009,
    mask := 37,
    bit := 64 }

noncomputable def shard3Certs : BTree SubsetStraddleCert :=
  (bn 12715157 ⟨[(4, []), (4, []), (12, []), (22, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] st (sp 5 10 [(cp 29), m3] st ov))⟩
  (bn 5768341 ⟨[(4, []), (2, []), (4, []), (22, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] st (sp 5 10 [(cp 29), m3] st ov))⟩
  (bn 2269333 ⟨[(16, [m3, (pm 23), m8, m8]), (12, []), (6, []), (2, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov))⟩
  (bn 1380501 ⟨[(2, []), (6, []), (30, []), (30, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 704661 ⟨[(4, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 4982933 ⟨[(4, []), (4, []), (6, []), (6, [(pm 5)]), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 2646165 ⟨[(16, [m3, (pm 23), m8, m8]), (4, []), (4, []), (2, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov))⟩ be be)
  be))
  (bn 9046165 ⟨[(4, []), (4, []), (12, []), (6, [(pm 5)]), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov))⟩
  (bn 7897237 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (2, []), (4, []), (4, [])], (sp 5 8 [m8, m8] (sp 6 10 [(pm 29), m3] st ov) ov)⟩
  (bn 7143573 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (30, []), (2, []), (4, []), (4, [])], (sp 5 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 11206805 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (30, []), (2, []), (4, []), (4, [])], (sp 5 8 [m8, m8] st ov)⟩
  (bn 9457813 ⟨[(4, []), (2, []), (4, []), (30, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] (sp 5 10 [(pm 29), m3] st (sp 1 12 [(pm 5), (cp 7), (cp 37), (pm 23)] st ov)) ov)⟩ be be)
  be)))
  (bn 18886805 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (30, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 15220885 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (4, []), (2, []), (4, []), (4, [])], (sp 5 8 [m8, m8] st ov)⟩
  (bn 14844053 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (6, []), (2, []), (4, []), (4, [])], (sp 5 8 [m8, m8] (sp 6 10 [(pm 29), m3] st ov) ov)⟩
  (bn 13926549 ⟨[(4, []), (4, []), (2, []), (6, []), (6, []), (2, []), (4, []), (4, [])], (sp 5 8 [m8, m8] st (sp 6 10 [(pm 29), m3] st ov))⟩ be be)
  be)
  (bn 18089109 ⟨[(2, []), (2, []), (6, []), (22, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 17322133 ⟨[(2, []), (4, []), (4, []), (30, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] (sp 5 10 [(pm 29), m3] st ov) ov)⟩ be be)
  be))
  (bn 25854101 ⟨[(2, []), (4, []), (4, []), (12, []), (6, []), (2, []), (4, []), (4, [])], (sp 5 8 [m8, m8] st (sp 6 10 [(pm 29), m3] st ov))⟩
  (bn 21790869 ⟨[(2, []), (4, []), (4, []), (6, []), (6, []), (2, []), (4, []), (4, [])], (sp 5 8 [m8, m8] st ov)⟩
  (bn 19006613 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (12, []), (22, []), (2, []), (4, []), (4, [])], (sp 4 8 [m8, m8] (sp 5 10 [(cp 29), m3] st ov) ov)⟩ be be)
  be)
  (bn 27541653 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (4, []), (2, []), (4, []), (4, [])], (sp 5 8 [m8, m8] (sp 6 10 [(pm 29), m3] st ov) ov)⟩ be be))))

theorem shard3_ok : checkSmoothnessShard 13 shard3State shard3Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
