import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `29` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 5 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness101Cert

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

def shard29State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [11, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 3201,
    eDen := 1920,
    uNum := 3201,
    uDen := 1920,
    lNum := 319077416008759492937198641700633907537,
    lDen := 191386761322507903242617770421012630961,
    mask := 9,
    bit := 128 }

noncomputable def shard29Certs : BTree SubsetStraddleCert :=
  (bn 27882532 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (30, []), (4, []), (2, []), (30, []), (22, []), (16, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 17281572 ⟨[(2, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (16, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 8368164 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (16, []), (12, []), (10, [m3])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(cp 11), (pm 7), (cp 37), (pm 23)] st ov) ov)⟩ be be)
  be)
  (bn 29637156 ⟨[(2, []), (4, []), (4, []), (6, []), (2, []), (30, []), (6, [(cp 11)]), (4, []), (16, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 28914212 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (30, []), (2, []), (30, []), (4, []), (16, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(cp 11), (pm 7), (cp 37), (cp 23)] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 10 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov) ov) ov) ov)⟩ be be)
  be))

theorem shard29_ok : checkFixedMaxPrimeShard 97 67 11 shard29State shard29Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
