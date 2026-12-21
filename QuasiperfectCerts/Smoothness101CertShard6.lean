import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `6` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 15 leaves).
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

def shard6State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [7, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 3,
    eNum := 2037,
    eDen := 1152,
    uNum := 82159,
    uDen := 46656,
    lNum := 2683940319065248933041,
    lDen := 1524231922868025752241,
    mask := 5,
    bit := 128 }

noncomputable def shard6Certs : BTree SubsetStraddleCert :=
  (bn 18538517 ⟨[(2, []), (2, []), (4, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 5399573 ⟨[(4, []), (2, []), (12, []), (4, []), (2, []), (22, []), (4, []), (4, []), (10, [m3])], (sp 6 10 [(cp 29), m3] st ov)⟩
  (bn 1730581 ⟨[(2, []), (4, []), (12, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (4, []), (10, [m3])], (sp 6 10 [(pm 29), m3] st ov)⟩
  (bn 1443349 ⟨[(2, []), (6, []), (12, []), (22, []), (4, []), (4, []), (4, []), (10, [m3])], (sp 5 10 [(cp 29), m3] st ov)⟩ be be)
  (bn 4565013 ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (6, [(pm 5)]), (4, []), (4, []), (10, [m3])], (sp 6 10 [(pm 29), m3] st (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩ be be))
  (bn 6445077 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (4, []), (30, []), (6, [(pm 5)]), (4, []), (4, []), (10, [m3])], (sp 6 10 [(pm 29), m3] st ov)⟩
  (bn 6310421 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, [(pm 5)]), (4, []), (4, []), (4, []), (10, [m3])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be)
  (bn 10762261 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (4, []), (10, [m3])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be)))
  (bn 24977429 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (30, []), (2, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 8 10 [(pm 29), m3] st ov)⟩
  (bn 21704725 ⟨[(2, []), (4, []), (4, []), (12, []), (30, []), (2, []), (30, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 19411989 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (2, []), (30, []), (22, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(cp 29), m3] st ov)⟩ be be)
  (bn 23118357 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (10, [(cp 43), (pm 37)]), (4, []), (4, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be))
  (bn 27570197 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (6, []), (2, []), (30, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 25245717 ⟨[(2, []), (4, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be)
  (bn 31924245 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (30, []), (2, []), (4, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 8 10 [(pm 29), m3] st ov)⟩ be be))))

theorem shard6_ok : checkFixedMaxPrimeShard 97 67 11 shard6State shard6Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
