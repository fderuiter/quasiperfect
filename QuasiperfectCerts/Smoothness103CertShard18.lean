import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `18` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 9 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness103Cert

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
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 5151,
    eDen := 3200,
    uNum := 207757,
    uDen := 129600,
    lNum := 1220866753735868398185696457923843452444838048139042753699953521199292531,
    lDen := 761583635138660942322055187470700725356714388023241000782191016190865721,
    mask := 33,
    bit := 128 }

noncomputable def shard18Certs : BTree SubsetStraddleCert :=
  (bn 67049737 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (6, [(pm 5)]), (22, []), (8, []), (4, []), (30, [])], ov⟩
  (bn 47704329 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (8, []), (4, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov))⟩
  (bn 34338057 ⟨[(2, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (8, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 0 8 [m8, m8] (sp 8 10 [(pm 29), (pm 7)] (sp 4 12 [m8, m3, m8] st ov) ov) ov) ov)⟩
  (bn 30404873 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (8, []), (4, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 49767689 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (8, []), (4, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)) ov)⟩ be be))
  (bn 114915593 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (8, []), (4, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 74304777 ⟨[(10, [m3]), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (22, []), (4, []), (8, []), (4, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 69655817 ⟨[(10, [m3]), (2, []), (12, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (8, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 1 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov) ov)⟩ be be)
  be)
  (bn 128153865 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (8, []), (4, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 4 12 [(pm 5), (pm 7), (cp 37), (pm 23)] (sp 1 8 [m8, m8] st ov) ov))⟩ be be)))

theorem shard18_ok : checkFixedMaxPrimeShard 101 67 13 shard18State shard18Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
