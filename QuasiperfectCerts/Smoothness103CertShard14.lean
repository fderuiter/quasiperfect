import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `14` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 9 leaves).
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

def shard14State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [13, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 3939,
    eDen := 2400,
    uNum := 158873,
    uDen := 97200,
    lNum := 861331183751566617168259410426128406568986216178328629332364944429793,
    lDen := 526970551288697666222161418955258868419464187980797635613271696708529,
    mask := 17,
    bit := 128 }

noncomputable def shard14Certs : BTree SubsetStraddleCert :=
  (bn 67499145 ⟨[(10, [m3]), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (6, []), (4, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 40040585 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (30, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (6, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov) ov)⟩
  (bn 17718409 ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (6, []), (4, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 3824777 ⟨[(2, []), (4, []), (6, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (6, []), (4, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 49275017 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, []), (4, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (cp 37), (pm 23)] (sp 0 10 [m8, m8, (cp 73)] st ov) ov))⟩ be be))
  (bn 121214089 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (6, [(pm 5)]), (4, []), (6, []), (4, []), (30, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st (sp 1 8 [m8, m8] st ov))⟩
  (bn 113992841 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (6, []), (30, []), (6, []), (2, []), (30, []), (4, []), (6, []), (4, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 105237641 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (22, []), (4, []), (6, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 128552073 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (22, []), (4, []), (6, []), (4, []), (30, [])], (sp 4 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 1 8 [m8, m8] st ov) ov)⟩ be be)))

theorem shard14_ok : checkFixedMaxPrimeShard 101 67 13 shard14State shard14Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
