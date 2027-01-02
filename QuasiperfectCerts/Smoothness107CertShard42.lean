import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `42` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 9 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness107Cert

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

def shard42State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 3,
    eNum := 5253,
    eDen := 3264,
    uNum := 3826141,
    uDen := 2387718,
    lNum := 4221917062187,
    lDen := 2634703573329,
    mask := 33,
    bit := 256 }

noncomputable def shard42Certs : BTree SubsetStraddleCert :=
  (bn 250532378 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (2, []), (4, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 4 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov))⟩
  (bn 132092442 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (22, []), (2, []), (4, []), (4, [])], (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 4 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov))⟩
  (bn 56615450 ⟨[(4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (2, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 47444506 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 225636890 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (6, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (cp 37), (pm 23)] (sp 1 8 [m8, m8] st ov) ov))⟩ be be))
  (bn 485220890 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (2, []), (4, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 385659418 ⟨[(30, []), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (2, []), (4, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 4 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov))⟩
  (bn 324858394 ⟨[(30, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 499896858 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (2, []), (4, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 5 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 2 10 [m8, m8, (cp 73)] st ov)) ov)⟩ be be)))

theorem shard42_ok : checkFixedMaxPrimeShard 103 71 13 shard42State shard42Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
