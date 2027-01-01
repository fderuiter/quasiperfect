import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `41` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 14 leaves).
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

def shard41State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 120819,
    eDen := 71808,
    uNum := 88001243,
    uDen := 52529796,
    lNum := 1235168277630490907,
    lDen := 737298082663960689,
    mask := 161,
    bit := 256 }

noncomputable def shard41Certs : BTree SubsetStraddleCert :=
  (bn 261528090 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (6, []), (30, []), (6, []), (2, []), (22, []), (4, []), (2, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 113957402 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (12, []), (6, []), (2, []), (30, []), (22, []), (4, []), (2, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 40270362 ⟨[(4, []), (2, []), (4, []), (30, []), (6, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (4, []), (4, [])], (sp 1 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov)⟩
  (bn 10344986 ⟨[(16, [m3, (cp 23), m8, m8]), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 42457626 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 186051098 ⟨[(10, [m3]), (4, []), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (2, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 168540698 ⟨[(10, [m3]), (4, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 246852122 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (30, []), (6, []), (2, []), (6, [(pm 5)]), (4, []), (2, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)))
  (bn 427465242 ⟨[(30, []), (10, [m3]), (4, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (22, []), (4, []), (2, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 359606810 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (6, [(pm 5)]), (4, []), (2, []), (4, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 1 8 [m8, m8] st ov) ov)⟩
  (bn 355777050 ⟨[(30, []), (2, []), (4, []), (4, []), (6, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 1 8 [m8, m8] st ov))⟩ be be)
  (bn 378223130 ⟨[(30, []), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (4, []), (4, [])], (sp 1 10 [m8, m8, (cp 73)] st (sp 9 10 [(cp 29), (pm 7)] st ov))⟩ be be))
  (bn 526862874 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (4, []), (2, []), (4, []), (4, [])], (sp 5 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov)⟩
  (bn 485579290 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (4, []), (30, []), (22, []), (4, []), (2, []), (4, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov)⟩ be be)
  be)))

theorem shard41_ok : checkFixedMaxPrimeShard 103 71 13 shard41State shard41Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
