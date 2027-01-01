import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `40` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard40State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 99807,
    eDen := 58752,
    uNum := 72696679,
    uDen := 42978924,
    lNum := 1285429932348169789750683149051467,
    lDen := 759957623022679392663310188380049,
    mask := 97,
    bit := 256 }

noncomputable def shard40Certs : BTree SubsetStraddleCert :=
  (bn 329573914 ⟨[(30, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (2, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 113755674 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (16, []), (2, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 81643034 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (16, []), (2, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 455050778 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (2, []), (4, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 405001754 ⟨[(30, []), (10, [m3]), (4, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (22, []), (16, []), (2, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard40_ok : checkFixedMaxPrimeShard 103 71 13 shard40State shard40Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
