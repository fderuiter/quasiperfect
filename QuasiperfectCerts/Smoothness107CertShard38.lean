import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `38` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 6 leaves).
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

def shard38State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 4017,
    eDen := 2448,
    uNum := 162019,
    uDen := 99144,
    lNum := 71910703129021163,
    lDen := 44004190034867049,
    mask := 17,
    bit := 256 }

noncomputable def shard38Certs : BTree SubsetStraddleCert :=
  (bn 250794258 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (6, []), (2, []), (30, []), (22, []), (6, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 83538194 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (6, [(pm 5)]), (22, []), (6, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 12038418 ⟨[(16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 91476242 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (6, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] (sp 0 8 [m8, m8] st ov) ov))⟩ be be))
  (bn 535011602 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (6, []), (4, []), (4, [])], (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 6 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st (sp 2 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)))⟩
  (bn 259965202 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (6, []), (4, []), (4, [])], (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard38_ok : checkFixedMaxPrimeShard 103 71 13 shard38State shard38Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
