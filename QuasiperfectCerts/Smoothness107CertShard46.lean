import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `46` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 4 leaves).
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

def shard46State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 5253,
    eDen := 3264,
    uNum := 211871,
    uDen := 132192,
    lNum := 101927560901259590321,
    lDen := 63595339295775297201,
    mask := 33,
    bit := 256 }

noncomputable def shard46Certs : BTree SubsetStraddleCert :=
  (bn 476705298 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (4, []), (12, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (8, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 232710674 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (8, []), (4, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 53735954 ⟨[(4, []), (4, []), (4, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (8, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 517583378 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (12, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (8, []), (4, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 5 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st (sp 2 10 [m8, m8, (cp 73)] st ov)) ov)⟩ be be))

theorem shard46_ok : checkFixedMaxPrimeShard 103 71 13 shard46State shard46Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
