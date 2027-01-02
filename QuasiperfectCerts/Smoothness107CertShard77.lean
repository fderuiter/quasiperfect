import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `77` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 6 leaves).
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

def shard77State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [7, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 2163,
    eDen := 1224,
    uNum := 2163,
    uDen := 1224,
    lNum := 609344778504631516281,
    lDen := 344816687584591410321,
    mask := 5,
    bit := 256 }

noncomputable def shard77Certs : BTree SubsetStraddleCert :=
  (bn 320028752 ⟨[(30, []), (4, []), (4, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (10, [m3]), (12, []), (4, [])], (sp 8 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov)⟩
  (bn 137007184 ⟨[(10, [m3]), (4, []), (12, []), (6, []), (2, []), (22, []), (10, [m3]), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 107266128 ⟨[(2, []), (4, []), (2, []), (4, []), (30, []), (2, []), (30, []), (10, [m3]), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 171147344 ⟨[(10, [m3]), (4, []), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (10, [m3]), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 491159632 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (30, []), (6, []), (2, []), (10, [m3]), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 439390288 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (6, []), (2, []), (22, []), (10, [m3]), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard77_ok : checkFixedMaxPrimeShard 103 71 13 shard77State shard77Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
