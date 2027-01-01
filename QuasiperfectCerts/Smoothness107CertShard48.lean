import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `48` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard48State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 5871,
    eDen := 3672,
    uNum := 236797,
    uDen := 148716,
    lNum := 4187068183544527002445221983881,
    lDen := 2629611152327610355236367433841,
    mask := 65,
    bit := 256 }

noncomputable def shard48Certs : BTree SubsetStraddleCert :=
  (bn 268145682 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (16, []), (4, []), (4, [])], (sp 11 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 5 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)))⟩
  (bn 258847762 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (4, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 192668690 ⟨[(10, [m3]), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (4, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 480240658 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (4, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 460911634 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard48_ok : checkFixedMaxPrimeShard 103 71 13 shard48State shard48Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
