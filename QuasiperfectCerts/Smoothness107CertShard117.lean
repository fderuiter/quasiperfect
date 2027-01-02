import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `117` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 7 leaves).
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

def shard117State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 5871,
    eDen := 3672,
    uNum := 5871,
    uDen := 3672,
    lNum := 27584855043492055287572195056963321,
    lDen := 17252878770421451540705806733430801,
    mask := 65,
    bit := 256 }

noncomputable def shard117Certs : BTree SubsetStraddleCert :=
  (bn 333308944 ⟨[(30, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 234087440 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 108770320 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 0 8 [m8, m8] (sp 12 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (pm 13), m8] st ov) ov) ov) ov)⟩ be be)
  (bn 240612368 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (12, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (cp 37), (pm 23)] (sp 1 8 [m8, m8] st ov) ov)⟩ be be))
  (bn 502330384 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 367907856 ⟨[(30, []), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (16, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 4 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov))⟩ be be)
  (bn 530117648 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))

theorem shard117_ok : checkFixedMaxPrimeShard 103 71 13 shard117State shard117Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
