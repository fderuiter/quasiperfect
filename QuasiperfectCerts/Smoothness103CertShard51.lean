import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `51` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 5 leaves).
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

def shard51State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 5757,
    eDen := 3600,
    uNum := 5757,
    uDen := 3600,
    lNum := 330405555979574772449571879231699787772751237501214775426766895014022971640403157395531,
    lDen := 206611212017813244690689717333054717857427178279722310549579885459084930432804104871321,
    mask := 65,
    bit := 128 }

noncomputable def shard51Certs : BTree SubsetStraddleCert :=
  (bn 64349704 ⟨[(2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (4, []), (16, []), (12, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov))⟩
  (bn 37662216 ⟨[(2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (22, []), (4, []), (16, []), (12, []), (30, [])], (sp 1 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st (sp 0 8 [m8, m8] (sp 11 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] st ov) ov))⟩
  (bn 14023176 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 126608904 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (4, []), (16, []), (12, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 1 8 [m8, m8] st ov) ov)⟩
  (bn 75922952 ⟨[(10, [m3]), (4, []), (12, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard51_ok : checkFixedMaxPrimeShard 101 67 13 shard51State shard51Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
