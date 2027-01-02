import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `116` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 9 leaves).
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

def shard116State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 135033,
    eDen := 80784,
    uNum := 135033,
    uDen := 80784,
    lNum := 8070252776379079186987408958060246155081,
    lDen := 4828062847993509420602653662090008782641,
    mask := 193,
    bit := 256 }

noncomputable def shard116Certs : BTree SubsetStraddleCert :=
  (bn 281213968 ⟨[(30, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st (sp 10 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov)))⟩
  (bn 103783440 ⟨[(2, []), (4, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (4, []), (16, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 0 8 [m8, m8] st (sp 11 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] (sp 9 10 [(cp 29), (cp 19)] st (sp 6 12 [m8, m3, m8] st ov)) ov)) ov)⟩
  (bn 31284240 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (4, []), (30, []), (22, []), (4, []), (16, []), (12, []), (4, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov)⟩
  (bn 16608272 ⟨[(16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (12, []), (4, [])], (sp 1 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st (sp 11 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] st (sp 9 10 [(pm 29), (cp 19)] st ov)))⟩ be be)
  be)
  (bn 229100560 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (4, []), (16, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 12 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] (sp 10 10 [(pm 29), (cp 19)] st ov) ov) ov))⟩ be be))
  (bn 435915792 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (4, []), (16, []), (12, []), (4, [])], (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 364227600 ⟨[(30, []), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (16, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 341175312 ⟨[(30, []), (2, []), (2, []), (6, []), (30, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov) ov)⟩ be be)
  be)
  (bn 497343504 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (30, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)))

theorem shard116_ok : checkFixedMaxPrimeShard 103 71 13 shard116State shard116Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
