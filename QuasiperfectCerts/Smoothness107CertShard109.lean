import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `109` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 11 leaves).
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

def shard109State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 99807,
    eDen := 58752,
    uNum := 1802397,
    uDen := 1061208,
    lNum := 8468550498352060973284663882487739547,
    lDen := 4986081964651799495263978145961501489,
    mask := 97,
    bit := 256 }

noncomputable def shard109Certs : BTree SubsetStraddleCert :=
  (bn 168793624 ⟨[(10, [m3]), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (16, []), (2, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 89314840 ⟨[(2, []), (4, []), (2, []), (6, []), (6, []), (2, []), (30, []), (22, []), (16, []), (2, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] (sp 0 8 [m8, m8] st ov) ov))⟩
  (bn 74638872 ⟨[(2, []), (2, []), (4, []), (6, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (2, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 1 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 0 8 [m8, m8] st ov)))⟩
  (bn 9877016 ⟨[(16, [m3, (pm 23), m8, m8]), (6, []), (30, []), (6, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 141006360 ⟨[(10, [m3]), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (16, []), (2, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov) ov)⟩
  (bn 112576024 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (16, []), (2, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))
  (bn 350688792 ⟨[(30, []), (2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (22, []), (16, []), (2, []), (12, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 11 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov) ov) ov)⟩
  (bn 348898840 ⟨[(30, []), (2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (16, []), (2, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 232871448 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (4, []), (30, []), (22, []), (16, []), (2, []), (12, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 11 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov)))⟩ be be)
  be)
  (bn 532850200 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (2, []), (6, [(pm 5)]), (16, []), (2, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 6 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st (sp 2 10 [m8, m8, (cp 73)] (sp 12 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov) ov)))⟩
  (bn 496469528 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (2, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)))

theorem shard109_ok : checkFixedMaxPrimeShard 103 71 13 shard109State shard109Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
