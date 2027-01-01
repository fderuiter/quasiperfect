import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `278` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard278State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 11, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 6,
    eNum := 40313273,
    eDen := 25850880,
    uNum := 16131068239,
    uDen := 10344660480,
    lNum := 17197242531867063538794704170096237640055261363,
    lDen := 11028397241188615715258039465600076142646358121,
    mask := 188,
    bit := 256 }

noncomputable def shard278Certs : BTree SubsetStraddleCert :=
  (bn 266828737 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (4, []), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩
  (bn 234716097 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (4, []), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩
  (bn 188480449 ⟨[(2, []), (4, []), (4, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] st ov)⟩ be be)
  be)
  (bn 416807873 ⟨[(30, []), (2, []), (2, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (4, []), (2, [])], (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(cp 11), (cp 7), (cp 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 8 [m8, m8] (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] (sp 12 12 [(cp 29), (cp 7), (cp 11)] st ov) ov) ov) ov) ov)))⟩
  (bn 398162881 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (4, []), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩ be be)
  be))

theorem shard278_ok : checkFixedMaxPrimeShard 103 71 13 shard278State shard278Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
