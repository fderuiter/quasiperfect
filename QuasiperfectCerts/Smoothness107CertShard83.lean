import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `83` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 4 leaves).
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

def shard83State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [13, 11, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 44187,
    eDen := 24480,
    uNum := 44187,
    uDen := 24480,
    lNum := 23945827845198963769646959110603121691,
    lDen := 13266215011631340602266120997058774729,
    mask := 25,
    bit := 256 }

noncomputable def shard83Certs : BTree SubsetStraddleCert :=
  (bn 211861904 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (2, []), (30, []), (6, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 119021968 ⟨[(2, []), (4, []), (4, []), (6, []), (12, []), (6, [(cp 11)]), (6, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 0 8 [m8, m8] st (sp 8 36 [m8, (pm 1871), m8, (cp 13), m8, (cp 11), m8, (cp 59), m8, (cp 13), m8] st ov))⟩
  (bn 93421968 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (4, []), (2, []), (6, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 277123472 ⟨[(30, []), (16, [m3, (pm 23), m8, m8]), (30, []), (2, []), (22, []), (6, []), (16, []), (12, []), (16, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))

theorem shard83_ok : checkFixedMaxPrimeShard 103 71 13 shard83State shard83Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
