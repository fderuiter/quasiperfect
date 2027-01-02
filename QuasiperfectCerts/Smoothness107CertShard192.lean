import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `192` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 3 leaves).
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

def shard192State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 8763755,
    eDen := 4700160,
    uNum := 158263105,
    uDen := 84896640,
    lNum := 114183386738178515237971817724197438365131,
    lDen := 61251921134500292341776961450189585140625,
    mask := 62,
    bit := 256 }

noncomputable def shard192Certs : BTree SubsetStraddleCert :=
  (bn 237110248 ⟨[(2, []), (2, []), (4, []), (4, []), (6, []), (2, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩
  (bn 204997608 ⟨[(2, []), (2, []), (4, []), (6, []), (12, []), (2, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 1 8 [m8, m8] st (sp 0 8 [m8, m8] (sp 10 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)))⟩ be be)
  (bn 272794600 ⟨[(30, []), (2, []), (6, []), (2, []), (2, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 8 16 [(pm 31), m8, m8, (cp 11)] st ov))⟩ be be))

theorem shard192_ok : checkFixedMaxPrimeShard 103 71 13 shard192State shard192Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
