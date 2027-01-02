import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `92` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard92State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 11, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1485363,
    eDen := 807840,
    uNum := 1485363,
    uDen := 807840,
    lNum := 407908528505898111001071952767160642523579073916639714537,
    lDen := 221848183629650618721208396777585022475606515223267657201,
    mask := 201,
    bit := 256 }

noncomputable def shard92Certs : BTree SubsetStraddleCert :=
  (bn 375524496 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (6, []), (4, []), (16, []), (16, []), (12, []), (16, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3])], (sp 3 12 [(cp 11), (pm 7), (pm 37), (cp 23)] (sp 1 8 [m8, m8] st (sp 9 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov)) ov)⟩
  (bn 18951312 ⟨[(4, []), (4, []), (4, []), (6, [(cp 11)]), (4, []), (16, []), (16, []), (12, []), (16, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3])], (sp 7 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov)⟩ be be)
  be)

theorem shard92_ok : checkFixedMaxPrimeShard 103 71 13 shard92State shard92Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
