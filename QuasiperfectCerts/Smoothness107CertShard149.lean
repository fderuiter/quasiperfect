import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `149` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 3 leaves).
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

def shard149State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 6,
    eNum := 8763755,
    eDen := 4700160,
    uNum := 3506753965,
    uDen := 1880847360,
    lNum := 1148066023461416996715896401591974382600275873,
    lDen := 615773624642465259025328192259179997673140625,
    mask := 62,
    bit := 256 }

noncomputable def shard149Certs : BTree SubsetStraddleCert :=
  (bn 403186657 ⟨[(30, []), (2, []), (12, []), (2, []), (8, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] st ov)⟩
  (bn 277103585 ⟨[(30, []), (2, []), (30, []), (30, []), (8, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 8 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩ be be)
  (bn 471925729 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (8, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 2 8 [m8, m8] (sp 1 8 [m8, m8] st (sp 10 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov))⟩ be be))

theorem shard149_ok : checkFixedMaxPrimeShard 103 71 13 shard149State shard149Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
