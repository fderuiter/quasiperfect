import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `64` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard64State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [7, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v17Fixed2 := false,
    count := 3,
    eNum := 3535,
    eDen := 2400,
    uNum := 28785,
    uDen := 19600,
    lNum := 1515520875610177053659496638590337907739105357061503135233008076777,
    lDen := 1031946825801755888729540550221548411351590434920897244582766390625,
    mask := 6,
    bit := 128 }

noncomputable def shard64Certs : BTree SubsetStraddleCert :=
  (bn 114818098 ⟨[(2, []), (2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (30, [])], (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)) ov)))⟩ be be)

theorem shard64_ok : checkFixedMaxPrimeShard 101 67 13 shard64State shard64Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
