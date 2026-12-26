import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `52` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard52State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 2,
    eNum := 303,
    eDen := 200,
    uNum := 303,
    uDen := 200,
    lNum := 1085197115087651345339669638923378090674755441004273818217444648491,
    lDen := 716302175413434711852820583902419473341519114873203660484323204441,
    mask := 1,
    bit := 128 }

noncomputable def shard52Certs : BTree SubsetStraddleCert :=
  (bn 92007432 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (12, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov) ov)⟩ be be)

theorem shard52_ok : checkFixedMaxPrimeShard 101 67 13 shard52State shard52Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
