import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `49` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard49State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 7107,
    eDen := 4488,
    uNum := 286649,
    uDen := 181764,
    lNum := 4023349438535801,
    lDen := 2551204438283601,
    mask := 129,
    bit := 256 }

noncomputable def shard49Certs : BTree SubsetStraddleCert :=
  (bn 367654930 ⟨[(30, []), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (12, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 167606290 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (4, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov)⟩ be be)
  be)

theorem shard49_ok : checkFixedMaxPrimeShard 103 71 13 shard49State shard49Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
