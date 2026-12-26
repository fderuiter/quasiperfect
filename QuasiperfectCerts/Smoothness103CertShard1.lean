import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `1` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 2 leaves).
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

def shard1State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [5, 3, 101],
    has3 := true,
    has5 := true,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 1515,
    eDen := 800,
    uNum := 61105,
    uDen := 32400,
    lNum := 3217158349979498657768405145077734856779504354463892620406911882281,
    lDen := 1705871283468208714022301725876437169785282147522299526759266890625,
    mask := 3,
    bit := 128 }

noncomputable def shard1Certs : BTree SubsetStraddleCert :=
  (bn 54591513 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (6, []), (4, []), (30, [])], (sp 4 16 [(pm 31), m8, m8, (pm 31)] st ov)⟩
  (bn 38535193 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (6, []), (4, []), (30, [])], (sp 4 16 [(pm 31), m8, m8, (pm 31)] st ov)⟩ be be)
  be)

theorem shard1_ok : checkFixedMaxPrimeShard 101 67 13 shard1State shard1Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
