import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `86` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard86State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 11, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 1329009,
    eDen := 718080,
    uNum := 24000339,
    uDen := 12970320,
    lNum := 411303542435453483572307014751580372299,
    lDen := 222277807739069146884278988573208553169,
    mask := 169,
    bit := 256 }

noncomputable def shard86Certs : BTree SubsetStraddleCert :=
  (bn 121653912 ⟨[(2, []), (4, []), (4, []), (2, []), (30, []), (4, []), (2, []), (16, []), (12, []), (18, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 3 12 [(cp 11), (pm 7), (cp 37), (cp 23)] st (sp 0 8 [m8, m8] st (sp 8 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] (sp 5 12 [(pm 29), (cp 79), (cp 11)] st ov) ov)))⟩ be be)

theorem shard86_ok : checkFixedMaxPrimeShard 103 71 13 shard86State shard86Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
