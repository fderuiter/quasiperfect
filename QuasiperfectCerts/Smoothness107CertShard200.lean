import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `200` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard200State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 7,
    eNum := 294596995,
    eDen := 155105280,
    uNum := 5320075145,
    uDen := 2801589120,
    lNum := 1945072751933637740705711415758042409495393023252711194186617,
    lDen := 1024303272304985127181926395675972795079320934224630013765625,
    mask := 238,
    bit := 256 }

noncomputable def shard200Certs : BTree SubsetStraddleCert :=
  (bn 67505896 ⟨[(2, []), (30, []), (6, []), (4, []), (16, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 8 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩
  (bn 35688168 ⟨[(4, []), (4, []), (2, []), (4, []), (16, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 8 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be)
  be)

theorem shard200_ok : checkFixedMaxPrimeShard 103 71 13 shard200State shard200Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
