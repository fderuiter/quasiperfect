import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `53` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard53State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 11, 7, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v17Fixed2 := true,
    count := 6,
    eNum := 8593585,
    eDen := 4608000,
    uNum := 1263690285,
    uDen := 679728000,
    lNum := 122969712961978115566614607216703411373455072035465314684962586712557580876432424403669927729,
    lDen := 66145185486062596134285747595147841317714005318342690598604438553303716775708128344485765625,
    mask := 62,
    bit := 128 }

noncomputable def shard53Certs : BTree SubsetStraddleCert :=
  (bn 71377398 ⟨[(2, []), (2, []), (6, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, []), (30, [])], (sp 8 16 [(pm 31), m8, m8, (cp 11)] (sp 1 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 8 [m8, m8] st ov)) ov)⟩ be be)

theorem shard53_ok : checkFixedMaxPrimeShard 101 67 13 shard53State shard53Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
