import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `25` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 2 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness101Cert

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

def shard25State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 11, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 41613,
    eDen := 23040,
    uNum := 41613,
    uDen := 23040,
    lNum := 1668469528638691765226807996994207829768997091,
    lDen := 923787342032333049942596637828077556236233449,
    mask := 25,
    bit := 128 }

noncomputable def shard25Certs : BTree SubsetStraddleCert :=
  (bn 27549796 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (4, []), (2, []), (6, []), (16, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 8 28 [m8, (pm 1871), m8, (cp 13), m8, (cp 11), m8] st ov)))⟩
  (bn 19014756 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (12, []), (2, []), (22, []), (6, []), (16, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)

theorem shard25_ok : checkFixedMaxPrimeShard 97 67 11 shard25State shard25Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
