import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `26` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 2 leaves).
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

def shard26State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 7, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 36057,
    eDen := 19200,
    uNum := 651147,
    uDen := 346800,
    lNum := 933168595643677005416999300197685283817856927007662086201908175349950337,
    lDen := 497034200195452798772841822143465945937473357100252414769806544006361049,
    mask := 37,
    bit := 128 }

noncomputable def shard26Certs : BTree SubsetStraddleCert :=
  (bn 98566444 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (2, []), (4, []), (12, []), (30, [])], (sp 6 10 [(pm 29), m3] st ov)⟩
  (bn 76054828 ⟨[(10, [m3]), (4, []), (6, []), (4, []), (2, []), (4, []), (12, []), (30, [])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be)
  be)

theorem shard26_ok : checkFixedMaxPrimeShard 101 67 13 shard26State shard26Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
