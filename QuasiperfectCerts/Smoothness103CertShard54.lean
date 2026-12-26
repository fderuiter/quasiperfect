import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `54` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 2 leaves).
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

def shard54State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 11, 7, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v17Fixed2 := false,
    count := 6,
    eNum := 8593585,
    eDen := 4608000,
    uNum := 69976335,
    uDen := 37632000,
    lNum := 2968794204699436301439028522280939425125645727879996756871359605343947282830394906814386367808611107,
    lDen := 1596583978687634452510455498294465085007372725637863659969465939286628641630112471775880937291265625,
    mask := 62,
    bit := 128 }

noncomputable def shard54Certs : BTree SubsetStraddleCert :=
  (bn 23073266 ⟨[(4, []), (2, []), (2, []), (2, []), (8, []), (6, []), (16, []), (2, []), (6, []), (30, [])], (sp 3 6 [(cp 5)] (sp 8 16 [(cp 31), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 15991282 ⟨[(4, []), (2, []), (2, []), (4, []), (12, []), (8, []), (6, []), (16, []), (2, []), (6, []), (30, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 1 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov) ov))⟩ be be)
  be)

theorem shard54_ok : checkFixedMaxPrimeShard 101 67 13 shard54State shard54Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
