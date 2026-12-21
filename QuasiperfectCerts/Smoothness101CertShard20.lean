import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `20` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 6 leaves).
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

def shard20State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 7, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 34629,
    eDen := 18432,
    uNum := 34629,
    uDen := 18432,
    lNum := 5428400764022450262368200467,
    lDen := 2890140351675826801570975089,
    mask := 37,
    bit := 128 }

noncomputable def shard20Certs : BTree SubsetStraddleCert :=
  (bn 19939476 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (2, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 4 8 [m8, m8] (sp 5 10 [(pm 29), m3] (sp 2 12 [(pm 5), (cp 7), (pm 37), (pm 23)] st (sp 0 10 [m8, m8, (cp 73)] st ov)) ov) ov)⟩
  (bn 9240724 ⟨[(4, []), (4, []), (6, []), (30, []), (2, []), (4, []), (12, []), (10, [m3])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 6488212 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (30, []), (2, []), (4, []), (12, []), (10, [m3])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  (bn 13648020 ⟨[(4, []), (4, []), (2, []), (4, []), (2, []), (4, []), (12, []), (10, [m3])], (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov))⟩ be be))
  (bn 21512340 ⟨[(2, []), (4, []), (4, []), (4, []), (2, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 21135508 ⟨[(2, []), (4, []), (12, []), (6, []), (2, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be))

theorem shard20_ok : checkFixedMaxPrimeShard 97 67 11 shard20State shard20Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
