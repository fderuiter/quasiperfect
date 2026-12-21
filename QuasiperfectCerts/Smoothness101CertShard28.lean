import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `28` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 2 leaves).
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

def shard28State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 11, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 60819,
    eDen := 34560,
    uNum := 60819,
    uDen := 34560,
    lNum := 97148204295018865307451711543734897866394998535795565200817,
    lDen := 55203867973993105255534735385072153254774360457532753171441,
    mask := 73,
    bit := 128 }

noncomputable def shard28Certs : BTree SubsetStraddleCert :=
  (bn 17711908 ⟨[(2, []), (4, []), (6, []), (12, []), (4, []), (4, []), (16, []), (16, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 0 8 [m8, m8] (sp 8 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] st (sp 5 12 [(pm 29), (cp 19), (cp 11)] st ov)) ov)⟩
  (bn 6568228 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (2, []), (30, []), (6, [(cp 11)]), (16, []), (16, []), (12, []), (10, [m3])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)

theorem shard28_ok : checkFixedMaxPrimeShard 97 67 11 shard28State shard28Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
