import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `21` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 2 leaves).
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

def shard21State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 7, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 38703,
    eDen := 20736,
    uNum := 38703,
    uDen := 20736,
    lNum := 5383593233068696282405214586627127681165579521,
    lDen := 2884554216076807064943292279404128450574196881,
    mask := 69,
    bit := 128 }

noncomputable def shard21Certs : BTree SubsetStraddleCert :=
  (bn 24248596 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (12, []), (16, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(pm 29), m3] st ov)⟩
  (bn 6373652 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (30, []), (4, []), (16, []), (4, []), (12, []), (10, [m3])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be)
  be)

theorem shard21_ok : checkFixedMaxPrimeShard 97 67 11 shard21State shard21Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
