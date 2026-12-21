import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `65` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard65State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 11, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 69355,
    eDen := 46080,
    uNum := 69355,
    uDen := 46080,
    lNum := 49075624497894533206587021968787,
    lDen := 32606679216650484238026856890625,
    mask := 26,
    bit := 128 }

noncomputable def shard65Certs : BTree SubsetStraddleCert :=
  (bn 20315752 ⟨[(2, []), (2, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, []), (2, [])], (sp 9 6 [(cp 11)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 71)] (sp 2 12 [(cp 11), (pm 7), (cp 37), (cp 23)] st (sp 1 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 15 8 [m8, m8] st ov)))) ov) ov))⟩ be be)

theorem shard65_ok : checkFixedMaxPrimeShard 97 67 11 shard65State shard65Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
