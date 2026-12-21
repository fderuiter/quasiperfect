import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `75` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard75State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 13, 11, 7, 97],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 1844843,
    eDen := 1244160,
    uNum := 1844843,
    uDen := 1244160,
    lNum := 2142856924057755678529968989163950400564262652204457,
    lDen := 1445227844136763709229147830755254218436636416508121,
    mask := 92,
    bit := 128 }

noncomputable def shard75Certs : BTree SubsetStraddleCert :=
  (bn 15466352 ⟨[(4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (4, []), (2, [])], (sp 16 10 [(cp 29), (cp 37)] (sp 10 6 [(cp 11)] st ov) ov)⟩ be be)

theorem shard75_ok : checkFixedMaxPrimeShard 97 67 11 shard75State shard75Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
