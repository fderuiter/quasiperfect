import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `107` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard107State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 11, 7, 101],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v17Fixed2 := true,
    count := 5,
    eNum := 1718717,
    eDen := 1152000,
    uNum := 252738057,
    uDen := 169932000,
    lNum := 6296129894115924200840438647109897669011063029822605841224852117790055853588266059273459,
    lDen := 4233291871108006152594287846089461844333696340373932198310684067411437873645320214047089,
    mask := 60,
    bit := 128 }

noncomputable def shard107Certs : BTree SubsetStraddleCert :=
  (bn 60554726 ⟨[(2, []), (4, []), (4, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, []), (30, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)⟩ be be)

theorem shard107_ok : checkFixedMaxPrimeShard 101 67 13 shard107State shard107Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
