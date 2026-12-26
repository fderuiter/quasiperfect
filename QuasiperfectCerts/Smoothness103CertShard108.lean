import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `108` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard108State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 11, 7, 101],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v17Fixed2 := false,
    count := 5,
    eNum := 1718717,
    eDen := 1152000,
    uNum := 13995267,
    uDen := 9408000,
    lNum := 152004208934485500048078875750393703605839216009420754537471691431260421014305202335486476258697,
    lDen := 102181374636008604960669151890845765440471854440823274238045820114344233064327198193656379986641,
    mask := 60,
    bit := 128 }

noncomputable def shard108Certs : BTree SubsetStraddleCert :=
  (bn 132873698 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (2, []), (30, [])], (sp 11 6 [(cp 11)] st (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 5 12 [(cp 11), (cp 7), (cp 37), (cp 23)] (sp 4 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 0 8 [m8, m8] st ov)) ov) ov) ov))⟩ be be)

theorem shard108_ok : checkFixedMaxPrimeShard 101 67 13 shard108State shard108Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
