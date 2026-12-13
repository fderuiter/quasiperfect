import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `45` (`B = 97`, 1 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness97Cert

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

def shard45State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 11, 7],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 4,
    eNum := 17017,
    eDen := 11520,
    uNum := 138567,
    uDen := 94080,
    lNum := 4624993130504182534424396289,
    lDen := 3140776256856966783596630089,
    mask := 60,
    bit := 64 }

noncomputable def shard45Certs : BTree SubsetStraddleCert :=
  (bn 31424242 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, [])], (sp 14 8 [m8, m8] st ov)⟩ be be)

theorem shard45_ok : checkSmoothnessShard 13 shard45State shard45Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
