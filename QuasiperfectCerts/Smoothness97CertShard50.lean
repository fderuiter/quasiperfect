import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `50` (`B = 97`, 1 leaves).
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

def shard50State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 11, 7],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 1309,
    eDen := 960,
    uNum := 1309,
    uDen := 960,
    lNum := 43463743793574220787939,
    lDen := 31884012105304223224129,
    mask := 44,
    bit := 64 }

noncomputable def shard50Certs : BTree SubsetStraddleCert :=
  (bn 25165744 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (4, [])], (sp 16 10 [m8, m8, (cp 19)] st ov)⟩ be be)

theorem shard50_ok : checkSmoothnessShard 13 shard50State shard50Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
