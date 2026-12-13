import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `22` (`B = 97`, 2 leaves).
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

def shard22State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 1,
    eNum := 3,
    eDen := 2,
    uNum := 3,
    uDen := 2,
    lNum := 797161,
    lDen := 531441,
    mask := 1,
    bit := 64 }

noncomputable def shard22Certs : BTree SubsetStraddleCert :=
  (bn 22699780 ⟨[(2, []), (4, []), (2, []), (4, []), (12, []), (4, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (12, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 0 8 [m8, m8] st (sp 11 24 [m8, (pm 1871), m8, (pm 13), m8] st ov)) ov)⟩
  (bn 8765188 ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (12, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 24 [m8, (pm 1871), m8, (pm 13), m8] st ov) ov)⟩ be be)
  be)

theorem shard22_ok : checkSmoothnessShard 13 shard22State shard22Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
