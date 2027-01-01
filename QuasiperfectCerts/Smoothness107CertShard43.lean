import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `43` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 6 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness107Cert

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

def shard43State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 2295561,
    eDen := 1292544,
    uNum := 92587627,
    uDen := 52348032,
    lNum := 9079183101339154292017602169047767192472618721,
    lDen := 5133271656379572513408407253112372866523899921,
    mask := 225,
    bit := 256 }

noncomputable def shard43Certs : BTree SubsetStraddleCert :=
  (bn 132419090 ⟨[(2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (30, []), (2, []), (4, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 76717586 ⟨[(2, []), (16, [m3, (cp 23), m8, m8]), (6, []), (6, []), (2, []), (22, []), (4, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 67419666 ⟨[(2, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 0 8 [m8, m8] st ov) ov)⟩ be be)
  (bn 85888530 ⟨[(2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (4, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 431509010 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (12, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 8 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 342052370 ⟨[(30, []), (2, []), (2, []), (4, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov)⟩ be be)
  be))

theorem shard43_ok : checkFixedMaxPrimeShard 103 71 13 shard43State shard43Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
