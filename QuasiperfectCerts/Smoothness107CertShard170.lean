import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `170` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 3 leaves).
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

def shard170State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 13, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 7,
    eNum := 348160085,
    eDen := 186126336,
    uNum := 139313771155,
    uDen := 74481555456,
    lNum := 2023235141112910694119620141309953721557789328698892849,
    lDen := 1081700622573856409428850923452636783898897326575640625,
    mask := 246,
    bit := 256 }

noncomputable def shard170Certs : BTree SubsetStraddleCert :=
  (bn 140529505 ⟨[(2, []), (2, []), (4, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (cp 71)] (sp 1 12 [(cp 5), (cp 7), (cp 37), (cp 23)] st (sp 0 8 [m8, m8] (sp 10 4 [] st ov) ov)) ov)⟩
  (bn 22089569 ⟨[(4, []), (2, []), (6, []), (4, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (cp 71)] (sp 1 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 10 4 [] st ov)) ov)⟩ be be)
  (bn 168316769 ⟨[(2, []), (4, []), (12, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩ be be))

theorem shard170_ok : checkFixedMaxPrimeShard 103 71 13 shard170State shard170Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
