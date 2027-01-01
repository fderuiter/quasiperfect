import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `36` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 6 leaves).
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

def shard36State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 76323,
    eDen := 44064,
    uNum := 3078361,
    uDen := 1784592,
    lNum := 21894359575686224110447170898259055883,
    lDen := 12692630776555280611148095456970643369,
    mask := 81,
    bit := 256 }

noncomputable def shard36Certs : BTree SubsetStraddleCert :=
  (bn 97293586 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (12, []), (30, []), (2, []), (22, []), (16, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 0 10 [m8, m8, (cp 73)] st ov) ov))⟩
  (bn 21816594 ⟨[(4, []), (2, []), (12, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (6, []), (4, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 12645650 ⟨[(16, [m3, (pm 23), m8, m8]), (2, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (6, []), (4, []), (4, [])], (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 82617618 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (16, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)))⟩ be be))
  (bn 524838162 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (12, []), (30, []), (6, [(pm 5)]), (16, []), (6, []), (4, []), (4, [])], (sp 5 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 2 8 [m8, m8] st ov))⟩
  (bn 499238162 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (2, []), (30, []), (16, []), (6, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard36_ok : checkFixedMaxPrimeShard 103 71 13 shard36State shard36Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
