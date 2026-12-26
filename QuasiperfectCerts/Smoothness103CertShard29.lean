import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `29` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 3 leaves).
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

def shard29State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 7, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 40299,
    eDen := 21600,
    uNum := 40299,
    uDen := 21600,
    lNum := 925465962298788937631250833727991105551476216240902585970374072934278343564769243864882331,
    lDen := 496073520054769600502346011316664377575682655049613267629541304987262917969162655796041721,
    mask := 69,
    bit := 128 }

noncomputable def shard29Certs : BTree SubsetStraddleCert :=
  (bn 75637288 ⟨[(10, [m3]), (4, []), (30, []), (30, []), (16, []), (4, []), (12, []), (30, [])], (sp 5 10 [(pm 29), m3] st ov)⟩
  (bn 9716264 ⟨[(4, []), (4, []), (12, []), (2, []), (16, []), (4, []), (12, []), (30, [])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be)
  (bn 106037800 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (30, []), (16, []), (4, []), (12, []), (30, [])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be))

theorem shard29_ok : checkFixedMaxPrimeShard 101 67 13 shard29State shard29Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
