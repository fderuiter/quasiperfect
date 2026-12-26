import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `16` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 6 leaves).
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

def shard16State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 3,
    eNum := 5151,
    eDen := 3200,
    uNum := 3751847,
    uDen := 2340900,
    lNum := 50569229094450160664323402771945348473263419016968666963541137057,
    lDen := 31551795259027988374556492721810581892348578600572452046939400409,
    mask := 33,
    bit := 128 }

noncomputable def shard16Certs : BTree SubsetStraddleCert :=
  (bn 66669837 ⟨[(2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (6, []), (2, []), (22, []), (4, []), (2, []), (4, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 28931341 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (2, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov) ov)⟩
  (bn 26867981 ⟨[(4, []), (4, []), (4, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 63879437 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (30, []), (4, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (4, []), (30, [])], (sp 0 10 [m8, m8, (cp 73)] st ov)⟩ be be))
  (bn 116355341 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (2, []), (4, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 86097165 ⟨[(10, [m3]), (4, []), (2, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (4, []), (30, [])], ov⟩ be be)
  be))

theorem shard16_ok : checkFixedMaxPrimeShard 101 67 13 shard16State shard16Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
