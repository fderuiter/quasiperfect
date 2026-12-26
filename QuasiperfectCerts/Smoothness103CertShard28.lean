import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `28` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 2 leaves).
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

def shard28State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 7, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 36057,
    eDen := 19200,
    uNum := 36057,
    uDen := 19200,
    lNum := 22529006956461346160770813516034513603922785956714722785874102690947195061866771,
    lDen := 11997197302577555416622584808073637169216032842668982578922824572605076259149881,
    mask := 37,
    bit := 128 }

noncomputable def shard28Certs : BTree SubsetStraddleCert :=
  (bn 120586536 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (8, []), (4, []), (12, []), (30, [])], (sp 6 10 [(pm 29), m3] st ov)⟩
  (bn 73417000 ⟨[(10, [m3]), (16, [m3, (pm 23), m8, m8]), (2, []), (2, []), (8, []), (4, []), (12, []), (30, [])], (sp 5 10 [(pm 29), m3] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(pm 5), (cp 7), (pm 37), (pm 23)] (sp 6 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov) ov) ov) ov)⟩ be be)
  be)

theorem shard28_ok : checkFixedMaxPrimeShard 101 67 13 shard28State shard28Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
