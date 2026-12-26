import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `42` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 6 leaves).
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

def shard42State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 66963,
    eDen := 38400,
    uNum := 1209273,
    uDen := 693600,
    lNum := 1742084510128668239713217519351519046608631931157060470624592835043352502691,
    lDen := 999204144444487017156160709162216042917330211291841840017757249008246384241,
    mask := 49,
    bit := 128 }

noncomputable def shard42Certs : BTree SubsetStraddleCert :=
  (bn 54710668 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (30, []), (4, []), (2, []), (6, [(pm 5)]), (2, []), (6, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 20334988 ⟨[(4, []), (2, []), (4, []), (12, []), (30, []), (2, []), (22, []), (2, []), (6, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 1 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov))⟩
  (bn 4551052 ⟨[(16, [m3, (pm 23), m8, m8]), (12, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (2, []), (6, []), (12, []), (30, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 27865484 ⟨[(4, []), (4, []), (2, []), (6, []), (6, []), (30, []), (6, [(pm 5)]), (2, []), (6, []), (12, []), (30, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov)⟩ be be))
  (bn 90554764 ⟨[(10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (6, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 10 36 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8, (cp 59), m8, (cp 13), m8] st ov) ov) ov)⟩
  (bn 75613580 ⟨[(10, [m3]), (4, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (4, []), (2, []), (6, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 8 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov) ov)⟩ be be)
  be))

theorem shard42_ok : checkFixedMaxPrimeShard 101 67 13 shard42State shard42Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
