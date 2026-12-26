import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `17` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 7 leaves).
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

def shard17State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 97869,
    eDen := 57600,
    uNum := 3947383,
    uDen := 2332800,
    lNum := 371712339571135984220526275565006352062653952173553381471234856953224229188715003814884257171,
    lDen := 219672260269362805395432485765621570393858133821125817288514660176061485218350950320295963001,
    mask := 97,
    bit := 128 }

noncomputable def shard17Certs : BTree SubsetStraddleCert :=
  (bn 46167817 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (10, [(cp 19)]), (4, []), (30, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 0 10 [m8, m8, (cp 73)] (sp 6 10 [(pm 29), (cp 19)] st ov) ov))⟩
  (bn 18707209 ⟨[(4, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 12151561 ⟨[(4, []), (2, []), (4, []), (6, []), (6, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov) ov)⟩ be be)
  (bn 26045193 ⟨[(4, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 56445705 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (6, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (4, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 51796745 ⟨[(2, []), (4, []), (4, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (10, [(cp 19)]), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 132171529 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (2, []), (4, []), (16, []), (10, [(cp 19)]), (4, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)))

theorem shard17_ok : checkFixedMaxPrimeShard 101 67 13 shard17State shard17Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
