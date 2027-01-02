import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `64` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 3 leaves).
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

def shard64State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 7, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 4,
    eNum := 49749,
    eDen := 26928,
    uNum := 19906707,
    uDen := 10775688,
    lNum := 74244029671282298250841,
    lDen := 40189024019308473492561,
    mask := 133,
    bit := 256 }

noncomputable def shard64Certs : BTree SubsetStraddleCert :=
  (bn 105416785 ⟨[(2, []), (4, []), (2, []), (12, []), (2, []), (4, []), (4, []), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 33917009 ⟨[(4, []), (30, []), (4, []), (2, []), (4, []), (4, []), (12, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 210782289 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (6, []), (30, []), (4, []), (4, []), (12, []), (4, [])], (sp 1 10 [m8, m8, (cp 73)] st ov)⟩ be be))

theorem shard64_ok : checkFixedMaxPrimeShard 103 71 13 shard64State shard64Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
