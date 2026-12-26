import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `10` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 6 leaves).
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

def shard10State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 66963,
    eDen := 38400,
    uNum := 48774011,
    uDen := 28090800,
    lNum := 264428673411730951470655639000821420816678768366746889205036037939946451,
    lDen := 152294489322433625538204650078069812973225150326450516692235520348764881,
    mask := 49,
    bit := 128 }

noncomputable def shard10Certs : BTree SubsetStraddleCert :=
  (bn 27445645 ⟨[(4, []), (4, []), (2, []), (30, []), (4, []), (2, []), (22, []), (2, []), (6, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov) ov)⟩
  (bn 20107661 ⟨[(4, []), (2, []), (4, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (2, []), (6, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 7686541 ⟨[(16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (6, []), (2, []), (22, []), (2, []), (6, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 24756621 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (6, []), (4, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 118512013 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (4, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 106046861 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (4, []), (30, []), (30, []), (4, []), (2, []), (6, []), (4, []), (30, [])], (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)⟩ be be)
  be))

theorem shard10_ok : checkFixedMaxPrimeShard 101 67 13 shard10State shard10Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
