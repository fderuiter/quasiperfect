import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `44` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 11 leaves).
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

def shard44State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 66963,
    eDen := 38400,
    uNum := 66963,
    uDen := 38400,
    lNum := 42058245670344700789916278836246219606925104051216502742026231901955942059224921753,
    lDen := 24118358981614772046211012892491921928824019270841411550515576823186728668617650129,
    mask := 49,
    bit := 128 }

noncomputable def shard44Certs : BTree SubsetStraddleCert :=
  (bn 50979208 ⟨[(2, []), (4, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (8, []), (6, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 11424136 ⟨[(4, []), (2, []), (6, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (8, []), (6, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 6838664 ⟨[(16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (2, []), (6, [(pm 5)]), (22, []), (8, []), (6, []), (12, []), (30, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov) ov)⟩
  (bn 4345224 ⟨[(16, [m3, (cp 23), m8, m8]), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (12, []), (30, [])], (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 36726152 ⟨[(2, []), (2, []), (4, []), (2, []), (30, []), (4, []), (8, []), (6, []), (12, []), (30, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 1 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st (sp 0 8 [m8, m8] st ov)))⟩
  (bn 27480456 ⟨[(4, []), (4, []), (2, []), (30, []), (6, []), (2, []), (6, [(pm 5)]), (8, []), (6, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 9 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov) ov) ov)⟩ be be)
  be))
  (bn 95052168 ⟨[(10, [m3]), (4, []), (4, []), (2, []), (6, []), (30, []), (2, []), (30, []), (8, []), (6, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 86296968 ⟨[(10, [m3]), (4, []), (2, []), (12, []), (4, []), (2, []), (22, []), (8, []), (6, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 57165192 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (2, []), (4, []), (8, []), (6, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 125452680 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (30, []), (2, []), (8, []), (6, []), (12, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 121734536 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (10, [(cp 43), (pm 37)]), (4, []), (4, []), (8, []), (6, []), (12, []), (30, [])], (sp 1 10 [m8, m8, (cp 73)] st ov)⟩ be be)
  be)))

theorem shard44_ok : checkFixedMaxPrimeShard 101 67 13 shard44State shard44Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
