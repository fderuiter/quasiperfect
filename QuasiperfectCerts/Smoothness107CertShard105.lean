import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `105` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 7 leaves).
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

def shard105State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 76323,
    eDen := 44064,
    uNum := 76323,
    uDen := 44064,
    lNum := 144242393171186827257092373557248654931803,
    lDen := 83276350524979196089742654293184391144009,
    mask := 81,
    bit := 256 }

noncomputable def shard105Certs : BTree SubsetStraddleCert :=
  (bn 149824784 ⟨[(10, [m3]), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (30, []), (6, []), (6, [(pm 5)]), (16, []), (6, []), (12, []), (4, [])], (sp 2 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov)⟩
  (bn 62047504 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (6, []), (2, []), (30, []), (16, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 52749584 ⟨[(4, []), (4, []), (4, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (6, []), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 128226576 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (30, []), (2, []), (22, []), (16, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 452207888 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (30, []), (6, [(pm 5)]), (16, []), (6, []), (12, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov)⟩
  (bn 398689552 ⟨[(30, []), (2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (6, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 5 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st (sp 1 10 [m8, m8, (cp 73)] (sp 11 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov) ov)))⟩ be be)
  (bn 474391824 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (30, []), (6, []), (2, []), (6, [(pm 5)]), (16, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 2 8 [m8, m8] st ov) ov) ov)⟩ be be)))

theorem shard105_ok : checkFixedMaxPrimeShard 103 71 13 shard105State shard105Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
