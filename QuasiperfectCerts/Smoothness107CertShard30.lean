import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `30` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 12 leaves).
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

def shard30State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 68289,
    eDen := 39168,
    uNum := 49739833,
    uDen := 28652616,
    lNum := 22076585860609497041,
    lDen := 12717210920076577161,
    mask := 49,
    bit := 256 }

noncomputable def shard30Certs : BTree SubsetStraddleCert :=
  (bn 221365018 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (6, []), (4, []), (2, []), (30, []), (2, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 143561498 ⟨[(10, [m3]), (16, [m3, (pm 23), m8, m8]), (12, []), (30, []), (6, []), (2, []), (22, []), (2, []), (6, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 86221594 ⟨[(2, []), (4, []), (4, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (2, []), (6, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 71414554 ⟨[(2, []), (2, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (4, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 1 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov))⟩ be be)
  (bn 116462362 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (4, []), (22, []), (2, []), (6, []), (4, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov)⟩ be be))
  (bn 213426970 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (2, []), (6, [(pm 5)]), (2, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 192983834 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (4, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))
  (bn 339182362 ⟨[(30, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (6, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 313180954 ⟨[(30, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (6, []), (2, []), (30, []), (2, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 239903514 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (2, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 445944602 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (30, []), (2, []), (22, []), (2, []), (6, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 354464538 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (4, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 8 [m8, m8] st ov) ov)⟩ be be)
  be)))

theorem shard30_ok : checkFixedMaxPrimeShard 103 71 13 shard30State shard30Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
