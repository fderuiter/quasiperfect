import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `107` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 13 leaves).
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

def shard107State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 4017,
    eDen := 2448,
    uNum := 4017,
    uDen := 2448,
    lNum := 473755438157302804283,
    lDen := 288711490818762708489,
    mask := 17,
    bit := 256 }

noncomputable def shard107Certs : BTree SubsetStraddleCert :=
  (bn 358199568 ⟨[(30, []), (2, []), (4, []), (2, []), (6, []), (12, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (6, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 1 8 [m8, m8] st ov) ov) ov)⟩
  (bn 208396560 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (4, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (6, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 155840784 ⟨[(10, [m3]), (4, []), (2, []), (12, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (6, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov))⟩
  (bn 108835088 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (6, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 200888592 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (4, []), (30, []), (22, []), (6, []), (12, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 12 36 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8, (cp 59), m8, (cp 13), m8] st ov))⟩ be be))
  (bn 273658128 ⟨[(30, []), (2, []), (12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 223072528 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (6, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov) ov)⟩ be be)
  be))
  (bn 476639504 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (4, []), (12, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (cp 37), (pm 23)] (sp 2 8 [m8, m8] (sp 11 36 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8, (cp 59), m8, (cp 13), m8] st ov) ov) ov) ov)⟩
  (bn 423608592 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 414437648 ⟨[(30, []), (10, [m3]), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (6, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 440914192 ⟨[(30, []), (10, [m3]), (4, []), (2, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (6, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 525455632 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (6, []), (4, []), (2, []), (30, []), (22, []), (6, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 5 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov) ov)⟩
  (bn 510779664 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (6, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (6, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 4 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 2 8 [m8, m8] st (sp 12 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov))) ov)⟩ be be)
  be)))

theorem shard107_ok : checkFixedMaxPrimeShard 103 71 13 shard107State shard107Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
