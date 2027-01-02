import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `118` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard118State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 7107,
    eDen := 4488,
    uNum := 7107,
    uDen := 4488,
    lNum := 26506258361757336041,
    lDen := 16738452319578706161,
    mask := 129,
    bit := 256 }

noncomputable def shard118Certs : BTree SubsetStraddleCert :=
  (bn 391624720 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 224385040 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 1 8 [m8, m8] st (sp 13 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] st ov)) ov))⟩
  (bn 209709072 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st (sp 1 8 [m8, m8] st (sp 13 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] (sp 12 10 [(pm 29), (pm 7)] st ov) ov))))⟩ be be)
  be)
  (bn 510064656 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 477952016 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard118_ok : checkFixedMaxPrimeShard 103 71 13 shard118State shard118Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
