import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `104` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard104State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1755429,
    eDen := 969408,
    uNum := 1755429,
    uDen := 969408,
    lNum := 42199698788555589369162201900282223735503217483,
    lDen := 23304137207260703212949674120059013202130622569,
    mask := 209,
    bit := 256 }

noncomputable def shard104Certs : BTree SubsetStraddleCert :=
  (bn 276942096 ⟨[(30, []), (16, [m3, (cp 23), m8, m8]), (4, []), (2, []), (30, []), (4, []), (16, []), (6, []), (12, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 180505872 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (30, []), (4, []), (16, []), (6, []), (12, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 9 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov) ov)⟩
  (bn 140549392 ⟨[(10, [m3]), (2, []), (4, []), (2, []), (22, []), (4, []), (16, []), (6, []), (12, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 496012560 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (6, []), (2, []), (4, []), (16, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 289430800 ⟨[(30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (6, []), (12, []), (4, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st (sp 8 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st (sp 5 10 [(cp 29), (cp 19)] st ov)))⟩ be be)
  be))

theorem shard104_ok : checkFixedMaxPrimeShard 103 71 13 shard104State shard104Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
