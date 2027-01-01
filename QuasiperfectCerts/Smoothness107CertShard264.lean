import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `264` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard264State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 13, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 2925715,
    eDen := 1938816,
    uNum := 2925715,
    uDen := 1938816,
    lNum := 97456978131474391732041035175634100489529,
    lDen := 64583793160528561410710678418388828140625,
    mask := 210,
    bit := 256 }

noncomputable def shard264Certs : BTree SubsetStraddleCert :=
  (bn 327154976 ⟨[(30, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 17 16 [(cp 19), m8, m8, (cp 31)] (sp 3 12 [(cp 5), (pm 7), (cp 37), (cp 23)] st ov) ov) ov))⟩
  (bn 197131552 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 17 16 [(cp 19), m8, m8, (cp 31)] st (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 0 8 [m8, m8] (sp 18 4 [] st ov) ov))) (sp 17 16 [(cp 19), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 0 8 [m8, m8] st (sp 18 4 [] (sp 14 10 [(cp 29), (cp 19)] st ov) ov)) ov) ov)) ov)⟩ be be)
  be)

theorem shard264_ok : checkFixedMaxPrimeShard 103 71 13 shard264State shard264Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
