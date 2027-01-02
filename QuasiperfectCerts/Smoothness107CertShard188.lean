import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `188` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 3 leaves).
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

def shard188State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 4,
    eNum := 82915,
    eDen := 53856,
    uNum := 33177845,
    uDen := 21551376,
    lNum := 171460910475241683,
    lDen := 111377631855765625,
    mask := 134,
    bit := 256 }

noncomputable def shard188Certs : BTree SubsetStraddleCert :=
  (bn 389544033 ⟨[(30, []), (2, []), (4, []), (4, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (4, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] st ov)⟩
  (bn 134211681 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (4, []), (6, []), (2, [])], (sp 13 6 [(cp 5)] (sp 11 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 16 16 [(cp 31), m8, m8, (cp 31)] (sp 4 12 [(cp 5), (cp 7), (cp 37), (cp 23)] st (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 17 4 [] st ov)))) ov) ov) ov)⟩ be be)
  (bn 402454625 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (4, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 16 16 [(cp 31), m8, m8, (cp 31)] (sp 5 12 [(cp 5), (cp 7), (cp 37), (cp 23)] (sp 4 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 17 4 [] st (sp 14 10 [(cp 29), (cp 7)] st ov))) ov) ov) ov) ov) ov)⟩ be be))

theorem shard188_ok : checkFixedMaxPrimeShard 103 71 13 shard188State shard188Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
