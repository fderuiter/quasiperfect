import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `151` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 4 leaves).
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

def shard151State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 6,
    eNum := 9794785,
    eDen := 5287680,
    uNum := 3919313255,
    uDen := 2115953280,
    lNum := 47161245466282709185220596930579533809209533636728604153,
    lDen := 25461695913565014532648311019506742220537310923608140625,
    mask := 94,
    bit := 256 }

noncomputable def shard151Certs : BTree SubsetStraddleCert :=
  (bn 167912929 ⟨[(2, []), (4, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] (sp 8 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 153748961 ⟨[(2, []), (4, []), (4, []), (12, []), (6, []), (16, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩
  (bn 135800289 ⟨[(2, []), (6, []), (12, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] (sp 8 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩ be be)
  be)
  (bn 456132065 ⟨[(30, []), (2, []), (4, []), (4, []), (4, []), (6, []), (16, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩ be be))

theorem shard151_ok : checkFixedMaxPrimeShard 103 71 13 shard151State shard151Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
