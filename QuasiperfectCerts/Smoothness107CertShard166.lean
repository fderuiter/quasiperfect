import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `166` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 4 leaves).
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

def shard166State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 13, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := true,
    count := 7,
    eNum := 348160085,
    eDen := 186126336,
    uNum := 2515842808505,
    uDen := 1345323095424,
    lNum := 83803937694101749771124210434773992449649413803,
    lDen := 44813983652366002948716621937057405569670140625,
    mask := 246,
    bit := 256 }

noncomputable def shard166Certs : BTree SubsetStraddleCert :=
  (bn 285757289 ⟨[(30, []), (4, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩
  (bn 218115945 ⟨[(2, []), (2, []), (4, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] st ov)⟩
  (bn 136875881 ⟨[(2, []), (4, []), (12, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (pm 31)] (sp 0 8 [m8, m8] (sp 10 4 [] st ov) ov) ov))⟩ be be)
  be)
  (bn 346558313 ⟨[(30, []), (2, []), (2, []), (4, []), (12, []), (4, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (pm 31)] st (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 11 4 [] st ov) ov)))⟩ be be))

theorem shard166_ok : checkFixedMaxPrimeShard 103 71 13 shard166State shard166Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
