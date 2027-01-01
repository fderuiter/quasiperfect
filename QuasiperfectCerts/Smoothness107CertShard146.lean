import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `146` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 3 leaves).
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

def shard146State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := true,
    count := 6,
    eNum := 8763755,
    eDen := 4700160,
    uNum := 63327851015,
    uDen := 33972805440,
    lNum := 47553767500278119558617744562229758331,
    lDen := 25511004220949726089869621595247640625,
    mask := 62,
    bit := 256 }

noncomputable def shard146Certs : BTree SubsetStraddleCert :=
  (bn 104866793 ⟨[(2, []), (4, []), (2, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] st (sp 8 16 [(cp 31), m8, m8, (cp 11)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 0 8 [m8, m8] st (sp 9 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) ov))⟩
  (bn 17695721 ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 8 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩ be be)
  (bn 320078825 ⟨[(30, []), (4, []), (4, []), (6, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩ be be))

theorem shard146_ok : checkFixedMaxPrimeShard 103 71 13 shard146State shard146Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
