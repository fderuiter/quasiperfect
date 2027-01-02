import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `14` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 6 leaves).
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

def shard14State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [7, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 3,
    eNum := 2163,
    eDen := 1224,
    uNum := 34908863,
    uDen := 19837062,
    lNum := 38519836127641,
    lDen := 21889007887761,
    mask := 5,
    bit := 256 }

noncomputable def shard14Certs : BTree SubsetStraddleCert :=
  (bn 216694867 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (6, []), (2, []), (4, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 93503571 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (6, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 0 10 [m8, m8, (cp 73)] st ov))⟩
  (bn 84205651 ⟨[(2, []), (4, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (4, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 145195091 ⟨[(10, [m3]), (16, [m3, (pm 23), m8, m8]), (4, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (4, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 519077971 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (2, []), (4, []), (4, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 359759955 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (6, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard14_ok : checkFixedMaxPrimeShard 103 71 13 shard14State shard14Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
