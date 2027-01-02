import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `197` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 7 leaves).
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

def shard197State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 9794785,
    eDen := 5287680,
    uNum := 9794785,
    uDen := 5287680,
    lNum := 113240885279998734444423003190611439902446786375121576872553,
    lDen := 61133531888469599892888594757835688071510083527583145640625,
    mask := 94,
    bit := 256 }

noncomputable def shard197Certs : BTree SubsetStraddleCert :=
  (bn 96503264 ⟨[(2, []), (4, []), (2, []), (2, []), (2, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov) ov) ov) ov)⟩
  (bn 50603488 ⟨[(4, []), (4, []), (30, []), (2, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 3 6 [(cp 5)] st ov)⟩
  (bn 19023328 ⟨[(4, []), (4, []), (6, []), (30, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 8 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩ be be)
  (bn 59901408 ⟨[(4, []), (4, []), (2, []), (6, []), (6, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩ be be))
  (bn 411370976 ⟨[(30, []), (2, []), (2, []), (30, []), (4, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩
  (bn 210798048 ⟨[(2, []), (2, []), (2, []), (6, []), (2, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 0 8 [m8, m8] st (sp 10 16 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov))))))⟩ be be)
  (bn 482870752 ⟨[(30, []), (2, []), (2, []), (2, []), (2, []), (12, []), (16, []), (6, []), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (cp 11)] st (sp 4 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] (sp 11 16 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov) ov) ov) ov))⟩ be be)))

theorem shard197_ok : checkFixedMaxPrimeShard 103 71 13 shard197State shard197Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
