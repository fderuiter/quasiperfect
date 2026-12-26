import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `110` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 4 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness103Cert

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

def shard110State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 11, 7, 101],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 1718717,
    eDen := 1152000,
    uNum := 31038007,
    uDen := 20808000,
    lNum := 309394032165240415553580151764119708261403290290054718618786154068946428875451460210964187,
    lDen := 207431301684292301477120104458383630372351120678322677717223519303160455808620690488307361,
    mask := 60,
    bit := 128 }

noncomputable def shard110Certs : BTree SubsetStraddleCert :=
  (bn 129752548 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (30, [])], (sp 17 10 [(cp 29), (pm 37)] (sp 11 6 [(cp 11)] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 4 12 [(cp 11), (cp 7), (pm 37), (cp 23)] (sp 1 8 [m8, m8] (sp 0 8 [m8, m8] st ov) ov) ov) ov) ov) ov)⟩
  (bn 117358052 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (30, [])], (sp 17 10 [(cp 29), (cp 37)] (sp 11 6 [(cp 11)] st ov) ov)⟩
  (bn 94240228 ⟨[(2, []), (4, []), (4, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (30, [])], (sp 16 10 [(cp 29), (cp 37)] (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)⟩ be be)
  be)
  (bn 133414372 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (30, [])], (sp 17 10 [(cp 29), (cp 37)] (sp 11 6 [(cp 11)] st ov) ov)⟩ be be))

theorem shard110_ok : checkFixedMaxPrimeShard 101 67 13 shard110State shard110Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
