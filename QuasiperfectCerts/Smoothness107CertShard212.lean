import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `212` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard212State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 13, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 7,
    eNum := 348160085,
    eDen := 186126336,
    uNum := 6287361535,
    uDen := 3361906944,
    lNum := 201225222120452846255773923893011923739148356702203,
    lDen := 107598374749330773079868609270874830772778007640625,
    mask := 246,
    bit := 256 }

noncomputable def shard212Certs : BTree SubsetStraddleCert :=
  (bn 138743656 ⟨[(2, []), (2, []), (30, []), (4, []), (4, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (cp 71)] st ov)⟩
  (bn 43028328 ⟨[(4, []), (2, []), (6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (pm 31)] st ov) ov)⟩ be be)
  be)

theorem shard212_ok : checkFixedMaxPrimeShard 103 71 13 shard212State shard212Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
