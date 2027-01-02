import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `154` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard154State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := true,
    count := 7,
    eNum := 294596995,
    eDen := 155105280,
    uNum := 2128790068735,
    uDen := 1121102579520,
    lNum := 810061253732732481709321988553629153587403691972039979017,
    lDen := 426615273763009215819211326812150268671104095886976265625,
    mask := 238,
    bit := 256 }

noncomputable def shard154Certs : BTree SubsetStraddleCert :=
  (bn 291507945 ⟨[(30, []), (4, []), (2, []), (4, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩ be be)

theorem shard154_ok : checkFixedMaxPrimeShard 103 71 13 shard154State shard154Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
