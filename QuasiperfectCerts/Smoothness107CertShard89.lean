import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `89` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard89State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 11, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1097877,
    eDen := 587520,
    uNum := 1097877,
    uDen := 587520,
    lNum := 10333957320038073383618035994707426767447259072790914857679777,
    lDen := 5530137176921429282252148106721027807020287911909938629630801,
    mask := 105,
    bit := 256 }

noncomputable def shard89Certs : BTree SubsetStraddleCert :=
  (bn 114296464 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (16, []), (10, [(cp 19)]), (16, []), (12, []), (18, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 3 12 [(cp 11), (pm 7), (pm 37), (pm 23)] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 8 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov) ov) ov)⟩ be be)

theorem shard89_ok : checkFixedMaxPrimeShard 103 71 13 shard89State shard89Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
