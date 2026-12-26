import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `6` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 3 leaves).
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

def shard6State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 7, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 36057,
    eDen := 19200,
    uNum := 1454299,
    uDen := 777600,
    lNum := 3419647777214167383318135778644685510297991372837458753113569812879218379331,
    lDen := 1828562307967924922515254505117152441581471245643801642878040629874268596121,
    mask := 37,
    bit := 128 }

noncomputable def shard6Certs : BTree SubsetStraddleCert :=
  (bn 21512489 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (2, []), (8, []), (4, []), (4, []), (30, [])], (sp 5 10 [(pm 29), m3] st ov)⟩
  (bn 12779817 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (30, []), (6, []), (8, []), (4, []), (4, []), (30, [])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be)
  (bn 69370153 ⟨[(10, [m3]), (2, []), (30, []), (4, []), (8, []), (4, []), (4, []), (30, [])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be))

theorem shard6_ok : checkFixedMaxPrimeShard 101 67 13 shard6State shard6Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
