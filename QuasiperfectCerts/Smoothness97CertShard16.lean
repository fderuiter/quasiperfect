import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `16` (`B = 97`, 1 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness97Cert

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

def shard16State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 11, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 429,
    eDen := 240,
    uNum := 429,
    uDen := 240,
    lNum := 210689990794093642683826856971,
    lDen := 117868602126991263642495352809,
    mask := 25,
    bit := 64 }

noncomputable def shard16Certs : BTree SubsetStraddleCert :=
  (bn 3367012 ⟨[(16, [m3, (pm 23), m8, m8]), (2, []), (12, []), (30, []), (4, []), (2, []), (6, []), (16, []), (12, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 12 [(cp 11), (pm 7), (pm 37), (pm 23)] st (sp 8 36 [m8, (pm 1871), m8, (cp 13), m8, (cp 11), m8, (cp 59), m8, (cp 13), m8] st (sp 6 40 [m3, m8, m8, m3, (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), m3, m8, m8, m3] st (sp 4 12 [m8, m3, m8] st ov)))) ov)⟩ be be)

theorem shard16_ok : checkSmoothnessShard 13 shard16State shard16Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
