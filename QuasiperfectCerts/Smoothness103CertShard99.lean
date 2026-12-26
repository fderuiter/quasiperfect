import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `99` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 1 leaves).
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

def shard99State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 11, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 105545,
    eDen := 72000,
    uNum := 105545,
    uDen := 72000,
    lNum := 409167778385602359224584569293047769793722582168496334184775540013213856583598991065483296489576060977,
    lDen := 279126980317539735572717489644345597791707443493598201992292388816144233008863277664997324356275640625,
    mask := 74,
    bit := 128 }

noncomputable def shard99Certs : BTree SubsetStraddleCert :=
  (bn 112197200 ⟨[(2, []), (2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (16, []), (6, []), (30, [])], (sp 11 6 [(cp 5)] (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 16 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov)⟩ be be)

theorem shard99_ok : checkFixedMaxPrimeShard 101 67 13 shard99State shard99Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
