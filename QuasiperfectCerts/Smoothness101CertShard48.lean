import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `48` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 4 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness101Cert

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

def shard48State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 13, 11, 7, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 6,
    eNum := 9224215,
    eDen := 4976640,
    uNum := 9224215,
    uDen := 4976640,
    lNum := 41852138583772026157368824327361115273420613860205249667,
    lDen := 22581685064636932956705434855550847163072444007939390625,
    mask := 94,
    bit := 128 }

noncomputable def shard48Certs : BTree SubsetStraddleCert :=
  (bn 25624952 ⟨[(2, []), (4, []), (6, []), (12, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 8 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 20984184 ⟨[(2, []), (4, []), (2, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 7 10 [(pm 29), (cp 37)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 8 16 [(cp 19), m8, m8, (cp 11)] st (sp 0 8 [m8, m8] st (sp 9 8 [m8, m8] st ov)))) ov)⟩
  (bn 18678136 ⟨[(2, []), (2, []), (4, []), (6, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 8 10 [(pm 29), (cp 19)] st ov)⟩ be be)
  be)
  (bn 28320120 ⟨[(2, []), (4, []), (2, []), (2, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, []), (2, [])], (sp 8 10 [(pm 29), (cp 19)] st (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 71)] st (sp 3 12 [(cp 11), (cp 7), (pm 37), (pm 23)] (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 10 8 [m8, m8] st ov) ov) ov) ov)) ov))⟩ be be))

theorem shard48_ok : checkFixedMaxPrimeShard 97 67 11 shard48State shard48Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
