import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `26` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 7 leaves).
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

def shard26State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 17, 11, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 1033923,
    eDen := 552960,
    uNum := 1033923,
    uDen := 552960,
    lNum := 29824498718570791649387675443926613644983264550489238516650819,
    lDen := 15953917844484007418849538526285852290629790172226965666546449,
    mask := 105,
    bit := 128 }

noncomputable def shard26Certs : BTree SubsetStraddleCert :=
  (bn 11538852 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (30, []), (16, []), (2, []), (16, []), (12, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 5341604 ⟨[(4, []), (2, []), (30, []), (6, []), (16, []), (2, []), (16, []), (12, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 2785700 ⟨[(16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (6, []), (16, []), (2, []), (16, []), (12, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  (bn 9707940 ⟨[(4, []), (2, []), (6, []), (2, []), (16, []), (2, []), (16, []), (12, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩ be be))
  (bn 25432484 ⟨[(2, []), (4, []), (6, []), (30, []), (16, []), (2, []), (16, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 12665252 ⟨[(4, []), (4, []), (30, []), (4, []), (16, []), (2, []), (16, []), (12, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  (bn 30540196 ⟨[(2, []), (4, []), (4, []), (2, []), (12, []), (16, []), (2, []), (16, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩ be be)))

theorem shard26_ok : checkFixedMaxPrimeShard 97 67 11 shard26State shard26Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
