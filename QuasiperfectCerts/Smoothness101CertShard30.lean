import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `30` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 20 leaves).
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

def shard30State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 17, 13, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 1221909,
    eDen := 663552,
    uNum := 1221909,
    uDen := 663552,
    lNum := 3085458563598410242089811575435218140903487100540921,
    lDen := 1675886114361358126757146919972955673656815129734281,
    mask := 113,
    bit := 128 }

noncomputable def shard30Certs : BTree SubsetStraddleCert :=
  (bn 17320388 ⟨[(2, []), (4, []), (4, []), (6, [(pm 5)]), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 9456068 ⟨[(4, []), (2, []), (4, []), (6, [(pm 5)]), (16, []), (2, []), (6, []), (12, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 4280772 ⟨[(4, []), (30, []), (4, []), (30, []), (16, []), (2, []), (6, []), (12, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 2296260 ⟨[(16, [m3, (pm 23), m8, m8]), (12, []), (30, []), (6, [(pm 5)]), (16, []), (2, []), (6, []), (12, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 1323460 ⟨[(2, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 0 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov) ov) ov)⟩ be be)
  be)
  (bn 7086532 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (2, []), (16, []), (2, []), (6, []), (12, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 5915076 ⟨[(4, []), (2, []), (4, []), (12, []), (4, []), (16, []), (2, []), (6, []), (12, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st (sp 1 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov))⟩ be be)
  be))
  (bn 13705668 ⟨[(4, []), (4, []), (2, []), (30, []), (2, []), (16, []), (2, []), (6, []), (12, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 11616708 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 11149764 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (2, []), (16, []), (2, []), (6, []), (12, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  be)
  (bn 16943556 ⟨[(2, []), (12, []), (6, []), (6, [(pm 5)]), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩ be be)))
  (bn 22021060 ⟨[(2, []), (4, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 19481028 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 19104196 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (12, []), (30, []), (6, []), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 18235844 ⟨[(2, []), (2, []), (6, []), (12, []), (4, []), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  be)
  (bn 20989380 ⟨[(2, []), (4, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩ be be))
  (bn 29430212 ⟨[(2, []), (4, []), (4, []), (30, []), (30, []), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 26264004 ⟨[(2, []), (4, []), (2, []), (10, [(cp 43), (cp 19)]), (4, []), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 22155716 ⟨[(2, []), (4, []), (2, []), (12, []), (30, []), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  be)
  (bn 31459780 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, [(pm 5)]), (16, []), (2, []), (6, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩ be be))))

theorem shard30_ok : checkFixedMaxPrimeShard 97 67 11 shard30State shard30Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
