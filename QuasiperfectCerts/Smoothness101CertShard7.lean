import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `7` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 21 leaves).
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

def shard7State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 17, 13, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 5,
    eNum := 1221909,
    eDen := 663552,
    uNum := 49283663,
    uDen := 26873856,
    lNum := 468337620876344476577337828403122324159513497481,
    lDen := 255431506532747771186884151802005132397014956521,
    mask := 113,
    bit := 128 }

noncomputable def shard7Certs : BTree SubsetStraddleCert :=
  (bn 10748869 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (6, []), (4, []), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 6298053 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (30, []), (6, [(pm 5)]), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 3744197 ⟨[(16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (30, []), (2, []), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 1802693 ⟨[(2, []), (4, []), (12, []), (30, []), (6, []), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 529349 ⟨[(4, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 4 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  be)
  (bn 5063109 ⟨[(4, []), (4, []), (6, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 4467141 ⟨[(4, []), (6, []), (2, []), (6, [(pm 5)]), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 5 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  be))
  (bn 9126341 ⟨[(4, []), (4, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 7381445 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (2, []), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 6627781 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (30, []), (2, []), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  be)
  (bn 10691013 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (30, []), (2, []), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩ be be)))
  (bn 22938053 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (16, []), (2, []), (6, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 7 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 16806341 ⟨[(2, []), (4, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 5 10 [m8, m8, (cp 19)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 14705093 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (2, []), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 14158277 ⟨[(4, []), (4, []), (2, []), (4, []), (6, [(pm 5)]), (16, []), (2, []), (6, []), (4, []), (10, [m3])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  be)
  (bn 21275077 ⟨[(2, []), (4, []), (6, []), (6, []), (2, []), (16, []), (2, []), (6, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 18391493 ⟨[(2, []), (2, []), (4, []), (6, []), (2, []), (16, []), (2, []), (6, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩ be be)
  be))
  (bn 30212549 ⟨[(2, []), (4, []), (4, []), (4, []), (6, []), (30, []), (16, []), (2, []), (6, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 7 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 25338309 ⟨[(2, []), (4, []), (12, []), (6, []), (2, []), (16, []), (2, []), (6, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩
  (bn 23105989 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (30, []), (16, []), (2, []), (6, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  be)
  (bn 30966213 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (16, []), (2, []), (6, []), (4, []), (16, [m3, (cp 89), m8, m8])], (sp 7 10 [m8, m8, (cp 19)] st ov)⟩ be be))))

theorem shard7_ok : checkFixedMaxPrimeShard 97 67 11 shard7State shard7Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
