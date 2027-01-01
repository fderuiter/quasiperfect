import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `160` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 19 leaves).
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

def shard160State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 6,
    eNum := 15505105,
    eDen := 8616960,
    uNum := 6204257015,
    uDen := 3448220160,
    lNum := 64233425483381111606119775099602282357960971,
    lDen := 35700336784316951541050591943870409980765625,
    mask := 174,
    bit := 256 }

noncomputable def shard160Certs : BTree SubsetStraddleCert :=
  (bn 295840481 ⟨[(30, []), (4, []), (2, []), (4, []), (6, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 31), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov) ov)⟩
  (bn 167877345 ⟨[(2, []), (4, []), (4, []), (2, []), (22, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 0 8 [m8, m8] (sp 10 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov) ov)⟩
  (bn 60869345 ⟨[(4, []), (4, []), (2, []), (4, []), (2, []), (30, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 10 16 [(pm 31), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov))⟩
  (bn 18131681 ⟨[(4, []), (6, []), (30, []), (2, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 6 [(cp 5)] st ov)⟩
  (bn 12790497 ⟨[(2, []), (2, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 6 [(cp 5)] (sp 9 16 [(cp 31), m8, m8, (cp 11)] st (sp 1 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 0 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov))) ov)⟩ be be)
  be)
  (bn 92687073 ⟨[(2, []), (4, []), (2, []), (30, []), (6, []), (30, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov) ov)⟩ be be))
  (bn 281033441 ⟨[(30, []), (2, []), (2, []), (2, []), (22, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] (sp 9 16 [(cp 31), m8, m8, (cp 11)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 1 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 10 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov)) ov)⟩
  (bn 218770145 ⟨[(2, []), (2, []), (4, []), (12, []), (6, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩
  (bn 197462753 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (30, []), (4, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 11 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩ be be)
  be)
  (bn 290204385 ⟨[(30, []), (4, []), (2, []), (12, []), (30, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 31), m8, m8, (cp 11)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)) ov)⟩ be be)))
  (bn 415279841 ⟨[(30, []), (2, []), (2, []), (2, []), (2, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 10 16 [(cp 31), m8, m8, (cp 11)] st (sp 3 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 8 [m8, m8] st (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] (sp 6 12 [(pm 29), (cp 7), (cp 11)] st ov) ov))) (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 8 [m8, m8] (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st (sp 6 12 [(pm 29), (cp 7), (cp 11)] st ov)) ov) ov)))))⟩
  (bn 386730721 ⟨[(30, []), (2, []), (4, []), (4, []), (12, []), (30, []), (4, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 11 16 [(pm 31), m8, m8, (cp 11)] (sp 1 8 [m8, m8] st (sp 12 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov)⟩
  (bn 377559777 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (22, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov) ov) ov)⟩
  (bn 302082785 ⟨[(30, []), (4, []), (4, []), (30, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 6 [(cp 5)] st ov)⟩ be be)
  be)
  (bn 404499169 ⟨[(30, []), (2, []), (6, []), (12, []), (30, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 31), m8, m8, (cp 11)] st ov))⟩ be be))
  (bn 482511585 ⟨[(30, []), (2, []), (2, []), (2, []), (2, []), (6, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] (sp 7 12 [(pm 29), (cp 7), (cp 11)] st ov) ov)) ov)) (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st (sp 7 12 [(pm 29), (cp 7), (cp 11)] st ov)) ov) ov) ov))) (sp 11 16 [(pm 31), m8, m8, (cp 11)] (sp 4 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st (sp 7 12 [(pm 29), (cp 7), (cp 11)] st ov))) (sp 1 8 [m8, m8] (sp 12 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)) ov) ov) ov))⟩
  (bn 439913185 ⟨[(30, []), (2, []), (4, []), (4, []), (6, []), (12, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 436611809 ⟨[(30, []), (2, []), (4, []), (30, []), (6, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 31), m8, m8, (cp 11)] st ov))⟩ be be)
  be)
  (bn 521153249 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (6, []), (2, []), (4, []), (8, []), (16, []), (4, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st ov)⟩ be be))))

theorem shard160_ok : checkFixedMaxPrimeShard 103 71 13 shard160State shard160Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
