import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `124` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard124State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 11856845,
    eDen := 6462720,
    uNum := 96548595,
    uDen := 52778880,
    lNum := 922199183281430916788396489517608902641,
    lDen := 504132824814263985503509976473108890625,
    mask := 158,
    bit := 256 }

noncomputable def shard124Certs : BTree SubsetStraddleCert :=
  (bn 53488100 ⟨[(4, []), (4, []), (4, []), (6, []), (2, []), (4, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 11)] st ov))⟩
  (bn 17082852 ⟨[(4, []), (30, []), (2, []), (2, []), (4, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 8 16 [(cp 31), m8, m8, (cp 11)] st ov) ov) ov)⟩
  (bn 14846436 ⟨[(2, []), (2, []), (4, []), (6, []), (2, []), (4, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 1 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 0 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 10 16 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11)] st (sp 5 12 [(pm 29), (cp 7), (cp 11)] st ov))) (sp 0 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 10 16 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov))))⟩ be be)
  be)
  (bn 403450340 ⟨[(30, []), (2, []), (12, []), (30, []), (2, []), (4, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 4 6 [(cp 5)] (sp 9 16 [(cp 31), m8, m8, (cp 11)] st (sp 1 8 [m8, m8] st (sp 10 16 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st (sp 5 12 [(pm 29), (cp 7), (cp 11)] (sp 6 40 [(pm 61), m8, m8, (pm 61), (cp 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 23), m8, m8, (cp 53)] st ov) ov)))) ov)⟩
  (bn 105912804 ⟨[(2, []), (4, []), (2, []), (6, []), (22, []), (4, []), (6, []), (16, []), (2, []), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 0 8 [m8, m8] (sp 10 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st (sp 5 12 [(cp 29), (cp 7), (cp 11)] st ov)) ov)) ov)⟩ be be)
  be))

theorem shard124_ok : checkFixedMaxPrimeShard 103 71 13 shard124State shard124Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
