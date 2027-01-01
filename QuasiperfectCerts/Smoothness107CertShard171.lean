import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `171` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 19 leaves).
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

def shard171State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 13, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := false,
    count := 6,
    eNum := 15137395,
    eDen := 8460288,
    uNum := 6057120485,
    uDen := 3385525248,
    lNum := 6915600989581354637561466296977224310683205651809,
    lDen := 3865411510728793884487444382533784484399703140625,
    mask := 118,
    bit := 256 }

noncomputable def shard171Certs : BTree SubsetStraddleCert :=
  (bn 270022497 ⟨[(30, []), (6, []), (12, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] st ov)⟩
  (bn 159950689 ⟨[(2, []), (4, []), (2, []), (12, []), (2, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov)) (sp 10 16 [(cp 19), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 0 8 [m8, m8] (sp 11 4 [] st ov) ov) ov) ov)) ov)⟩
  (bn 128206689 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (30, []), (30, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (pm 31)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov) ov)⟩
  (bn 92456801 ⟨[(2, []), (4, []), (2, []), (6, []), (2, []), (30, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (pm 31)] st ov))⟩
  (bn 48310113 ⟨[(4, []), (2, []), (2, []), (4, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 19), m8, m8, (cp 31)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov))) ov)⟩ be be)
  be)
  (bn 158664545 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 71)] st ov)⟩ be be))
  (bn 197232481 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 11 16 [(cp 19), m8, m8, (cp 71)] st (sp 4 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov))))⟩
  (bn 186451809 ⟨[(2, []), (4, []), (4, []), (6, []), (12, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩
  (bn 177280865 ⟨[(2, []), (4, []), (2, []), (6, []), (4, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩ be be)
  be)
  (bn 254289761 ⟨[(2, []), (2, []), (4, []), (4, []), (4, []), (12, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st ov)⟩ be be)))
  (bn 436381537 ⟨[(30, []), (2, []), (4, []), (6, []), (2, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 31)] st (sp 1 8 [m8, m8] (sp 11 4 [] st ov) ov))))⟩
  (bn 358713185 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 11 16 [(cp 19), m8, m8, (cp 71)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 1 8 [m8, m8] st (sp 12 4 [] st (sp 9 40 [(pm 61), m8, m8, (pm 61), (cp 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (pm 23), m8, m8, (cp 79)] st ov)))) ov))⟩
  (bn 302135137 ⟨[(30, []), (4, []), (6, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 3 6 [(cp 5)] (sp 9 16 [(cp 19), m8, m8, (cp 31)] st ov) ov)⟩
  (bn 289974113 ⟨[(30, []), (4, []), (2, []), (12, []), (2, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 31)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st ov) ov) ov))⟩ be be)
  be)
  (bn 386500449 ⟨[(30, []), (2, []), (4, []), (4, []), (12, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 11 16 [(cp 19), m8, m8, (pm 31)] st ov))⟩ be be))
  (bn 482617185 ⟨[(30, []), (2, []), (2, []), (2, []), (2, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st (sp 11 16 [(cp 19), m8, m8, (cp 31)] st (sp 4 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 2 10 [m8, m8, (cp 73)] (sp 1 8 [m8, m8] st (sp 12 4 [] st ov)) (sp 1 8 [m8, m8] (sp 12 4 [] st ov) ov)) ov) ov)))⟩
  (bn 471500641 ⟨[(30, []), (2, []), (2, []), (6, []), (12, []), (6, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 11 16 [(cp 19), m8, m8, (pm 31)] (sp 2 8 [m8, m8] st (sp 1 8 [m8, m8] st (sp 12 4 [] st ov))) ov))⟩
  (bn 457230177 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (30, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 11 16 [(cp 19), m8, m8, (cp 71)] (sp 4 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st (sp 1 8 [m8, m8] st (sp 12 4 [] st ov))) ov) ov)⟩ be be)
  be)
  (bn 518031201 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (6, []), (2, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 12 16 [(cp 19), m8, m8, (cp 71)] st (sp 5 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 1 8 [m8, m8] st (sp 13 4 [] st ov))) ov) ov)) (sp 12 16 [(cp 19), m8, m8, (cp 71)] (sp 5 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 1 8 [m8, m8] (sp 13 4 [] st ov) ov) ov) ov) ov) ov))⟩ be be))))

theorem shard171_ok : checkFixedMaxPrimeShard 103 71 13 shard171State shard171Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
