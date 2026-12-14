import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `40` (`B = 97`, 16 leaves).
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

def shard40State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 11, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 715,
    eDen := 480,
    uNum := 715,
    uDen := 480,
    lNum := 5162051593341173157314297041,
    lDen := 3465477650829044982253890625,
    mask := 26,
    bit := 64 }

noncomputable def shard40Certs : BTree SubsetStraddleCert :=
  (bn 15198056 ⟨[(4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 14 16 [(cp 19), m8, m8, (cp 11)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] st ov)) (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 10 12 [(cp 29), (cp 79), (cp 11)] st (sp 12 40 [(cp 61), m8, m8, (cp 61), (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 61), m8, m8, (cp 79)] st (sp 7 12 [m8, (cp 19), m8] st ov)))) ov))⟩
  (bn 8519528 ⟨[(4, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 6 6 [(cp 11)] (sp 12 16 [(cp 31), m8, m8, (cp 31)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)⟩
  (bn 6225256 ⟨[(4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (6, []), (16, []), (6, [])], (sp 9 6 [(cp 11)] st (sp 14 16 [(cp 31), m8, m8, (cp 71)] st (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))⟩
  (bn 4978536 ⟨[(4, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 13 16 [(cp 19), m8, m8, (cp 11)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))⟩
  (bn 491368 ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 6 6 [(cp 11)] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)⟩ be be)
  be)
  (bn 8251240 ⟨[(4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 14 16 [(cp 19), m8, m8, (cp 71)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)⟩ be be))
  (bn 14646888 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (6, [])], (sp 10 6 [(cp 11)] (sp 15 16 [(cp 31), m8, m8, (cp 71)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)⟩
  (bn 11529064 ⟨[(4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 9 6 [(cp 11)] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)))⟩ be be)
  (bn 14651240 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 8 6 [(cp 11)] st (sp 14 16 [(cp 31), m8, m8, (cp 71)] st ov))⟩ be be)))
  (bn 30928232 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (16, []), (6, []), (16, []), (6, [])], (sp 10 6 [(cp 11)] (sp 15 16 [(cp 31), m8, m8, (cp 71)] st (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)) ov)⟩
  (bn 26771304 ⟨[(2, []), (4, []), (2, []), (4, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 7 6 [(cp 11)] st (sp 13 16 [(cp 31), m8, m8, (cp 71)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 12 [(cp 11), (pm 7), (cp 37), (cp 23)] st ov)) (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 12 [(cp 11), (pm 7), (cp 37), (cp 23)] st (sp 0 8 [m8, m8] st ov)) ov)))⟩
  (bn 26394472 ⟨[(2, []), (4, []), (2, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 7 6 [(cp 11)] (sp 13 16 [(cp 31), m8, m8, (cp 71)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 12 [(cp 11), (pm 7), (cp 37), (cp 23)] st (sp 0 8 [m8, m8] st ov))) (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)⟩ be be)
  (bn 29654888 ⟨[(2, []), (4, []), (4, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 7 6 [(cp 11)] (sp 13 16 [(cp 31), m8, m8, (cp 31)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)⟩ be be))
  (bn 32157544 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (6, []), (2, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 8 6 [(cp 11)] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)))) ov)⟩
  (bn 31388520 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (sp 15 16 [(cp 19), m8, m8, (cp 71)] st (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(cp 11), (pm 7), (cp 37), (cp 23)] st ov)))⟩ be be)
  (bn 32759144 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (16, []), (6, []), (16, []), (6, [])], (sp 10 6 [(cp 11)] st (sp 15 16 [(cp 31), m8, m8, (cp 71)] (sp 4 12 [(cp 11), (pm 7), (cp 37), (pm 23)] st (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov))) ov))⟩ be be))))

theorem shard40_ok : checkSmoothnessShard 13 shard40State shard40Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
