import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `26` (`B = 97`, 20 leaves).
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

def shard26State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 3,
    eNum := 385,
    eDen := 240,
    uNum := 3135,
    uDen := 1960,
    lNum := 56269749707632327744659,
    lDen := 35180261926797435765625,
    mask := 14,
    bit := 64 }

noncomputable def shard26Certs : BTree SubsetStraddleCert :=
  (bn 22403642 ⟨[(2, []), (4, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, [])], (sp 8 6 [(cp 11)] st (sp 12 16 [(cp 31), m8, m8, (cp 71)] (sp 2 12 [(cp 11), (cp 7), (cp 37), (cp 23)] st ov) ov))⟩
  (bn 13040698 ⟨[(4, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, [])], (sp 8 6 [(cp 11)] st ov)⟩
  (bn 5914170 ⟨[(4, []), (2, []), (4, []), (12, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (sp 6 6 [(cp 11)] st (sp 11 16 [(cp 31), m8, m8, (cp 71)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov))⟩
  (bn 2862650 ⟨[(2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (sp 6 6 [(cp 11)] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)⟩
  (bn 2093626 ⟨[(2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (4, []), (16, []), (2, []), (6, [])], (sp 12 16 [(pm 31), m8, m8, (cp 71)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))⟩ be be)
  be)
  (bn 11397690 ⟨[(4, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (4, []), (16, []), (2, []), (6, [])], (sp 8 6 [(cp 11)] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)⟩
  (bn 6093882 ⟨[(4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, [])], (sp 8 6 [(cp 11)] (sp 12 16 [(cp 31), m8, m8, (cp 71)] st (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)) ov)⟩ be be)
  be))
  (bn 14519866 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (6, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (sp 7 6 [(cp 11)] (sp 12 16 [(cp 31), m8, m8, (cp 71)] st ov) ov)⟩
  (bn 14449210 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (4, []), (2, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, [])], (sp 8 6 [(cp 11)] st (sp 12 16 [(cp 31), m8, m8, (cp 71)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 12 [(cp 11), (cp 7), (cp 37), (cp 23)] st ov)) (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)))⟩
  (bn 14072378 ⟨[(4, []), (4, []), (2, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, [])], (sp 8 6 [(cp 11)] (sp 12 16 [(cp 31), m8, m8, (cp 71)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)⟩ be be)
  be)
  (bn 16133690 ⟨[(4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (sp 7 6 [(cp 11)] st (sp 12 16 [(cp 31), m8, m8, (cp 71)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov))⟩ be be)))
  (bn 30617146 ⟨[(2, []), (4, []), (4, []), (2, []), (12, []), (30, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (sp 7 6 [(cp 11)] (sp 12 16 [(cp 31), m8, m8, (cp 71)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(cp 11), (cp 7), (pm 37), (cp 23)] (sp 0 8 [m8, m8] st ov) ov)) (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(cp 11), (cp 7), (pm 37), (cp 23)] st ov) ov)) ov)⟩
  (bn 28240954 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (16, []), (2, []), (6, [])], (sp 9 6 [(cp 11)] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov))⟩
  (bn 24599610 ⟨[(2, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, [])], (sp 9 6 [(cp 11)] (sp 13 16 [(cp 31), m8, m8, (cp 71)] st (sp 3 12 [(cp 11), (cp 7), (cp 37), (pm 23)] (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov)) (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov) ov))) ov)⟩
  (bn 23998010 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (sp 7 6 [(cp 11)] (sp 12 16 [(cp 31), m8, m8, (cp 31)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)⟩ be be)
  be)
  (bn 29272634 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (2, []), (4, []), (16, []), (2, []), (6, [])], (sp 9 6 [(cp 11)] (sp 13 16 [(cp 31), m8, m8, (cp 71)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(cp 11), (cp 7), (pm 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov) ov))) ov)⟩ be be))
  (bn 32627770 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, [])], (sp 9 6 [(cp 11)] (sp 13 16 [(cp 31), m8, m8, (cp 71)] st ov) ov)⟩
  (bn 32026170 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (sp 7 6 [(cp 11)] (sp 12 16 [(cp 31), m8, m8, (cp 31)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)⟩
  (bn 31257146 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (4, []), (16, []), (2, []), (6, [])], (sp 13 16 [(pm 31), m8, m8, (cp 71)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(cp 11), (cp 7), (cp 37), (cp 23)] st ov) ov) ov)⟩ be be)
  be)
  (bn 33318458 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (4, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (sp 13 16 [(pm 31), m8, m8, (cp 71)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))⟩ be be))))

theorem shard26_ok : checkSmoothnessShard 13 shard26State shard26Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
