import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `24` (`B = 97`, 14 leaves).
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

def shard24State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 4,
    eNum := 5005,
    eDen := 2880,
    uNum := 40755,
    uDen := 23520,
    lNum := 294236940820446869966914931337,
    lDen := 169808404890623204130440640625,
    mask := 30,
    bit := 64 }

noncomputable def shard24Certs : BTree SubsetStraddleCert :=
  (bn 9660538 ⟨[(4, []), (2, []), (12, []), (30, []), (4, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 6 6 [(cp 11)] (sp 10 16 [(cp 31), m8, m8, (cp 71)] st (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)) ov)⟩
  (bn 6163578 ⟨[(4, []), (2, []), (4, []), (6, []), (12, []), (2, []), (22, []), (6, []), (16, []), (2, []), (6, [])], (sp 5 6 [(cp 11)] (sp 10 16 [(cp 31), m8, m8, (cp 71)] (sp 1 12 [(cp 11), (cp 7), (pm 37), (pm 23)] st ov) ov) ov)⟩
  (bn 3041402 ⟨[(2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 6 6 [(cp 11)] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov)) (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 0 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 7 40 [(cp 61), m8, m8, (cp 61), (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 61), m8, m8, (cp 61)] (sp 4 12 [m8, (pm 181), m8] st ov) ov)) ov)) ov)⟩
  (bn 1765498 ⟨[(2, []), (4, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, []), (16, []), (2, []), (6, [])], (sp 10 16 [(pm 31), m8, m8, (cp 71)] (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩ be be)
  (bn 3826810 ⟨[(2, []), (2, []), (4, []), (12, []), (4, []), (2, []), (22, []), (6, []), (16, []), (2, []), (6, [])], (sp 10 16 [(pm 31), m8, m8, (cp 71)] st (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 1 12 [(cp 11), (cp 7), (pm 37), (pm 23)] (sp 0 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov) ov)))⟩ be be))
  (bn 8204410 ⟨[(4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (2, []), (30, []), (6, []), (16, []), (2, []), (6, [])], (sp 11 16 [(pm 31), m8, m8, (cp 71)] st (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(cp 11), (cp 7), (cp 37), (pm 23)] (sp 1 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov) ov)))⟩
  (bn 6345338 ⟨[(4, []), (2, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (4, []), (6, []), (16, []), (2, []), (6, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 1 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 5 12 [(pm 29), (cp 79), (cp 11)] st (sp 6 40 [(pm 61), m8, m8, (pm 61), (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 23), m8, m8, (cp 79)] st ov))))⟩ be be)
  (bn 9159802 ⟨[(4, []), (4, []), (12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (22, []), (6, []), (16, []), (2, []), (6, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩ be be)))
  (bn 22075514 ⟨[(2, []), (4, []), (2, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 6 6 [(cp 11)] st ov)⟩
  (bn 11985018 ⟨[(4, []), (2, []), (2, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 11 16 [(pm 31), m8, m8, (cp 71)] (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(cp 11), (cp 7), (pm 37), (pm 23)] (sp 1 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov) ov) ov) ov)⟩
  (bn 11069562 ⟨[(4, []), (2, []), (4, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (sp 6 6 [(cp 11)] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov) ov)⟩ be be)
  (bn 17117818 ⟨[(2, []), (6, []), (30, []), (2, []), (30, []), (4, []), (6, []), (16, []), (2, []), (6, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 0 8 [m8, m8] st ov)))⟩ be be))
  (bn 27341946 ⟨[(2, []), (4, []), (2, []), (30, []), (2, []), (30, []), (22, []), (6, []), (16, []), (2, []), (6, [])], (sp 10 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 24136826 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (2, []), (22, []), (6, []), (16, []), (2, []), (6, [])], (sp 5 6 [(cp 11)] st (sp 10 16 [(cp 31), m8, m8, (cp 71)] st ov))⟩ be be)
  be)))

theorem shard24_ok : checkSmoothnessShard 13 shard24State shard24Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
