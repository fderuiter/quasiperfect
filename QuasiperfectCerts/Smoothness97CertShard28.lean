import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `28` (`B = 97`, 20 leaves).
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

def shard28State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [13, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 3,
    eNum := 455,
    eDen := 288,
    uNum := 3705,
    uDen := 2352,
    lNum := 5821321013481,
    lDen := 3695525640625,
    mask := 22,
    bit := 64 }

noncomputable def shard28Certs : BTree SubsetStraddleCert :=
  (bn 22232666 ⟨[(2, []), (4, []), (2, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 7 6 [(cp 5)] (sp 12 16 [(cp 31), m8, m8, (cp 71)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)⟩
  (bn 13082202 ⟨[(4, []), (4, []), (6, []), (12, []), (30, []), (6, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 7 6 [(cp 5)] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)⟩
  (bn 6135386 ⟨[(4, []), (2, []), (4, []), (6, []), (30, []), (6, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 7 6 [(cp 5)] (sp 12 16 [(cp 31), m8, m8, (cp 71)] (sp 1 12 [(cp 5), (cp 7), (cp 37), (cp 23)] st ov) ov) ov)⟩
  (bn 3798618 ⟨[(2, []), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 12 16 [(pm 31), m8, m8, (cp 71)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 1 12 [(cp 5), (cp 7), (cp 37), (cp 23)] (sp 0 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 9 10 [(cp 29), (cp 7)] st ov) ov) ov)))⟩
  (bn 3013210 ⟨[(2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (4, []), (6, []), (2, []), (6, [])], (sp 8 6 [(cp 5)] (sp 12 16 [(cp 31), m8, m8, (cp 31)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov)) (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 0 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov) ov)) ov)⟩ be be)
  be)
  (bn 11992154 ⟨[(4, []), (2, []), (2, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (22, []), (6, []), (2, []), (6, [])], (sp 9 6 [(cp 5)] st (sp 13 16 [(cp 31), m8, m8, (cp 71)] st (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st (sp 1 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov)))))⟩
  (bn 7749210 ⟨[(4, []), (2, []), (2, []), (6, []), (12, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 7 6 [(cp 5)] (sp 12 16 [(cp 31), m8, m8, (cp 71)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 12 [(cp 5), (cp 7), (cp 37), (cp 23)] st (sp 1 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov)))) ov)⟩ be be)
  be))
  (bn 19856474 ⟨[(2, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (22, []), (6, []), (2, []), (6, [])], (sp 9 6 [(cp 5)] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 1 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)))) ov)⟩
  (bn 15777370 ⟨[(4, []), (4, []), (2, []), (2, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 7 6 [(cp 5)] (sp 12 16 [(cp 31), m8, m8, (cp 71)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(cp 5), (cp 7), (cp 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 9 10 [(cp 29), (cp 79)] (sp 10 40 [(pm 61), m8, m8, (pm 61), (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 23), m8, m8, (cp 79)] st ov) ov) ov) ov))) ov)⟩
  (bn 13459034 ⟨[(4, []), (4, []), (4, []), (6, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 7 6 [(cp 5)] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov))⟩ be be)
  be)
  (bn 20888154 ⟨[(2, []), (2, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (4, []), (6, []), (2, []), (6, [])], (sp 9 6 [(cp 5)] (sp 13 16 [(cp 31), m8, m8, (cp 71)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 12 [(cp 5), (cp 7), (cp 37), (cp 23)] st (sp 1 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov))) (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 12 [(cp 5), (cp 7), (cp 37), (cp 23)] st (sp 1 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov))) ov)) ov)⟩ be be)))
  (bn 30767706 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (30, []), (4, []), (2, []), (30, []), (2, []), (4, []), (6, []), (2, []), (6, [])], (sp 9 6 [(cp 5)] (sp 13 16 [(cp 31), m8, m8, (cp 71)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)⟩
  (bn 28211802 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (4, []), (6, []), (2, []), (6, [])], (sp 9 6 [(cp 5)] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)))⟩
  (bn 26475610 ⟨[(2, []), (4, []), (2, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (6, []), (2, []), (6, [])], (sp 9 6 [(cp 5)] st (sp 13 16 [(cp 31), m8, m8, (cp 71)] (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st (sp 0 8 [m8, m8] st ov)) ov) ov))⟩
  (bn 24933978 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 13 16 [(pm 31), m8, m8, (cp 71)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(cp 5), (cp 7), (cp 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov) ov)) (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(cp 5), (cp 7), (cp 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov) ov) ov))⟩ be be)
  be)
  (bn 28282458 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 8 6 [(cp 5)] st ov)⟩ be be))
  (bn 32238682 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (22, []), (6, []), (2, []), (6, [])], (sp 10 6 [(cp 5)] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov)) (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))⟩
  (bn 31880794 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 13 16 [(pm 31), m8, m8, (pm 31)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))⟩
  (bn 31333978 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (sp 8 6 [(cp 5)] st (sp 13 16 [(cp 31), m8, m8, (cp 71)] st ov))⟩ be be)
  be)
  (bn 33270362 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (2, []), (4, []), (6, []), (2, []), (6, [])], (sp 10 6 [(cp 5)] st (sp 14 16 [(cp 31), m8, m8, (cp 71)] (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 4 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 11 10 [(pm 29), (cp 79)] st ov) ov))) ov) ov))⟩ be be))))

theorem shard28_ok : checkSmoothnessShard 13 shard28State shard28Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
