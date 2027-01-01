import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `167` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 20 leaves).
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

def shard167State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 13, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := true,
    count := 6,
    eNum := 15137395,
    eDen := 8460288,
    uNum := 109384469935,
    uDen := 61151049792,
    lNum := 286449450521777508865242497922737454580923,
    lDen := 160140878757458710298764734034889117640625,
    mask := 118,
    bit := 256 }

noncomputable def shard167Certs : BTree SubsetStraddleCert :=
  (bn 294721385 ⟨[(30, []), (4, []), (2, []), (6, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩
  (bn 176498537 ⟨[(2, []), (4, []), (2, []), (30, []), (4, []), (2, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩
  (bn 67540841 ⟨[(2, []), (30, []), (6, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (pm 31)] st ov))⟩
  (bn 43566953 ⟨[(4, []), (2, []), (6, []), (12, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (pm 31)] st ov))⟩
  (bn 15779689 ⟨[(2, []), (2, []), (4, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 71)] st ov))⟩ be be)
  be)
  (bn 144918377 ⟨[(2, []), (2, []), (4, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (pm 31)] st (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 0 8 [m8, m8] (sp 11 4 [] st ov) ov) ov))⟩
  (bn 88680297 ⟨[(2, []), (4, []), (2, []), (12, []), (4, []), (2, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 19), m8, m8, (cp 31)] st ov))⟩ be be)
  be))
  (bn 278538089 ⟨[(30, []), (2, []), (6, []), (12, []), (6, []), (2, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 19), m8, m8, (cp 31)] st ov) ov)⟩
  (bn 255936361 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (30, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 71)] st ov)⟩
  (bn 247998313 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (12, []), (2, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 6 6 [(cp 5)] st (sp 11 16 [(cp 19), m8, m8, (cp 31)] (sp 4 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 10 [m8, m8, (cp 73)] (sp 0 8 [m8, m8] st ov) ov) ov) ov) ov))⟩ be be)
  be)
  (bn 280045417 ⟨[(30, []), (2, []), (4, []), (6, []), (4, []), (2, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 19), m8, m8, (cp 31)] st ov))⟩ be be)))
  (bn 413161321 ⟨[(30, []), (2, []), (2, []), (4, []), (30, []), (22, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩
  (bn 341641065 ⟨[(30, []), (2, []), (2, []), (6, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 71)] st ov)⟩
  (bn 337979241 ⟨[(30, []), (2, []), (4, []), (30, []), (4, []), (2, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩
  (bn 304654185 ⟨[(30, []), (4, []), (4, []), (12, []), (2, []), (2, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 31)] (sp 11 4 [] st ov) ov) ov) ov)⟩ be be)
  be)
  (bn 373753705 ⟨[(30, []), (2, []), (4, []), (2, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 71)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st ov) ov)⟩ be be))
  (bn 436496233 ⟨[(30, []), (2, []), (4, []), (30, []), (30, []), (2, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 19), m8, m8, (cp 31)] st ov) ov)⟩
  (bn 435423081 ⟨[(30, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 12 16 [(cp 19), m8, m8, (cp 71)] (sp 4 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 8 [m8, m8] (sp 13 4 [] (sp 10 40 [(cp 61), m8, m8, (cp 61), (cp 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 61), m8, m8, (cp 53)] st ov) ov) ov) ov) ov) ov)⟩
  (bn 422332265 ⟨[(30, []), (2, []), (4, []), (4, []), (12, []), (30, []), (30, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩ be be)
  be)
  (bn 463210345 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (16, []), (2, []), (6, []), (4, []), (6, []), (2, [])], (sp 12 16 [(cp 19), m8, m8, (pm 31)] (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 1 8 [m8, m8] st (sp 13 4 [] st ov))) ov)⟩ be be))))

theorem shard167_ok : checkFixedMaxPrimeShard 103 71 13 shard167State shard167Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
