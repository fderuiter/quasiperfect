import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `213` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 21 leaves).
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

def shard213State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 13, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 15137395,
    eDen := 8460288,
    uNum := 273363545,
    uDen := 152813952,
    lNum := 687806037443312151160865337119479095775405323,
    lDen := 384498249896658363427334126417768771455140625,
    mask := 118,
    bit := 256 }

noncomputable def shard213Certs : BTree SubsetStraddleCert :=
  (bn 220923752 ⟨[(2, []), (2, []), (4, []), (4, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩
  (bn 105949032 ⟨[(2, []), (4, []), (2, []), (6, []), (2, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 31)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 0 8 [m8, m8] st (sp 11 4 [] st ov)) ov)) (sp 10 16 [(cp 19), m8, m8, (cp 31)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 0 8 [m8, m8] (sp 11 4 [] (sp 8 40 [(cp 61), m8, m8, (cp 61), (cp 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 61), m8, m8, (cp 61)] st ov) ov) ov) ov) ov)) ov)⟩
  (bn 36714344 ⟨[(4, []), (4, []), (6, []), (2, []), (22, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 3 6 [(cp 5)] st (sp 9 16 [(cp 19), m8, m8, (cp 31)] st ov))⟩
  (bn 26101608 ⟨[(4, []), (2, []), (12, []), (30, []), (6, []), (30, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (pm 31)] (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov) ov)⟩
  (bn 20285288 ⟨[(4, []), (4, []), (6, []), (30, []), (4, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (pm 31)] st ov))⟩ be be)
  be)
  (bn 91785064 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 11 16 [(cp 19), m8, m8, (cp 71)] st ov))⟩
  (bn 88483688 ⟨[(2, []), (4, []), (2, []), (30, []), (6, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 19), m8, m8, (cp 31)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 0 8 [m8, m8] (sp 11 4 [] st ov) ov))))⟩ be be)
  be))
  (bn 179603304 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (30, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 11 16 [(cp 19), m8, m8, (pm 31)] st ov) ov)⟩
  (bn 123897704 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 11 16 [(cp 19), m8, m8, (cp 71)] st (sp 3 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 0 8 [m8, m8] st ov))) (sp 11 16 [(cp 19), m8, m8, (cp 71)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st ov) ov))⟩
  (bn 113272680 ⟨[(2, []), (4, []), (2, []), (2, []), (30, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩ be be)
  be)
  (bn 202975080 ⟨[(2, []), (2, []), (6, []), (12, []), (4, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 19), m8, m8, (cp 31)] st ov) ov)⟩ be be)))
  (bn 426780520 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (6, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 6 [(cp 5)] st ov)⟩
  (bn 328484712 ⟨[(30, []), (4, []), (4, []), (2, []), (6, []), (30, []), (30, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (pm 31)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov) ov)⟩
  (bn 310974312 ⟨[(30, []), (4, []), (2, []), (12, []), (4, []), (22, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (pm 31)] (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 11 4 [] st ov) ov) ov)⟩
  (bn 235087720 ⟨[(2, []), (2, []), (4, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 19), m8, m8, (cp 31)] st ov) ov)⟩ be be)
  be)
  (bn 415926120 ⟨[(30, []), (2, []), (2, []), (2, []), (12, []), (6, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 11 16 [(cp 19), m8, m8, (cp 71)] st (sp 3 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 1 8 [m8, m8] (sp 12 4 [] st ov) ov)) (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 8 [m8, m8] (sp 12 4 [] st ov) ov) ov))) (sp 11 16 [(cp 19), m8, m8, (cp 71)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 8 [m8, m8] st (sp 12 4 [] st ov)) ov) ov) ov))⟩
  (bn 344237928 ⟨[(30, []), (2, []), (2, []), (30, []), (2, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 31)] st ov)))⟩ be be)
  be))
  (bn 503330664 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (22, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] (sp 10 16 [(cp 19), m8, m8, (cp 31)] (sp 2 8 [m8, m8] (sp 1 8 [m8, m8] (sp 11 4 [] st ov) ov) ov) ov) ov)⟩
  (bn 489166696 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (12, []), (22, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩
  (bn 454567784 ⟨[(30, []), (2, []), (4, []), (4, []), (6, []), (12, []), (2, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 6 [(cp 5)] st ov)⟩ be be)
  be)
  (bn 523306856 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (4, []), (6, []), (4, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 12 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩ be be))))

theorem shard213_ok : checkFixedMaxPrimeShard 103 71 13 shard213State shard213Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
