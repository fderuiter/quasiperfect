import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `198` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 9 leaves).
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

def shard198State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 13, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 11856845,
    eDen := 6462720,
    uNum := 11856845,
    uDen := 6462720,
    lNum := 108813048232925878164613266987651227249319513,
    lDen := 59310722706573343630502445222084787873140625,
    mask := 158,
    bit := 256 }

noncomputable def shard198Certs : BTree SubsetStraddleCert :=
  (bn 35523040 ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)⟩
  (bn 14191072 ⟨[(2, []), (2, []), (6, []), (12, []), (2, []), (4, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 1 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 0 16 [m8, m8, (pm 181), (cp 23), m8, m8] st ov))))⟩
  (bn 10529248 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 3 6 [(cp 5)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 8 16 [(cp 31), m8, m8, (cp 11)] st ov) ov))⟩
  (bn 7735776 ⟨[(2, []), (4, []), (6, []), (30, []), (6, []), (4, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 0 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st ov) ov)⟩ be be)
  be)
  (bn 25205216 ⟨[(4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 8 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩ be be))
  (bn 407120352 ⟨[(30, []), (2, []), (2, []), (30, []), (2, []), (4, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] (sp 9 16 [(cp 31), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 72124896 ⟨[(2, []), (2, []), (12, []), (30, []), (2, []), (4, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 46303712 ⟨[(4, []), (2, []), (2, []), (6, []), (2, []), (4, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (cp 23)] (sp 1 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 10 16 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11)] st ov) ov) ov)))⟩ be be)
  be)
  (bn 411572704 ⟨[(30, []), (2, []), (2, []), (12, []), (22, []), (4, []), (6, []), (16, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 8 [m8, m8] st (sp 10 16 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11)] st (sp 5 12 [(cp 29), (cp 7), (cp 11)] st ov)))))⟩ be be)))

theorem shard198_ok : checkFixedMaxPrimeShard 103 71 13 shard198State shard198Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
