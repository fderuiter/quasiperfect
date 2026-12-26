import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `73` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 20 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness103Cert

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

def shard73State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 11, 7, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 12559855,
    eDen := 6912000,
    uNum := 12559855,
    uDen := 6912000,
    lNum := 8494441790756622803978488919117367473686820158110317390504529108485934975139582119894383591003230397111170856972137,
    lDen := 4675040185951385986116169976370699577938002377276376818882103128892451837732298803323933311686736184663662423140625,
    mask := 110,
    bit := 128 }

noncomputable def shard73Certs : BTree SubsetStraddleCert :=
  (bn 70292336 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st (sp 4 6 [(cp 5)] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)))⟩
  (bn 48767856 ⟨[(2, []), (4, []), (2, []), (2, []), (6, []), (30, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 6497136 ⟨[(2, []), (2, []), (30, []), (6, []), (30, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 6326128 ⟨[(2, []), (2, []), (4, []), (4, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 7 10 [(pm 29), (cp 19)] (sp 8 16 [(cp 19), m8, m8, (cp 11)] st (sp 1 12 [(cp 5), (cp 7), (pm 37), (cp 23)] st (sp 0 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 3 12 [(pm 29), (cp 7), (cp 11)] st ov)))) ov)⟩
  (bn 2835312 ⟨[(2, []), (6, []), (30, []), (6, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st (sp 0 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st ov))) ov)⟩ be be)
  be)
  (bn 38343536 ⟨[(2, []), (2, []), (6, []), (6, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st (sp 4 6 [(cp 5)] st ov))⟩
  (bn 17482608 ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov) ov))⟩ be be)
  be))
  (bn 58739568 ⟨[(2, []), (4, []), (4, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(cp 29), (cp 19)] st ov)⟩
  (bn 53232496 ⟨[(2, []), (4, []), (2, []), (6, []), (12, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov) ov))⟩
  (bn 51401584 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st (sp 4 6 [(cp 5)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov))⟩ be be)
  be)
  (bn 69538672 ⟨[(2, []), (2, []), (12, []), (6, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st (sp 4 6 [(cp 5)] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st (sp 1 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 0 8 [m8, m8] st ov) ov)) ov))⟩ be be)))
  (bn 98571120 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] (sp 5 6 [(cp 5)] st ov) ov)⟩
  (bn 77630320 ⟨[(2, []), (4, []), (2, []), (4, []), (22, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(cp 29), (cp 19)] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩
  (bn 76059504 ⟨[(2, []), (4, []), (6, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 74613616 ⟨[(2, []), (2, []), (2, []), (4, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st ov)⟩ be be)
  be)
  (bn 88507248 ⟨[(2, []), (4, []), (2, []), (12, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st ov)⟩ be be))
  (bn 109675376 ⟨[(2, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 109315952 ⟨[(2, []), (2, []), (4, []), (12, []), (4, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 103908208 ⟨[(2, []), (2, []), (2, []), (4, []), (10, [(cp 43), (cp 19)]), (4, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st ov)⟩ be be)
  be)
  (bn 117801840 ⟨[(2, []), (2, []), (4, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (16, []), (10, [(cp 19)]), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] (sp 1 8 [m8, m8] (sp 0 8 [m8, m8] st ov) ov) ov))⟩ be be))))

theorem shard73_ok : checkFixedMaxPrimeShard 101 67 13 shard73State shard73Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
