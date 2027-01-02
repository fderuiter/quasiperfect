import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `205` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 13 leaves).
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

def shard205State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 12808565,
    eDen := 7050240,
    uNum := 12808565,
    uDen := 7050240,
    lNum := 160509725654892710522407449584341286037857283240750423705005451,
    lDen := 88350852491905644817333857185151907630940317976963591670765625,
    mask := 110,
    bit := 256 }

noncomputable def shard205Certs : BTree SubsetStraddleCert :=
  (bn 206866144 ⟨[(2, []), (2, []), (2, []), (6, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 58762976 ⟨[(4, []), (4, []), (2, []), (2, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov)⟩
  (bn 21546720 ⟨[(4, []), (2, []), (12, []), (2, []), (30, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st (sp 1 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st (sp 10 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) (sp 9 16 [(cp 19), m8, m8, (cp 11)] (sp 1 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st ov) ov))⟩
  (bn 10847968 ⟨[(2, []), (4, []), (30, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be)
  (bn 23336672 ⟨[(4, []), (2, []), (4, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩ be be))
  (bn 103679712 ⟨[(2, []), (4, []), (4, []), (12, []), (30, []), (6, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (cp 11)] (sp 0 8 [m8, m8] st (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov)⟩
  (bn 82347744 ⟨[(2, []), (2, []), (2, []), (4, []), (12, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov) ov)))⟩ be be)
  be))
  (bn 445130464 ⟨[(30, []), (2, []), (4, []), (2, []), (12, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 8 [m8, m8] (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov) ov))⟩
  (bn 370312928 ⟨[(30, []), (2, []), (4, []), (6, []), (6, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩
  (bn 285812448 ⟨[(30, []), (4, []), (12, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be)
  (bn 417343200 ⟨[(30, []), (2, []), (2, []), (2, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩ be be))
  (bn 513869536 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (4, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 11)] st (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 1 8 [m8, m8] st ov))))⟩
  (bn 453068512 ⟨[(30, []), (2, []), (4, []), (4, []), (4, []), (30, []), (16, []), (10, [(cp 19)]), (16, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov)⟩ be be)
  be)))

theorem shard205_ok : checkFixedMaxPrimeShard 103 71 13 shard205State shard205Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
