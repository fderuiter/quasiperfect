import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `292` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 10 leaves).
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

def shard292State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 13, 11, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 33302269,
    eDen := 21150720,
    uNum := 33302269,
    uDen := 21150720,
    lNum := 42973337635944761850812606492081957471059104087300359317069930803,
    lDen := 27292972157798565987527066743424377223692249937540458044721699561,
    mask := 124,
    bit := 256 }

noncomputable def shard292Certs : BTree SubsetStraddleCert :=
  (bn 418871232 ⟨[(30, []), (2, []), (2, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 6 [(cp 11)] st ov)⟩
  (bn 131790784 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 83875776 ⟨[(2, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 60291008 ⟨[(4, []), (4, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 9 6 [(cp 11)] (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩ be be)
  be)
  (bn 267827136 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (6, []), (2, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 11 6 [(cp 11)] st (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 5 12 [(cp 11), (cp 7), (pm 37), (pm 23)] st (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 0 8 [m8, m8] st (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)))))))⟩
  (bn 133298112 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))⟩ be be)
  be))
  (bn 483260352 ⟨[(30, []), (2, []), (2, []), (2, []), (2, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 4 12 [(cp 11), (cp 7), (cp 37), (pm 23)] (sp 3 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) (sp 1 8 [m8, m8] (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)) ov) ov)) ov)⟩
  (bn 466610112 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 12 6 [(cp 11)] st (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 5 12 [(cp 11), (cp 7), (cp 37), (pm 23)] st (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov)) ov))⟩
  (bn 446658496 ⟨[(30, []), (2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 10 6 [(cp 11)] st ov)⟩ be be)
  be)
  (bn 498067392 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (16, []), (10, [(cp 19)]), (2, [])], (sp 12 6 [(cp 11)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩ be be)))

theorem shard292_ok : checkFixedMaxPrimeShard 103 71 13 shard292State shard292Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
