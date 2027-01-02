import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `253` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 8 leaves).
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

def shard253State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 11, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1829795,
    eDen := 1175040,
    uNum := 1829795,
    uDen := 1175040,
    lNum := 23865484386435161782925786050100397873417897261635119851,
    lDen := 15325915411807908862306583902055232718517138401995765625,
    mask := 106,
    bit := 256 }

noncomputable def shard253Certs : BTree SubsetStraddleCert :=
  (bn 467269280 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (16, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 19), m8, m8, (cp 11)] (sp 5 12 [(cp 5), (pm 7), (cp 37), (pm 23)] (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 8 [m8, m8] st (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov) ov) ov) ov))⟩
  (bn 414185120 ⟨[(30, []), (2, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 15 16 [(cp 19), m8, m8, (cp 11)] st (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 8 [m8, m8] st (sp 16 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov)) (sp 15 16 [(cp 19), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 1 8 [m8, m8] (sp 16 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov) ov)) ov)⟩
  (bn 125818528 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (16, []), (6, []), (2, [])], (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 19), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (pm 7), (cp 37), (pm 23)] st (sp 0 8 [m8, m8] st ov)) ov) ov)⟩
  (bn 58586784 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 11)] st ov)))⟩ be be)
  be)
  (bn 460813984 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (16, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 16 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩ be be))
  (bn 519825056 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (16, []), (6, []), (2, [])], (sp 13 6 [(cp 5)] (sp 11 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 17 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov)⟩
  (bn 498726560 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (16, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 19), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 1 8 [m8, m8] st ov)) ov) ov) ov) ov)⟩ be be)
  (bn 525203104 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (16, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 19), m8, m8, (cp 11)] st ov) ov) ov)⟩ be be)))

theorem shard253_ok : checkFixedMaxPrimeShard 103 71 13 shard253State shard253Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
