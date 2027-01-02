import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `155` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 7 leaves).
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

def shard155State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 11, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := true,
    v17Fixed2 := true,
    count := 6,
    eNum := 12808565,
    eDen := 7050240,
    uNum := 92556089945,
    uDen := 50959208160,
    lNum := 2768862745658965076374916644917228043339350398624697,
    lDen := 1524491671209755596282214996416358820441265203765625,
    mask := 110,
    bit := 256 }

noncomputable def shard155Certs : BTree SubsetStraddleCert :=
  (bn 204277481 ⟨[(2, []), (2, []), (4, []), (12, []), (30, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (cp 11)] (sp 1 8 [m8, m8] (sp 0 8 [m8, m8] (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov) ov)⟩
  (bn 81135337 ⟨[(2, []), (2, []), (2, []), (6, []), (30, []), (6, []), (16, []), (2, []), (16, []), (4, []), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (cp 11)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 11 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov)))⟩
  (bn 49317609 ⟨[(4, []), (2, []), (2, []), (4, []), (6, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] st (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov))))⟩ be be)
  (bn 107251433 ⟨[(2, []), (4, []), (2, []), (4, []), (30, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩ be be))
  (bn 271197929 ⟨[(30, []), (4, []), (12, []), (6, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (2, [])], (sp 4 6 [(cp 5)] st ov)⟩
  (bn 252192489 ⟨[(2, []), (2, []), (4, []), (4, []), (12, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 10 16 [(cp 19), m8, m8, (cp 11)] (sp 1 8 [m8, m8] (sp 0 8 [m8, m8] (sp 11 18 [(cp 11), (pm 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov) ov) ov) ov)⟩ be be)
  (bn 470910697 ⟨[(30, []), (2, []), (2, []), (6, []), (4, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be)))

theorem shard155_ok : checkFixedMaxPrimeShard 103 71 13 shard155State shard155Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
