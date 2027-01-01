import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `112` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 8 leaves).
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

def shard112State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 2295561,
    eDen := 1292544,
    uNum := 2295561,
    uDen := 1292544,
    lNum := 59814633721046459294041683989093282172881530679761,
    lDen := 33679395337506375260472559987670278377263307381681,
    mask := 225,
    bit := 256 }

noncomputable def shard112Certs : BTree SubsetStraddleCert :=
  (bn 307908112 ⟨[(30, []), (4, []), (2, []), (6, []), (12, []), (6, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 10 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] st (sp 7 10 [(pm 29), (cp 19)] st ov)) ov)⟩
  (bn 201575952 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 105844240 ⟨[(2, []), (4, []), (2, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (4, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 2 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov)⟩
  (bn 102014480 ⟨[(2, []), (4, []), (6, []), (30, []), (2, []), (22, []), (4, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 0 8 [m8, m8] st (sp 9 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st (sp 6 10 [(cp 29), (cp 19)] st ov))))⟩ be be)
  be)
  (bn 296062480 ⟨[(30, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (30, []), (4, []), (2, []), (4, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 367562256 ⟨[(30, []), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (12, []), (2, []), (4, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 336702992 ⟨[(30, []), (2, []), (6, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 469818896 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (30, []), (22, []), (4, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)))

theorem shard112_ok : checkFixedMaxPrimeShard 103 71 13 shard112State shard112Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
