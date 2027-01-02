import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `113` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 14 leaves).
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

def shard113State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 99807,
    eDen := 58752,
    uNum := 99807,
    uDen := 58752,
    lNum := 204451836441106160062488451943674249721875201,
    lDen := 120351897461438371291099445712637813534340241,
    mask := 97,
    bit := 256 }

noncomputable def shard113Certs : BTree SubsetStraddleCert :=
  (bn 355190288 ⟨[(30, []), (2, []), (4, []), (4, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 8 [m8, m8] st ov) ov)⟩
  (bn 193709584 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 165922320 ⟨[(10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 66360848 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (30, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 191522320 ⟨[(10, [m3]), (4, []), (4, []), (2, []), (4, []), (12, []), (6, []), (30, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov)⟩ be be))
  (bn 328836624 ⟨[(30, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (4, []), (2, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 301049360 ⟨[(30, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (4, []), (2, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 340383248 ⟨[(30, []), (2, []), (2, []), (12, []), (4, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))
  (bn 461952528 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 444483088 ⟨[(30, []), (10, [m3]), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (30, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 12 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (pm 13), m8] st ov))⟩
  (bn 434165264 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 4 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov) ov)⟩ be be)
  (bn 447276560 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 487953936 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (6, []), (30, []), (4, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 473277968 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (6, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)))

theorem shard113_ok : checkFixedMaxPrimeShard 103 71 13 shard113State shard113Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
