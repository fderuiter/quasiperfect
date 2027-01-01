import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `114` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 14 leaves).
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

def shard114State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 120819,
    eDen := 71808,
    uNum := 120819,
    uDen := 71808,
    lNum := 196457555810946640997004849521,
    lDen := 116763383319124869487748294001,
    mask := 161,
    bit := 256 }

noncomputable def shard114Certs : BTree SubsetStraddleCert :=
  (bn 308783632 ⟨[(30, []), (4, []), (2, []), (4, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (8, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 190966288 ⟨[(10, [m3]), (4, []), (4, []), (2, []), (4, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (8, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 141543952 ⟨[(10, [m3]), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (4, []), (8, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 10414608 ⟨[(16, [m3, (cp 23), m8, m8]), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (8, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 182422032 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (4, []), (8, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 276670992 ⟨[(30, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (8, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 266443280 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (4, []), (2, []), (22, []), (4, []), (8, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 5 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 12 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] (sp 10 10 [(cp 29), (cp 79)] st ov) ov)) ov))⟩ be be)
  (bn 291346960 ⟨[(30, []), (4, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (22, []), (4, []), (8, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)))
  (bn 478538256 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (30, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (8, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 10 [m8, m8, (cp 73)] (sp 11 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] (sp 9 10 [(pm 29), (pm 7)] st ov) ov) ov) ov)⟩
  (bn 409786896 ⟨[(30, []), (10, [m3]), (2, []), (4, []), (12, []), (30, []), (2, []), (30, []), (22, []), (4, []), (8, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 323459600 ⟨[(30, []), (4, []), (4, []), (2, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (22, []), (4, []), (8, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st (sp 11 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st (sp 9 10 [(cp 29), (cp 79)] (sp 6 12 [m8, m3, m8] st ov) ov))) ov)⟩ be be)
  (bn 443927056 ⟨[(30, []), (10, [m3]), (4, []), (2, []), (4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (4, []), (8, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 505592336 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (6, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (8, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 485648912 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (6, []), (30, []), (6, [(pm 5)]), (4, []), (8, []), (12, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 2 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 12 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov)) ov)⟩ be be)
  be)))

theorem shard114_ok : checkFixedMaxPrimeShard 103 71 13 shard114State shard114Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
