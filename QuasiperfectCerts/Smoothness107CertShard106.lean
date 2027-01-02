import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `106` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 19 leaves).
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

def shard106State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 92391,
    eDen := 53856,
    uNum := 92391,
    uDen := 53856,
    lNum := 138602364742738665723838763,
    lDen := 80793312302213375106270249,
    mask := 145,
    bit := 256 }

noncomputable def shard106Certs : BTree SubsetStraddleCert :=
  (bn 333564176 ⟨[(30, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (4, []), (2, []), (30, []), (4, []), (6, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 4 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov) ov)⟩
  (bn 177056016 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (12, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 149268752 ⟨[(10, [m3]), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 118909200 ⟨[(2, []), (4, []), (4, []), (6, []), (30, []), (6, []), (30, []), (6, [(pm 5)]), (4, []), (6, []), (12, []), (4, [])], (sp 0 8 [m8, m8] st ov)⟩
  (bn 101398800 ⟨[(2, []), (4, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (6, [(pm 5)]), (22, []), (4, []), (6, []), (12, []), (4, [])], (sp 0 8 [m8, m8] (sp 9 36 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8, (cp 59), m8, (cp 13), m8] st ov) ov)⟩ be be)
  be)
  (bn 163944720 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (30, []), (4, []), (2, []), (22, []), (4, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 287033616 ⟨[(30, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (4, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 208754960 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (4, []), (6, []), (4, []), (30, []), (22, []), (4, []), (6, []), (12, []), (4, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 1 8 [m8, m8] st (sp 10 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] (sp 8 10 [(cp 29), (pm 7)] st ov) ov)) ov)⟩
  (bn 189544720 ⟨[(10, [m3]), (4, []), (4, []), (2, []), (12, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (6, []), (12, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st (sp 10 36 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8, (cp 59), m8, (cp 13), m8] st (sp 8 10 [(cp 29), (cp 79)] st ov)))⟩ be be)
  be)
  (bn 298150160 ⟨[(30, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (30, []), (4, []), (30, []), (6, [(pm 5)]), (4, []), (6, []), (12, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 10 28 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8] st ov) ov)⟩ be be)))
  (bn 403093776 ⟨[(30, []), (10, [m3]), (30, []), (6, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (6, []), (12, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 353212688 ⟨[(30, []), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (22, []), (4, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 1 8 [m8, m8] st (sp 10 36 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8, (cp 59), m8, (cp 13), m8] st (sp 8 10 [(cp 29), (cp 79)] st ov))) ov)⟩
  (bn 347834640 ⟨[(30, []), (2, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (4, []), (6, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 338536720 ⟨[(30, []), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (6, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 360323344 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (6, []), (22, []), (4, []), (6, []), (12, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st (sp 1 8 [m8, m8] st ov))⟩ be be))
  (bn 505792784 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (30, []), (4, []), (2, []), (30, []), (4, []), (6, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 468093200 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (30, []), (6, []), (2, []), (4, []), (6, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 435980560 ⟨[(30, []), (10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (4, []), (6, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 4 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov))⟩ be be)
  be)
  (bn 508733712 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (6, []), (6, []), (2, []), (6, [(pm 5)]), (4, []), (6, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))))

theorem shard106_ok : checkFixedMaxPrimeShard 103 71 13 shard106State shard106Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
