import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `110` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 17 leaves).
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

def shard110State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 120819,
    eDen := 71808,
    uNum := 2181849,
    uDen := 1297032,
    lNum := 8137421317059502164587,
    lDen := 4837412720358246080529,
    mask := 161,
    bit := 256 }

noncomputable def shard110Certs : BTree SubsetStraddleCert :=
  (bn 373942808 ⟨[(30, []), (2, []), (4, []), (2, []), (12, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (2, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 249371160 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov)⟩
  (bn 209959448 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 175348248 ⟨[(10, [m3]), (4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (22, []), (4, []), (2, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 11 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] (sp 9 10 [(cp 29), (pm 7)] st ov) ov) ov))⟩
  (bn 112777752 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (12, []), (2, []), (30, []), (22, []), (4, []), (2, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 219130392 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (2, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 277600792 ⟨[(30, []), (16, [m3, (cp 23), m8, m8]), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (12, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 275413528 ⟨[(30, []), (2, []), (4, []), (12, []), (6, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (12, []), (4, [])], (sp 1 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st (sp 10 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] st ov))⟩ be be)
  (bn 299862552 ⟨[(30, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (4, []), (2, []), (12, []), (4, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov) ov)⟩ be be)))
  (bn 481995288 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (4, []), (6, []), (12, []), (6, []), (2, []), (6, [(pm 5)]), (4, []), (2, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 421194264 ⟨[(30, []), (10, [m3]), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (2, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 418302488 ⟨[(30, []), (10, [m3]), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (2, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov) ov)⟩
  (bn 375732760 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (30, []), (4, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (12, []), (4, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st (sp 1 8 [m8, m8] st (sp 11 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov)))⟩ be be)
  be)
  (bn 467724824 ⟨[(30, []), (10, [m3]), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (2, []), (12, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 5 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 12 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov) ov) ov)⟩ be be))
  (bn 496671256 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (6, []), (12, []), (6, []), (2, []), (22, []), (4, []), (2, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 487373336 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (12, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (12, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 8 [m8, m8] st (sp 11 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] st ov)) ov)⟩ be be)
  (bn 521513496 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (6, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (2, []), (12, []), (4, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))))

theorem shard110_ok : checkFixedMaxPrimeShard 103 71 13 shard110State shard110Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
