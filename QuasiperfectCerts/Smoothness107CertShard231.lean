import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `231` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 7 leaves).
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

def shard231State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 61285,
    eDen := 39168,
    uNum := 61285,
    uDen := 39168,
    lNum := 10430064488641497553071243,
    lDen := 6666074554383869730765625,
    mask := 38,
    bit := 256 }

noncomputable def shard231Certs : BTree SubsetStraddleCert :=
  (bn 465400416 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (8, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 15 16 [(cp 31), m8, m8, (cp 31)] (sp 4 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov) ov))⟩
  (bn 116781664 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (8, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)⟩
  (bn 65991264 ⟨[(4, []), (4, []), (2, []), (2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (8, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))⟩ be be)
  (bn 429650528 ⟨[(30, []), (2, []), (4, []), (2, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (8, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)))⟩ be be))
  (bn 500675168 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (8, []), (10, [(pm 37)]), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)⟩
  (bn 487584352 ⟨[(30, []), (2, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (8, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 10 6 [(cp 5)] st ov)⟩ be be)
  (bn 534635104 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (8, []), (10, [(cp 37)]), (6, []), (2, [])], (sp 13 6 [(cp 5)] (sp 11 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 31), m8, m8, (cp 31)] (sp 6 12 [(cp 5), (cp 7), (cp 37), (pm 23)] st (sp 5 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 2 10 [m8, m8, (cp 73)] (sp 1 8 [m8, m8] st (sp 17 4 [] st ov)) (sp 1 8 [m8, m8] (sp 17 4 [] st ov) ov)))) ov) ov) ov)⟩ be be)))

theorem shard231_ok : checkFixedMaxPrimeShard 103 71 13 shard231State shard231Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
