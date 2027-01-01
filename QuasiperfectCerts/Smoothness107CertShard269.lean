import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `269` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 7 leaves).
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

def shard269State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 11, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 40313273,
    eDen := 25850880,
    uNum := 328265223,
    uDen := 211115520,
    lNum := 349961736635638208393894372615310798101802891,
    lDen := 225069331452828892148123254400001553931558329,
    mask := 188,
    bit := 256 }

noncomputable def shard269Certs : BTree SubsetStraddleCert :=
  (bn 507476932 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (2, []), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩
  (bn 469494724 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (8, []), (6, []), (16, []), (2, []), (2, [])], (sp 13 6 [(cp 11)] st (sp 11 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 5 12 [(cp 11), (cp 7), (cp 37), (cp 23)] st (sp 4 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 8 [m8, m8] st (sp 19 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))))))⟩
  (bn 335248324 ⟨[(30, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (2, []), (2, [])], (sp 11 6 [(cp 11)] (sp 4 12 [(cp 11), (cp 7), (cp 37), (cp 23)] st (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)) ov)⟩ be be)
  (bn 486144964 ⟨[(30, []), (2, []), (2, []), (2, []), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (2, []), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩ be be))
  (bn 527428548 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (8, []), (6, []), (16, []), (2, []), (2, [])], (sp 13 6 [(cp 11)] st ov)⟩
  (bn 518257604 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (2, []), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩ be be)
  (bn 535673796 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (2, []), (22, []), (4, []), (8, []), (6, []), (16, []), (2, []), (2, [])], (sp 12 6 [(cp 11)] st (sp 11 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 6 12 [(cp 11), (cp 7), (pm 37), (cp 23)] (sp 5 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 19 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov)) (sp 5 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 19 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] (sp 14 12 [(cp 29), (cp 7), (cp 11)] st ov) ov)) ov) ov))))⟩ be be)))

theorem shard269_ok : checkFixedMaxPrimeShard 103 71 13 shard269State shard269Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
